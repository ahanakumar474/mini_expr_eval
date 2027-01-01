-- 1. Abstract Syntax Tree (AST) for arithmetic expressions
inductive Expr where
  | const : Nat → Expr
  | add   : Expr → Expr → Expr
  | mul   : Expr → Expr → Expr
  deriving Repr, BEq

open Expr

-- 2. Interpreter: evaluates an Expr to a Nat
def eval : Expr → Nat
  | const n   => n
  | add e1 e2 => eval e1 + eval e2
  | mul e1 e2 => eval e1 * eval e2

-- 3. Constant-folding & algebraic simplification pass
def optimize : Expr → Expr
  | const n   => const n
  | add e1 e2 =>
      match optimize e1, optimize e2 with
      | const 0, r       => r               -- 0 + x = x
      | l, const 0       => l               -- x + 0 = x
      | const a, const b => const (a + b)   -- constant folding
      | l, r             => add l r
  | mul e1 e2 =>
      match optimize e1, optimize e2 with
      | const 0, _       => const 0         -- 0 * x = 0
      | _, const 0       => const 0         -- x * 0 = 0
      | const 1, r       => r               -- 1 * x = x
      | l, const 1       => l               -- x * 1 = x
      | const a, const b => const (a * b)   -- constant folding
      | l, r             => mul l r

-- 4. Quick sanity tests
#eval eval (add (const 2) (mul (const 0) (const 99)))      -- 2
#eval optimize (add (const 2) (mul (const 0) (const 99)))  -- Expr.const 2
