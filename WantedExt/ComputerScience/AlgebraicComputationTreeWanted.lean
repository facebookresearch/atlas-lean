/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Bounds.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.AlgebraicComputationTreeWanted

/-- **Binary arithmetic operations.** Addition, subtraction, multiplication and division. -/
inductive BinOp where
  | add | sub | mul | div

/-- **Binary arithmetic evaluation.** `Evaluates op a b z` means that applying `op` to `a`
on the left and `b` on the right returns `z`. Division has no result when `b = 0`. -/
inductive BinOp.Evaluates : BinOp → ℝ → ℝ → ℝ → Prop
  | add (a b : ℝ) : Evaluates .add a b (a + b)
  | sub (a b : ℝ) : Evaluates .sub a b (a - b)
  | mul (a b : ℝ) : Evaluates .mul a b (a * b)
  | div (a b : ℝ) (hb : b ≠ 0) : Evaluates .div a b (a / b)

/-- **Arithmetic instructions.** With `n` input coordinates and `m` preceding computations,
an operand is an input index (`Sum.inl`) or an ancestor result index (`Sum.inr`). The
instruction applies a binary operation to two operands, applies one with a real constant on
the left and an operand on the right, or takes the square root of one operand. -/
inductive Instr (n m : ℕ) where
  | binary (op : BinOp) (left right : Fin n ⊕ Fin m)
  | constant (op : BinOp) (c : ℝ) (right : Fin n ⊕ Fin m)
  | sqrt (arg : Fin n ⊕ Fin m)

/-- **Arithmetic instruction evaluation.** Read an operand from the input `x` or the preceding
values `r`, then perform the specified operation. Division requires a nonzero right operand;
square root requires a nonnegative operand and returns its nonnegative real square root. -/
inductive Instr.Evaluates {n m : ℕ} (x : Fin n → ℝ) (r : Fin m → ℝ) :
    Instr n m → ℝ → Prop
  | binary {op : BinOp} {a b : Fin n ⊕ Fin m} {z : ℝ}
      (h : op.Evaluates (Sum.elim x r a) (Sum.elim x r b) z) :
      Evaluates x r (.binary op a b) z
  | constant {op : BinOp} {c z : ℝ} {b : Fin n ⊕ Fin m}
      (h : op.Evaluates c (Sum.elim x r b) z) :
      Evaluates x r (.constant op c b) z
  | sqrt {a : Fin n ⊕ Fin m} (h : 0 ≤ Sum.elim x r a) :
      Evaluates x r (.sqrt a) (Real.sqrt (Sum.elim x r a))

/-- **Sign tests.** A branching vertex tests strict positivity, nonnegativity or equality
with zero. -/
inductive SignTest where
  | positive | nonneg | zero

/-- **Passing a sign test.** The tested value satisfies `0 < a`, `0 ≤ a` or `a = 0`,
according to which test was chosen. -/
inductive SignTest.Holds : SignTest → ℝ → Prop
  | positive {a : ℝ} (h : 0 < a) : Holds .positive a
  | nonneg {a : ℝ} (h : 0 ≤ a) : Holds .nonneg a
  | zero {a : ℝ} (h : a = 0) : Holds .zero a

/-- **Computation-tree programs.** A program with `n` input coordinates and `m` preceding
arithmetic results is a YES (`true`) or NO (`false`) leaf, an arithmetic node whose sole
child sees one additional result, or a sign-test node with two children in the same scope
(first for a passing test, second otherwise). At each node, ancestor results are indexed
newest first. -/
inductive Program (n : ℕ) : ℕ → Type
  | leaf {m : ℕ} (accept : Bool) : Program n m
  | compute {m : ℕ} (line : Instr n m) (next : Program n (m + 1)) : Program n m
  | branch {m : ℕ} (test : SignTest) (arg : Fin n ⊕ Fin m)
      (yes no : Program n m) : Program n m

/-- **Evaluation along the reached path.** Given input `x` and preceding results `r`
(newest first), a successful evaluation returns the reached leaf's label and the number of
vertices on its path, including the leaf. A computation must produce a defined value,
prepended to `r` for the child. A sign test evaluates only the selected child. Each
internal vertex adds one to the child's cost. -/
inductive Program.Evaluates {n : ℕ} (x : Fin n → ℝ) :
    {m : ℕ} → (Fin m → ℝ) → Program n m → Bool → ℕ → Prop
  | leaf {m : ℕ} (r : Fin m → ℝ) (b : Bool) : Evaluates x r (.leaf b) b 1
  | compute {m : ℕ} {r : Fin m → ℝ} {line : Instr n m} {next : Program n (m + 1)}
      {z : ℝ} {b : Bool} {k : ℕ} (h : line.Evaluates x r z)
      (run : Evaluates x (Fin.cons z r) next b k) :
      Evaluates x r (.compute line next) b (k + 1)
  | yes {m : ℕ} {r : Fin m → ℝ} {test : SignTest} {arg : Fin n ⊕ Fin m}
      {yes no : Program n m} {b : Bool} {k : ℕ}
      (h : test.Holds (Sum.elim x r arg)) (run : Evaluates x r yes b k) :
      Evaluates x r (.branch test arg yes no) b (k + 1)
  | no {m : ℕ} {r : Fin m → ℝ} {test : SignTest} {arg : Fin n ⊕ Fin m}
      {yes no : Program n m} {b : Bool} {k : ℕ}
      (h : ¬ test.Holds (Sum.elim x r arg)) (run : Evaluates x r no b k) :
      Evaluates x r (.branch test arg yes no) b (k + 1)

/-- **Algebraic computation tree.** A finite rooted program on `x : Fin n → ℝ` starts with
no ancestor results and has a successful run to a YES or NO leaf for every input `x`. A
one-child vertex performs `+`, `-`, `*`, `/` on two available values or with a real
constant on the left, or takes a square root. Available values are inputs and computed
ancestor results. Division by zero and square roots of negative numbers are forbidden on
reached paths only. Two-child vertices test an available value against zero by `>`, `≥`
or `=`. A run counts all vertices it visits, including the root and leaf. -/
structure AlgCompTree (n : ℕ) where
  /-- The finite program, with no preceding computations at its root. -/
  program : Program n 0
  /-- Every input has a defined run from the root to a leaf. -/
  total (x : Fin n → ℝ) : ∃ b k, program.Evaluates x Fin.elim0 b k

/-- **Solving the membership problem.** A tree solves membership in `W ⊆ ℝⁿ` when its
returned label is YES if and only if its input lies in `W`, for every input. The tree
already requires that each input reaches a leaf. -/
def Solves {n : ℕ} (T : AlgCompTree n) (W : Set (Fin n → ℝ)) : Prop :=
  ∀ (x : Fin n → ℝ) (b : Bool) (k : ℕ),
    T.program.Evaluates x Fin.elim0 b k → (b = true ↔ x ∈ W)

/-- **Tree and membership complexity.** `C(T)` is the largest vertex count of a
root-to-leaf run on some input in `ℝⁿ`; `C(W)` is the least `C(T)` over trees on `ℝⁿ`
solving membership in `W`, or `⊤` if there is no such tree. -/
structure ComplexityData (n : ℕ) where
  /-- `C(T)`: the tree complexity. -/
  treeComplexity : AlgCompTree n → ℕ
  /-- `C(T)` is the largest vertex count of a run of `T` on some input. -/
  treeComplexity_isGreatest (T : AlgCompTree n) :
    IsGreatest {k | ∃ x b, T.program.Evaluates x Fin.elim0 b k} (treeComplexity T)
  /-- `C(W)`: the membership complexity. -/
  membershipComplexity : Set (Fin n → ℝ) → ℕ∞
  /-- `C(W)` is the least tree complexity among solvers of `W`. -/
  membershipComplexity_isLeast (W : Set (Fin n → ℝ))
    (h : ∃ T : AlgCompTree n, Solves T W) :
    IsLeast (Set.range fun T : {T : AlgCompTree n // Solves T W} =>
      (treeComplexity T.val : ℕ∞)) (membershipComplexity W)
  /-- `C(W)` is infinite exactly when no tree solves membership in `W`. -/
  membershipComplexity_eq_top (W : Set (Fin n → ℝ)) :
    membershipComplexity W = ⊤ ↔ ¬ ∃ T : AlgCompTree n, Solves T W

/-- **Algebraic computation trees and their complexity.** An algebraic computation tree on
inputs `x₁, …, xₙ ∈ ℝ` is a rooted binary tree whose vertices carry instructions. A
vertex with one child computes `f_v := f₁ ∘ f₂` with `∘ ∈ {+, −, ×, /}`, or
`f_v := c ∘ f₁` for a real constant `c`, or `f_v := √(f₁)`, where each operand is an
input or an ancestor value; divisors are nonzero and square-root arguments nonnegative on
every input reaching the vertex. A vertex with two children tests `f₁ > 0`, `f₁ ≥ 0` or
`f₁ = 0` and branches on the outcome. Each leaf is labelled YES or NO. The tree solves
the membership problem for `W ⊆ ℝⁿ` if every input reaches a leaf labelled YES exactly
when it lies in `W`. `C(T)` is the largest number of vertices on a root-to-leaf path
followed by some input, and `C(W)` is the least complexity of a tree solving membership
for `W` (`⊤` if there is none).

Source: M. Ben-Or, "Lower bounds for algebraic computation trees", Proceedings of the
15th Annual ACM Symposium on Theory of Computing, 1983, pp. 80–86,
https://doi.org/10.1145/800061.808735, Section 2 (the algebraic computation tree model,
`cost(x, T)`, `C(T)` and `C(W)`). -/
def_wanted complexityData (n : ℕ) : ComplexityData n

end Cslib.AlgebraicComputationTreeWanted
