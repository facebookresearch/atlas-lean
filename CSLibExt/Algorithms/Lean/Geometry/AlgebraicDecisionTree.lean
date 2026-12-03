/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Bounded-degree algebraic decision trees

Each test evaluates a polynomial directly on the real input. Unlike an algebraic computation
tree, this model has no separate arithmetic nodes or saved intermediate values.

See D. G. Kirkpatrick and R. Seidel, “The ultimate planar convex hull algorithm?”,
*SIAM Journal on Computing* 15(1) (1986), 287–299, §5, p. 295,
<https://doi.org/10.1137/0215021>, and D. M. Mount, *CMSC 754: Computational Geometry*,
Spring 2020, Lecture 3, “Lower Bound (Optional),” pp. 20–21.
-/

namespace Cslib.Algorithms.Lean.Geometry

/-- **Algebraic decision tree.** A tree on $N$ real coordinates and of order $d$ has yes/no
leaves and internal tests labelled by polynomials of total degree at most $d$. Each test
has three children for negative, zero, and positive evaluation, in that order. The input
dimension $N$ and order $d$ are positive. -/
public inductive AlgebraicDecisionTree (N d : ℕ) [NeZero N] [NeZero d] where
  | leaf (answer : Bool)
  | branch (test : MvPolynomial (Fin N) ℝ) (hdegree : test.totalDegree ≤ d)
      (negative zero positive : AlgebraicDecisionTree N d)

namespace AlgebraicDecisionTree

variable {N d : ℕ} [NeZero N] [NeZero d]

/-- Follow the sign at each test. Return the leaf's answer and the number of tests taken;
reaching a leaf does not itself count as a test. -/
public noncomputable def run : AlgebraicDecisionTree N d → (Fin N → ℝ) → Bool × ℕ
  | .leaf a, _ => (a, 0)
  | .branch f _ neg zero pos, x =>
      let v := MvPolynomial.eval x f
      let r := if v < 0 then run neg x else if v = 0 then run zero x else run pos x
      (r.1, r.2 + 1)

/-- The height is the largest number of internal tests on a root-to-leaf path. -/
public def height : AlgebraicDecisionTree N d → ℕ
  | .leaf _ => 0
  | .branch _ _ neg zero pos => max (height neg) (max (height zero) (height pos)) + 1

/-- A tree decides $W$ when its answer is yes exactly on the inputs in $W$. -/
public def Decides (t : AlgebraicDecisionTree N d) (W : Set (Fin N → ℝ)) : Prop :=
  ∀ x, (t.run x).1 = true ↔ x ∈ W

/-- A leaf returns its label after no tests. -/
@[simp] public theorem run_leaf (a : Bool) (x : Fin N → ℝ) :
    (leaf (d := d) a).run x = (a, 0) := by
  simp only [run]

/-- A test follows the child selected by the sign of its polynomial and charges one test. -/
public theorem run_branch (f : MvPolynomial (Fin N) ℝ) (hf : f.totalDegree ≤ d)
    (neg zero pos : AlgebraicDecisionTree N d) (x : Fin N → ℝ) :
    (branch f hf neg zero pos).run x =
      let v := MvPolynomial.eval x f
      let r := if v < 0 then neg.run x else if v = 0 then zero.run x else pos.run x
      (r.1, r.2 + 1) := by
  simp only [run]

/-- A leaf has height zero. -/
@[simp] public theorem height_leaf (a : Bool) : (leaf (N := N) (d := d) a).height = 0 := by
  simp only [height]

/-- The height of a test is one plus the maximum of the heights of its three children. -/
public theorem height_branch (f : MvPolynomial (Fin N) ℝ)
    (hf : f.totalDegree ≤ d) (neg zero pos : AlgebraicDecisionTree N d) :
    (branch f hf neg zero pos).height = max neg.height (max zero.height pos.height) + 1 := by
  simp only [height]

/-- Every input uses at most the tree's height in tests. The bound can be strict when some
syntactic paths cannot be taken on any input. -/
public theorem run_steps_le_height (t : AlgebraicDecisionTree N d) (x : Fin N → ℝ) :
    (t.run x).2 ≤ t.height := by
  induction t with
  | leaf a => simp
  | branch f hf neg zero pos ihneg ihzero ihpos =>
    rw [run_branch, height_branch]
    dsimp only
    split_ifs
    · exact Nat.add_le_add_right (ihneg.trans (le_max_left _ _)) 1
    · exact Nat.add_le_add_right (ihzero.trans ((le_max_left _ _).trans (le_max_right _ _))) 1
    · exact Nat.add_le_add_right (ihpos.trans ((le_max_right _ _).trans (le_max_right _ _))) 1

/-- Deciding a set is equivalent to pointwise agreement of the returned answer with membership. -/
public theorem decides_iff (t : AlgebraicDecisionTree N d) (W : Set (Fin N → ℝ)) :
    t.Decides W ↔ ∀ x, (t.run x).1 = true ↔ x ∈ W := by
  simp only [Decides]

end AlgebraicDecisionTree
end Cslib.Algorithms.Lean.Geometry
