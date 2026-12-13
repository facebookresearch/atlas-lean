/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Differential
import Mathlib.Tactic

/-!
# Comparison with the horizontal and vertical boundaries on the rectangle
-/

public noncomputable section
namespace CellularHomology.ProjectiveProduct
variable {m n : ℕ} {A : Type} [AddCommGroup A]

-- Apply the actual one-variable boundary (or its transpose), with no cells beyond either end.
def oneAxis (co : Bool) (f : Fin (m + 1) → A) (i : Fin (m + 1)) : A :=
  match (factor m).symm i with
  | .inl _ => 0
  | .inr (.inl p) => if co then 0 else 2 • f (high p)
  | .inr (.inr p) => if co then 2 • f (low p) else 0

private lemma oneAxis_label (co : Bool) (f : Fin (m + 1) → A) (u) :
    oneAxis co f (factor m u) = match u with
      | .inl _ => 0
      | .inr (.inl p) => if co then 0 else 2 • f (high p)
      | .inr (.inr p) => if co then 2 • f (low p) else 0 := by
  unfold oneAxis; rw [Equiv.symm_apply_apply]

/-- **The differential on product cells is the signed sum of the two projective differentials.**
On the finite rectangle of cell coefficients for $\mathbb{RP}^m\times\mathbb{RP}^n$, the
boundary at $(i,j)$ is its horizontal boundary plus $(-1)^i$ times its vertical boundary.
Replacing each one-factor boundary by its transpose gives the cellular coboundary with the
same sign. Each factor has differential $2$ from each positive even cell to the preceding odd cell.

Source: Derived here for the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 1, printed p. 280; Example 2.42, printed p. 144, and the product-cell formula
in §3.B, printed pp. 269–270, are background. -/
lemma grid_formula (co : Bool) (f : Fin (m + 1) × Fin (n + 1) → A) (z : Position m n) :
    let b := bidegree z
    differential co (f ∘ bidegree) z = oneAxis co (fun i => f (i,b.2)) b.1 +
      orient b.1.val (oneAxis co (fun j => f (b.1,j)) b.2) := by
  dsimp only
  cases co <;> rcases z with ⟨i,j⟩ | a | a <;> try cases a
  all_goals simp only [bidegree, Equiv.trans_apply, Equiv.prodCongr_apply, pairLabels,
    Equiv.coe_fn_mk, differential, Function.comp_apply, Bool.false_eq_true, ite_false, ite_true]
  all_goals simp only [Prod.map_apply, oneAxis_label]
  all_goals simp [factor_apply, factorCell, orient, low, high, two_nsmul]
  all_goals abel

end CellularHomology.ProjectiveProduct
