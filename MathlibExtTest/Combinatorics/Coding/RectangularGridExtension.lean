/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.RectangularGridExtension
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Rectangular and degenerate low-degree extensions

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.5.2, Lemma 7.48, p. 250, concerns interpolation on a common grid.
The unequal-grid and empty-axis checks below are examples of the generalization proved here.
-/

open MvPolynomial MathlibExt.RectangularGridExtension

namespace MathlibExtTest.RectangularGridExtension

/-- **A six-node grid over seven elements.** Use nodes $0,1$ on the first axis and $1,2,4$
on the second. The table $xy^2$ extends with degrees one and two, total degree three. The
box dimension is six, and the extension at the off-grid point $(3,5)$ is five modulo seven.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.5.2, Lemma 7.48, p. 250, states the degree bounds for $H^m$.
The six-node example, its dimension and the off-grid evaluation are computed here. -/
public theorem six_nodes :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let H : Bool → Finset (ZMod 7) := fun i ↦ if i then {1, 2, 4} else {0, 1}
    let p := extend H (fun x ↦ (x false).val * (x true).val ^ 2)
    Module.finrank (ZMod 7) (box H) = 6 ∧ p.degreeOf false = 1 ∧ p.degreeOf true = 2 ∧
      p.totalDegree = 3 ∧ eval (fun i ↦ if i then 5 else 3) p = 5 := by
  intro _ H p
  have hc : (H false).card = 2 ∧ (H true).card = 3 := by decide
  have hn (i : Bool) : (H i).Nonempty := by cases i <;> decide
  obtain ⟨hev, hi, ht⟩ := sharp H hn
  simp only [Fintype.prod_bool, Fintype.sum_bool, hc.1, hc.2] at hev hi ht
  have hp : extend H (fun x ↦ (x true).val ^ (3 - 1) * (x false).val ^ (2 - 1)) = p := by
    dsimp [p]; congr 1; funext x; simp [mul_comm]
  rw [hp] at hev hi ht
  refine ⟨by simpa [Fintype.prod_bool, hc] using (cardinal_basis H).2, hi false, hi true, ht, ?_⟩
  rw [hev]; decide

-- An empty coordinate node set forces the support box to zero, not degreeOf < 0.
example : box (fun _ : Unit ↦ (∅ : Finset ℚ)) = ⊥ :=
  (empty_axis _ () rfl (fun _ ↦ 0)).1

-- With no axes, there is one empty tuple and the box consists of the constants.
example : Module.finrank ℚ (box (fun i : Fin 0 ↦ Fin.elim0 i : Fin 0 → Finset ℚ)) = 1 := by
  simpa using (cardinal_basis (fun i : Fin 0 ↦ Fin.elim0 i : Fin 0 → Finset ℚ)).2

end MathlibExtTest.RectangularGridExtension
