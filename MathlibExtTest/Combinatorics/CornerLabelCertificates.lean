/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CornerLabelCertificates
public meta import MathlibExt.Combinatorics.CornerLabelCertificates
import Mathlib.Tactic

open CornerLabels
#guard locate (4,7) (2,3) (true,false) == (2,7)
#guard locate (4,7) (2,3) (false,true) == (4,4)
#guard separated (0,0) (2,3) (2,1) (1,1)
#guard !(separated (0,0) (2,3) (1,1) (1,1))
#guard separated (-3,-1) (1,1) (-2,0) (3,3)
example : Fintype.card (Fin 2 → Bool × Bool) = 16 := by decide

/-! Both directions of `certificates` on two unit squares anchored at `(0,0)` and `(1,0)`. -/

/-- The anchors of the two-label example. -/
def anc : Fin 2 → ℚ × ℚ := ![(0, 0), (1, 0)]
/-- The label sizes of the two-label example: two unit squares. -/
def sz : Fin 2 → ℚ × ℚ := ![(1, 1), (1, 1)]

theorem sz_pos : ∀ i, 0 < (sz i).1 ∧ 0 < (sz i).2 := by
  intro i; fin_cases i <;> norm_num [sz]

/-- From a feasible placement (the anchors themselves as lower corners) to a passing
certificate. -/
theorem two_label_certificate : ∃ c : Fin 2 → Bool × Bool, ∀ i j, i ≠ j →
    separated (locate (anc i) (sz i) (c i)) (sz i) (locate (anc j) (sz j) (c j)) (sz j) =
      true := by
  refine ((certificates 2 anc sz sz_pos).2).2 ⟨anc, ?_, ?_⟩
  · intro i; simp [Anchored]
  · rintro i j hij ⟨z, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp_all [anc, sz] <;> linarith

/-- From that passing certificate back to a feasible placement. -/
example : ∃ p : Fin 2 → ℚ × ℚ, (∀ i, Anchored (anc i) (sz i) (p i)) ∧
    ∀ i j, i ≠ j → ¬ ∃ z : ℚ × ℚ,
      ((p i).1 < z.1 ∧ z.1 < (p i).1+(sz i).1 ∧ (p i).2 < z.2 ∧ z.2 < (p i).2+(sz i).2) ∧
      ((p j).1 < z.1 ∧ z.1 < (p j).1+(sz j).1 ∧ (p j).2 < z.2 ∧ z.2 < (p j).2+(sz j).2) :=
  ((certificates 2 anc sz sz_pos).2).1 two_label_certificate

/-- The empty input has exactly one (empty) certificate. -/
example : Fintype.card (Fin 0 → Bool × Bool) = 1 :=
  (certificates 0 Fin.elim0 Fin.elim0 (fun i => i.elim0)).1.trans (pow_zero 4)
