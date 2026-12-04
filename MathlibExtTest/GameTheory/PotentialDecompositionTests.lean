/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PotentialDecomposition
import MathlibExt.GameTheory.PotentialGameComparison
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.PotentialGame

private def profile (a b : Bool) : Bool → Bool := fun i => if i then b else a

private noncomputable def bit (a : Bool) : ℝ := if a then 1 else 0

private noncomputable def common (s : Bool → Bool) : ℝ := bit (s false) * bit (s true)

private noncomputable def cost (i : Bool) (s : Bool → Bool) : ℝ :=
  if i then bit (s false) * (bit (s true) - 3) else (bit (s false) + 2) * bit (s true)

private noncomputable def dummy (i : Bool) (s : Bool → Bool) : ℝ :=
  if i then -(3 * bit (s false)) else 2 * bit (s true)

-- At (1,1) the common cost is 1, but the two player costs are 3 and -2.
example : common (profile true true) = 1 ∧
    cost false (profile true true) = 3 ∧ cost true (profile true true) = -2 := by
  norm_num [common, cost, profile, bit]

-- Check exactness independently by comparing profiles with the opponent's action held fixed.
example : IsExactPotential cost common := by
  apply isExactPotential_iff_forall_eq_off.mpr
  intro i s t h
  cases i
  · have htrue := h true (by decide)
    simp [cost, common, htrue]
    ring
  · have hfalse := h false (by decide)
    simp [cost, common, hfalse]
    ring

-- Check the decomposition of the two cost formulas and both dummy invariances directly.
private theorem cost_eq_common_add_dummy (i : Bool) (s : Bool → Bool) :
    cost i s = common s + dummy i s := by
  cases i <;> simp [cost, common, dummy] <;> ring

private theorem dummy_update (s : Bool → Bool) (i a : Bool) :
    dummy i (Function.update s i a) = dummy i s := by
  cases i <;> simp [dummy]

-- A client can submit the common and dummy costs as witnesses.
example : ∃ Φ, IsExactPotential cost Φ :=
  (exists_exactPotential_iff_coordination_add_dummy cost).mpr
    ⟨common, dummy, cost_eq_common_add_dummy, dummy_update⟩

private noncomputable def asymmetricCost (i : Bool) (s : Bool → Bool) : ℝ :=
  if i then 0 else common s

-- A unilateral cycle (0,0) → (1,0) → (1,1) → (0,1) → (0,0) has cost changes
-- 0, 0, -1, 0. These would have to telescope to zero if an exact potential existed.
private theorem asymmetric_no_exact : ¬ ∃ Φ, IsExactPotential asymmetricCost Φ := by
  rintro ⟨Φ, hΦ⟩
  have h := isExactPotential_iff_forall_eq_off.mp hΦ
  have h₁ := h false (profile false false) (profile true false) (by
    intro j hj
    cases j <;> first | contradiction | rfl)
  have h₂ := h true (profile true false) (profile true true) (by
    intro j hj
    cases j <;> first | contradiction | rfl)
  have h₃ := h false (profile true true) (profile false true) (by
    intro j hj
    cases j <;> first | contradiction | rfl)
  have h₄ := h true (profile false true) (profile false false) (by
    intro j hj
    cases j <;> first | contradiction | rfl)
  norm_num [asymmetricCost, common, profile, bit] at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

example : ¬ ∃ (P : (Bool → Bool) → ℝ) (d : Bool → (Bool → Bool) → ℝ),
    (∀ i s, asymmetricCost i s = P s + d i s) ∧
      (∀ s i a, d i (Function.update s i a) = d i s) :=
  (exists_exactPotential_iff_coordination_add_dummy asymmetricCost).not.mp asymmetric_no_exact

-- A player with no strategies leaves no profiles. The forward implication needs no
-- inhabited-strategy assumption: the exactness check below has no profile to compare.
example (c : Unit → (Unit → Empty) → ℝ) :
    ∃ (P : (Unit → Empty) → ℝ) (d : Unit → (Unit → Empty) → ℝ),
      (∀ i s, c i s = P s + d i s) ∧
        (∀ s i a, d i (Function.update s i a) = d i s) := by
  apply (exists_exactPotential_iff_coordination_add_dummy c).mp
  refine ⟨fun _ => 0, isExactPotential_iff_forall_eq_off.mpr ?_⟩
  intro _ s _ _
  exact nomatch s ()

-- With no players there is no unilateral comparison to check.
example : ∃ Φ, IsExactPotential (S := fun _ : Fin 0 => Bool) (fun _ _ => 0) Φ := by
  refine ⟨fun _ => 0, isExactPotential_iff_forall_eq_off.mpr ?_⟩
  intro i
  exact Fin.elim0 i
