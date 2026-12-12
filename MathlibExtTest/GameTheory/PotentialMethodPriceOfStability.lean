/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialMethodPriceOfStability

namespace MathlibExtTest.GameTheory.PotentialMethodPriceOfStability

open MathlibExt.GameTheory.PotentialGame
open MathlibExt.GameTheory.NoRegretDynamics (socialCost)
open MathlibExt.GameTheory.PriceOfAnarchy (optCost pureNashEquilibria IsPriceOfStability)

/-- Two players each choose a link `0` or `1`; player `i` pays its link index plus one. -/
def linkCost (i : Fin 2) (s : (i : Fin 2) → Fin 2) : ℝ := ((s i).val : ℝ) + 1

/-- The social cost counts both links. -/
private theorem socialCost_linkCost (s : (i : Fin 2) → Fin 2) :
    socialCost linkCost s = ((s 0).val : ℝ) + ((s 1).val : ℝ) + 2 := by
  simp only [socialCost, linkCost, Fin.sum_univ_two]
  ring

/-- A deviation only changes the deviator's own bill, so the social cost is an exact
potential. -/
private theorem isExactPotential_linkCost :
    IsExactPotential linkCost (socialCost linkCost) := by
  intro s i a
  fin_cases i
  · have e0 : (Function.update s 0 a) 0 = a := by simp
    have e1 : (Function.update s 0 a) 1 = s 1 := by simp
    simp only [Fin.mk_zero, socialCost, linkCost, Fin.sum_univ_two, e0, e1]
    ring
  · have e0 : (Function.update s 1 a) 0 = s 0 := by simp
    have e1 : (Function.update s 1 a) 1 = a := by simp
    simp only [Fin.mk_one, socialCost, linkCost, Fin.sum_univ_two, e0, e1]
    ring

/-- Both players on link `0` minimize the potential. -/
private theorem isMin_linkCost (t : (i : Fin 2) → Fin 2) :
    socialCost linkCost (fun _ => 0) ≤ socialCost linkCost t := by
  have e : socialCost linkCost (fun _ => 0) = 2 := by
    rw [socialCost_linkCost]
    simp
  have h0 : (0 : ℝ) ≤ ((t 0).val : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ ((t 1).val : ℝ) := Nat.cast_nonneg _
  rw [e, socialCost_linkCost]
  linarith

/-- Every profile costs at least two. -/
private theorem two_le_socialCost_linkCost (s : (i : Fin 2) → Fin 2) :
    2 ≤ socialCost linkCost s := by
  rw [socialCost_linkCost]
  have h0 : (0 : ℝ) ≤ ((s 0).val : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ ((s 1).val : ℝ) := Nat.cast_nonneg _
  linarith

/-- The optimal social cost is positive. -/
private theorem optCost_linkCost_pos : 0 < optCost linkCost := by
  have hle : (2 : ℝ) ≤ optCost linkCost := le_ciInf two_le_socialCost_linkCost
  linarith

/-- Both players on link `0` form a pure Nash equilibrium of optimal cost. -/
example : IsPureNash linkCost (fun _ => 0) ∧
    ∀ t, socialCost linkCost (fun _ => 0) ≤ (1 * 1) * socialCost linkCost t := by
  obtain ⟨hfirst, -⟩ := isPureNash_and_priceOfStability_le_of_potential_bounds
    linkCost (socialCost linkCost) 1 1 one_pos one_pos isExactPotential_linkCost
    (fun t => by rw [div_one]) (fun t => by rw [one_mul])
  exact hfirst (fun _ => 0) isMin_linkCost

/-- The price of stability of the two-link game exists and is at most one. -/
example :
    ∃ ρ : ℝ, IsPriceOfStability linkCost (pureNashEquilibria linkCost) ρ ∧ ρ ≤ 1 * 1 := by
  obtain ⟨-, hsecond⟩ := isPureNash_and_priceOfStability_le_of_potential_bounds
    linkCost (socialCost linkCost) 1 1 one_pos one_pos isExactPotential_linkCost
    (fun t => by rw [div_one]) (fun t => by rw [one_mul])
  exact hsecond optCost_linkCost_pos

/-- Both players on link `1` is not an equilibrium: player `0` gains by moving to link `0`. -/
example : ¬ IsPureNash linkCost (fun _ => 1) := by
  intro h
  have h0 := h 0 0
  have e : (Function.update (fun _ : Fin 2 => (1 : Fin 2)) 0 0) 0 = 0 := by simp
  have v1 : ((1 : Fin 2).val : ℝ) = 1 := by simp
  have v0 : ((0 : Fin 2).val : ℝ) = 0 := by simp
  simp only [linkCost, e, v1, v0] at h0
  linarith

/-- The social cost shifted up by two: still an exact potential for `linkCost`, since
shifting by a constant does not change unilateral differences, but no longer the social
cost itself. -/
private def shiftedPotential (s : (i : Fin 2) → Fin 2) : ℝ :=
  socialCost linkCost s + 2

/-- The shifted potential is exact: the constant cancels in every unilateral
difference. -/
private theorem isExactPotential_shiftedPotential :
    IsExactPotential linkCost shiftedPotential := by
  intro s i a
  have h := isExactPotential_linkCost s i a
  simp only [shiftedPotential]
  linarith

/-- The shifted potential dominates the social cost: `C / 1 ≤ Φ`. -/
private theorem lower_shiftedPotential (t : (i : Fin 2) → Fin 2) :
    socialCost linkCost t / 1 ≤ shiftedPotential t := by
  rw [div_one]
  simp only [shiftedPotential]
  linarith

/-- The shifted potential is at most twice the social cost, since every profile costs at
least two: `Φ ≤ 2 * C`. -/
private theorem upper_shiftedPotential (t : (i : Fin 2) → Fin 2) :
    shiftedPotential t ≤ 2 * socialCost linkCost t := by
  have hC := two_le_socialCost_linkCost t
  simp only [shiftedPotential]
  linarith

/-- Both players on link `0` minimize the shifted potential too. -/
private theorem isMin_shiftedPotential (t : (i : Fin 2) → Fin 2) :
    shiftedPotential (fun _ => 0) ≤ shiftedPotential t := by
  have h := isMin_linkCost t
  simp only [shiftedPotential]
  linarith

/-- With the shifted potential the factor is genuinely `A * B = 1 * 2`: the equilibrium
on link `0` costs at most twice every profile. -/
example : IsPureNash linkCost (fun _ => 0) ∧
    ∀ t, socialCost linkCost (fun _ => 0) ≤ (1 * 2) * socialCost linkCost t := by
  obtain ⟨hfirst, -⟩ := isPureNash_and_priceOfStability_le_of_potential_bounds
    linkCost shiftedPotential 1 2 one_pos two_pos isExactPotential_shiftedPotential
    lower_shiftedPotential upper_shiftedPotential
  exact hfirst (fun _ => 0) isMin_shiftedPotential

/-- The price of stability of the two-link game is at most two, via the shifted
potential. -/
example :
    ∃ ρ : ℝ, IsPriceOfStability linkCost (pureNashEquilibria linkCost) ρ ∧ ρ ≤ 1 * 2 := by
  obtain ⟨-, hsecond⟩ := isPureNash_and_priceOfStability_le_of_potential_bounds
    linkCost shiftedPotential 1 2 one_pos two_pos isExactPotential_shiftedPotential
    lower_shiftedPotential upper_shiftedPotential
  exact hsecond optCost_linkCost_pos

/-- Two players share two links; a link used by `n` players delays each of them by `n`.
Unlike `linkCost`, each player's cost depends on the other player's choice. -/
private noncomputable def congestedLinks :
    CongestionGame (Fin 2) (Fin 2) (fun _ => Fin 2) where
  uses _ a := {a}
  delay _ n := n

/-- Choosing `a` uses exactly the link `a`. -/
private theorem uses_congestedLinks (i : Fin 2) (a : Fin 2) :
    congestedLinks.uses i a = {a} := rfl

/-- The delay of a link is its load. -/
private theorem delay_congestedLinks (e : Fin 2) (n : ℕ) :
    congestedLinks.delay e n = (n : ℝ) := rfl

/-- Both players on link `0`: social cost `4`. -/
private theorem socialCost_congestedLinks_00 :
    socialCost congestedLinks.cost ![0, 0] = 4 := by
  have l0 : congestedLinks.load ![0, 0] 0 = 2 := by decide
  simp only [socialCost, CongestionGame.cost, uses_congestedLinks, Finset.sum_singleton,
    delay_congestedLinks, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, l0]
  norm_num

/-- Split profile `![0, 1]`: social cost `2`. -/
private theorem socialCost_congestedLinks_01 :
    socialCost congestedLinks.cost ![0, 1] = 2 := by
  have l0 : congestedLinks.load ![0, 1] 0 = 1 := by decide
  have l1 : congestedLinks.load ![0, 1] 1 = 1 := by decide
  simp only [socialCost, CongestionGame.cost, uses_congestedLinks, Finset.sum_singleton,
    delay_congestedLinks, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, l0, l1]
  norm_num

/-- Split profile `![1, 0]`: social cost `2`. -/
private theorem socialCost_congestedLinks_10 :
    socialCost congestedLinks.cost ![1, 0] = 2 := by
  have l0 : congestedLinks.load ![1, 0] 0 = 1 := by decide
  have l1 : congestedLinks.load ![1, 0] 1 = 1 := by decide
  simp only [socialCost, CongestionGame.cost, uses_congestedLinks, Finset.sum_singleton,
    delay_congestedLinks, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, l0, l1]
  norm_num

/-- Both players on link `1`: social cost `4`. -/
private theorem socialCost_congestedLinks_11 :
    socialCost congestedLinks.cost ![1, 1] = 4 := by
  have l1 : congestedLinks.load ![1, 1] 1 = 2 := by decide
  simp only [socialCost, CongestionGame.cost, uses_congestedLinks, Finset.sum_singleton,
    delay_congestedLinks, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, l1]
  norm_num

/-- Both players on link `0`: potential `3`. -/
private theorem potential_congestedLinks_00 :
    congestedLinks.potential ![0, 0] = 3 := by
  have l0 : congestedLinks.load ![0, 0] 0 = 2 := by decide
  have l1 : congestedLinks.load ![0, 0] 1 = 0 := by decide
  simp only [CongestionGame.potential, delay_congestedLinks, Fin.sum_univ_two, l0, l1,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- Split profile `![0, 1]`: potential `2`. -/
private theorem potential_congestedLinks_01 :
    congestedLinks.potential ![0, 1] = 2 := by
  have l0 : congestedLinks.load ![0, 1] 0 = 1 := by decide
  have l1 : congestedLinks.load ![0, 1] 1 = 1 := by decide
  simp only [CongestionGame.potential, delay_congestedLinks, Fin.sum_univ_two, l0, l1,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- Split profile `![1, 0]`: potential `2`. -/
private theorem potential_congestedLinks_10 :
    congestedLinks.potential ![1, 0] = 2 := by
  have l0 : congestedLinks.load ![1, 0] 0 = 1 := by decide
  have l1 : congestedLinks.load ![1, 0] 1 = 1 := by decide
  simp only [CongestionGame.potential, delay_congestedLinks, Fin.sum_univ_two, l0, l1,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- Both players on link `1`: potential `3`. -/
private theorem potential_congestedLinks_11 :
    congestedLinks.potential ![1, 1] = 3 := by
  have l0 : congestedLinks.load ![1, 1] 0 = 0 := by decide
  have l1 : congestedLinks.load ![1, 1] 1 = 2 := by decide
  simp only [CongestionGame.potential, delay_congestedLinks, Fin.sum_univ_two, l0, l1,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- A profile is determined by its two coordinates. -/
private theorem profile_eq_cons (t : Fin 2 → Fin 2) : ![t 0, t 1] = t := by
  ext i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- To prove something for every profile it suffices to check the four `![a, b]`
profiles. -/
private theorem forall_profile_of_forall_cons {P : (Fin 2 → Fin 2) → Prop}
    (h : ∀ a b : Fin 2, P ![a, b]) : ∀ t, P t := by
  intro t
  have h' := h (t 0) (t 1)
  rw [profile_eq_cons t] at h'
  exact h'

/-- The Rosenthal potential dominates half the social cost: `C / 2 ≤ Φ`. -/
private theorem lower_congestedLinks :
    ∀ t, socialCost congestedLinks.cost t / 2 ≤ congestedLinks.potential t := by
  refine forall_profile_of_forall_cons fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp only [Fin.mk_zero, Fin.mk_one] <;>
    norm_num [socialCost_congestedLinks_00, socialCost_congestedLinks_01,
      socialCost_congestedLinks_10, socialCost_congestedLinks_11, potential_congestedLinks_00,
      potential_congestedLinks_01, potential_congestedLinks_10, potential_congestedLinks_11]

/-- The Rosenthal potential is at most the social cost: `Φ ≤ 1 * C`. -/
private theorem upper_congestedLinks :
    ∀ t, congestedLinks.potential t ≤ 1 * socialCost congestedLinks.cost t := by
  refine forall_profile_of_forall_cons fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp only [Fin.mk_zero, Fin.mk_one] <;>
    norm_num [socialCost_congestedLinks_00, socialCost_congestedLinks_01,
      socialCost_congestedLinks_10, socialCost_congestedLinks_11, potential_congestedLinks_00,
      potential_congestedLinks_01, potential_congestedLinks_10, potential_congestedLinks_11]

/-- The split profile `![0, 1]` minimizes the Rosenthal potential. -/
private theorem isMin_congestedLinks :
    ∀ t, congestedLinks.potential ![0, 1] ≤ congestedLinks.potential t := by
  rw [potential_congestedLinks_01]
  refine forall_profile_of_forall_cons fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp only [Fin.mk_zero, Fin.mk_one] <;>
    norm_num [potential_congestedLinks_00, potential_congestedLinks_01,
      potential_congestedLinks_10, potential_congestedLinks_11]

/-- Every profile costs at least two. -/
private theorem two_le_socialCost_congestedLinks :
    ∀ t, 2 ≤ socialCost congestedLinks.cost t := by
  refine forall_profile_of_forall_cons fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp only [Fin.mk_zero, Fin.mk_one] <;>
    norm_num [socialCost_congestedLinks_00, socialCost_congestedLinks_01,
      socialCost_congestedLinks_10, socialCost_congestedLinks_11]

/-- The optimal social cost is positive. -/
private theorem optCost_congestedLinks_pos : 0 < optCost congestedLinks.cost := by
  have hle : (2 : ℝ) ≤ optCost congestedLinks.cost :=
    le_ciInf two_le_socialCost_congestedLinks
  linarith

/-- In the congestion game the potential differs from the social cost and the factor
`A * B = 2 * 1` is non-trivial: the split profile is an equilibrium costing at most
twice every profile. -/
example : IsPureNash congestedLinks.cost ![0, 1] ∧
    ∀ t, socialCost congestedLinks.cost ![0, 1]
      ≤ (2 * 1) * socialCost congestedLinks.cost t := by
  obtain ⟨hfirst, -⟩ := isPureNash_and_priceOfStability_le_of_potential_bounds
    congestedLinks.cost congestedLinks.potential 2 1 two_pos one_pos
    congestedLinks.isExactPotential_potential lower_congestedLinks upper_congestedLinks
  exact hfirst ![0, 1] isMin_congestedLinks

/-- The price of stability of the congestion game is at most two. -/
example :
    ∃ ρ : ℝ, IsPriceOfStability congestedLinks.cost
      (pureNashEquilibria congestedLinks.cost) ρ ∧ ρ ≤ 2 * 1 := by
  obtain ⟨-, hsecond⟩ := isPureNash_and_priceOfStability_le_of_potential_bounds
    congestedLinks.cost congestedLinks.potential 2 1 two_pos one_pos
    congestedLinks.isExactPotential_potential lower_congestedLinks upper_congestedLinks
  exact hsecond optCost_congestedLinks_pos

end MathlibExtTest.GameTheory.PotentialMethodPriceOfStability
