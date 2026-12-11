/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ConstrainedPseudoMarket
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Bounded

/-!
Two agents and two objects with unit demand and unit supply, the model of Hylland and Zeckhauser:
the constraint system has the trivial inequality `(0, 0)`, one unit-demand inequality per agent,
which is that agent's individual constraint, and one supply inequality per object, which is priced.
Each agent gets the object it values most at zero prices; this is a pseudo-market equilibrium, the
two agents are of equal type, and neither envies the other.
-/

namespace MathlibExt.GameTheory.Matching.ConstrainedPseudoMarket.Tests

open Finset Classical

-- `-1` at `(i, l)`, so that the inequality `(negEntry i l, 0)` says `x i l ≥ 0`.
private def negEntry (i l : Fin 2) : Fin 2 → Fin 2 → ℝ := fun j m => if j = i ∧ m = l then -1 else 0

-- The unit-demand coefficients of agent `i` and the supply coefficients of object `l`.
private def row (i : Fin 2) : Fin 2 → Fin 2 → ℝ := fun j _ => if j = i then 1 else 0

private def col (l : Fin 2) : Fin 2 → Fin 2 → ℝ := fun _ m => if m = l then 1 else 0

private theorem pairing_negEntry (i l : Fin 2) (x : Fin 2 → Fin 2 → ℝ) :
    pairing (negEntry i l) x = -x i l := by
  fin_cases i <;> fin_cases l <;> simp [pairing, negEntry, Fin.sum_univ_two]

private theorem pairing_row (i : Fin 2) (x : Fin 2 → Fin 2 → ℝ) :
    pairing (row i) x = ∑ l, x i l := by
  fin_cases i <;> simp [pairing, row, Fin.sum_univ_two]

private theorem pairing_col (l : Fin 2) (x : Fin 2 → Fin 2 → ℝ) :
    pairing (col l) x = ∑ i, x i l := by
  fin_cases l <;> simp [pairing, col, Fin.sum_univ_two]

private theorem pairing_zero (x : Fin 2 → Fin 2 → ℝ) : pairing 0 x = 0 := by
  simp [pairing]

-- The feasible assignments.
private def feasibleHZ : Set (Fin 2 → Fin 2 → ℝ) :=
  {x | (∀ i l, 0 ≤ x i l) ∧ (∀ i, ∑ l, x i l ≤ 1) ∧ ∀ l, ∑ i, x i l ≤ 1}

private theorem le_one_of_mem {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleHZ) (i l : Fin 2) :
    x i l ≤ 1 :=
  (single_le_sum (fun m _ => hx.1 i m) (mem_univ l)).trans (hx.2.1 i)

private noncomputable def hz : ConstrainedAllocationProblem (Fin 2) (Fin 2) where
  amount _ := 1
  amount_pos _ := one_pos
  utility i y := if i = 0 then 2 * y 0 + y 1 else y 0 + 2 * y 1
  feasible := feasibleHZ
  nonneg _ hx := hx.1
  bounded := (Metric.isBounded_Icc (0 : Fin 2 → Fin 2 → ℝ) 1).subset fun x hx =>
    ⟨fun i l => hx.1 i l, fun i l => le_one_of_mem hx i l⟩
  polyhedron := by
    refine ⟨(univ ×ˢ univ).image (fun il : Fin 2 × Fin 2 => (negEntry il.1 il.2, (0 : ℝ))) ∪
      univ.image (fun i => (row i, (1 : ℝ))) ∪ univ.image (fun l => (col l, (1 : ℝ))), ?_⟩
    ext x
    simp only [feasibleHZ, Set.mem_ofPred_eq, mem_union, mem_image, mem_product, mem_univ,
      true_and]
    constructor
    · rintro ⟨h0, hr, hc⟩ h ((⟨⟨i, l⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨l, rfl⟩)
      · rw [pairing_negEntry]; linarith [h0 i l]
      · rw [pairing_row]; exact hr i
      · rw [pairing_col]; exact hc l
    · intro h
      refine ⟨fun i l => ?_, fun i => ?_, fun l => ?_⟩
      · have := h _ (Or.inl (Or.inl ⟨(i, l), rfl⟩))
        rw [pairing_negEntry] at this; linarith
      · have := h _ (Or.inl (Or.inr ⟨i, rfl⟩))
        rwa [pairing_row] at this
      · have := h _ (Or.inr ⟨l, rfl⟩)
        rwa [pairing_col] at this

private theorem lowerContourSet_feasibleHZ : lowerContourSet feasibleHZ = feasibleHZ := by
  ext x
  constructor
  · rintro ⟨h0, x', hx', hle⟩
    refine ⟨h0, fun i => ?_, fun l => ?_⟩
    · exact (sum_le_sum fun l _ => hle i l).trans (hx'.2.1 i)
    · exact (sum_le_sum fun i _ => hle i l).trans (hx'.2.2 l)
  · intro hx
    exact ⟨hx.1, x, hx, le_rfl⟩

-- The constraint system: the trivial inequality, unit demand and unit supply.
private noncomputable def omegaHZ : ConstraintSystem hz where
  ineqs := {(0, 0), (row 0, 1), (row 1, 1), (col 0, 1), (col 1, 1)}
  coeff_nonneg := by
    intro c hc i l
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp only [row, col, Pi.zero_apply] <;>
      (try split_ifs) <;> norm_num
  rhs_nonneg := by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num
  inter_eq := by
    change _ = lowerContourSet feasibleHZ
    rw [lowerContourSet_feasibleHZ]
    ext x
    simp only [feasibleHZ, Set.mem_ofPred_eq, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, pairing_zero, pairing_row, pairing_col, le_refl, true_and]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      exact ⟨h0, fun i => by fin_cases i <;> assumption, fun l => by fin_cases l <;> assumption⟩
    · rintro ⟨h0, hr, hc⟩
      exact ⟨h0, hr 0, hr 1, hc 0, hc 1⟩
  existsUnique_rhs_eq_zero := by
    refine ⟨(0, 0), ⟨by simp, rfl⟩, ?_⟩
    rintro c ⟨hc, h0⟩
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem zeroIneq_omegaHZ : omegaHZ.zeroIneq = (0, 0) :=
  (omegaHZ.eq_zeroIneq (by simp [omegaHZ]) rfl).symm

-- The individual constraints of agent `i` are its unit-demand inequality only.
private theorem isIndividual_iff (i : Fin 2) (c : (Fin 2 → Fin 2 → ℝ) × ℝ) :
    omegaHZ.IsIndividual i c ↔ c = (row i, 1) := by
  constructor
  · rintro ⟨hc, hne, hzero⟩
    rw [zeroIneq_omegaHZ] at hne
    simp only [omegaHZ, mem_insert, mem_singleton] at hc
    have hrow : ∀ j, row j j 0 ≠ 0 := fun j => by simp [row]
    have hcol : ∀ j l, col l j l ≠ 0 := fun j l => by simp [col]
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · fin_cases i
      · rfl
      · exact absurd (hzero 0 (by decide) 0) (hrow 0)
    · fin_cases i
      · exact absurd (hzero 1 (by decide) 0) (hrow 1)
      · rfl
    · fin_cases i
      · exact absurd (hzero 1 (by decide) 0) (hcol 1 0)
      · exact absurd (hzero 0 (by decide) 0) (hcol 0 0)
    · fin_cases i
      · exact absurd (hzero 1 (by decide) 1) (hcol 1 1)
      · exact absurd (hzero 0 (by decide) 1) (hcol 0 1)
  · rintro rfl
    refine ⟨by fin_cases i <;> simp [omegaHZ], ?_, fun j hj l => by simp [row, hj]⟩
    rw [zeroIneq_omegaHZ]
    simp

-- The priced inequalities are the two supply inequalities.
private theorem isPriced_iff (c : (Fin 2 → Fin 2 → ℝ) × ℝ) :
    omegaHZ.IsPriced c ↔ c = (col 0, 1) ∨ c = (col 1, 1) := by
  constructor
  · rintro ⟨hc, hne, hind⟩
    rw [zeroIneq_omegaHZ] at hne
    simp only [omegaHZ, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd ((isIndividual_iff 0 _).2 rfl) (hind 0)
    · exact absurd ((isIndividual_iff 1 _).2 rfl) (hind 1)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    all_goals refine ⟨by simp [omegaHZ], by rw [zeroIneq_omegaHZ]; simp, fun i h => ?_⟩
    all_goals
      rw [isIndividual_iff] at h
      have := congrArg (fun c => c.1 (1 - i) 0 + c.1 (1 - i) 1) h
      fin_cases i <;> simp [row, col] at this

private theorem mem_consumptionSpace (i : Fin 2) (y : Fin 2 → ℝ) :
    y ∈ omegaHZ.consumptionSpace i ↔ (∀ l, 0 ≤ y l) ∧ y 0 + y 1 ≤ 1 := by
  simp only [ConstraintSystem.consumptionSpace, Set.mem_ofPred_eq, zeroIneq_omegaHZ,
    isIndividual_iff, forall_eq, Pi.zero_apply, zero_mul, sum_const_zero,
    le_refl, true_and]
  fin_cases i <;> simp [row, Fin.sum_univ_two]

private theorem isEqualType_zero_one : omegaHZ.IsEqualType 0 1 := by
  refine ⟨Set.ext fun y => by rw [mem_consumptionSpace, mem_consumptionSpace], fun c hc => ?_⟩
  rcases (isPriced_iff c).1 hc with rfl | rfl <;> rfl

-- Each agent gets the object it values most.
private def xstar : Fin 2 → Fin 2 → ℝ := fun i l => if i = l then 1 else 0

private theorem isPseudoMarketEquilibrium_xstar :
    omegaHZ.IsPseudoMarketEquilibrium xstar 0 := by
  have hprice : ∀ i l, omegaHZ.personalizedPrice 0 i l = 0 := fun i l => by
    simp [ConstraintSystem.personalizedPrice]
  refine ⟨fun i => ⟨?_, by simp [hprice], fun y hy _ => ?_⟩, ?_, fun c _ _ => rfl⟩
  · rw [mem_consumptionSpace]
    fin_cases i <;> simp [xstar]
  · rw [mem_consumptionSpace] at hy
    have h0 := hy.1 0
    have h1 := hy.1 1
    fin_cases i <;> simp [hz, xstar] <;> linarith [hy.2]
  · refine ⟨fun i l => ?_, fun i => ?_, fun l => ?_⟩
    · fin_cases i <;> fin_cases l <;> simp [xstar]
    · fin_cases i <;> simp [xstar]
    · fin_cases l <;> simp [xstar]

-- The theorem applies: no agent envies the other, of equal type.
example : omegaHZ.IsEqualTypeEnvyFree xstar :=
  omegaHZ.isEqualTypeEnvyFree_of_isPseudoMarketEquilibrium isPseudoMarketEquilibrium_xstar

example : ¬ hz.Envies xstar 0 1 :=
  (omegaHZ.isEqualTypeEnvyFree_of_isPseudoMarketEquilibrium
    isPseudoMarketEquilibrium_xstar).2 0 1 isEqualType_zero_one

-- No object is forbidden, and the supply inequalities are priced.
example (i l : Fin 2) : ¬ omegaHZ.IsForbidden i l := by
  simp [ConstraintSystem.IsForbidden, zeroIneq_omegaHZ]

example : omegaHZ.IsPriced (col 0, 1) := (isPriced_iff _).2 (Or.inl rfl)

end MathlibExt.GameTheory.Matching.ConstrainedPseudoMarket.Tests
