/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ProjectedElementaryModes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Checks for projected cone elementary modes

The network has two kept reactions, a discarded reaction balancing their total flux, and a
second discarded reaction with zero stoichiometric column. Its projection is the nonnegative
quadrant, with two distinct extreme rays. Tests apply the theorem to positive generators of
both rays, check nonzero balancing flux, and exhibit a discarded-only feasible direction that
makes an arbitrary lift fail elementary-mode support minimality.

Source: S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone
projection", Algorithms for Molecular Biology 7 (2012) 17, Section "Flux cone projection"
(Eqs. (1)–(9)) and Theorem 1, https://doi.org/10.1186/1748-7188-7-17, PMCID PMC3408373.
-/

namespace DomainsTest.Biology.Dynamics.ProjectedElementaryModes

open Matrix Domains.Biology.Dynamics.ProjectedElementaryModes

private def network : Matrix (Fin 1) (Fin 2 ⊕ Fin 2) ℝ :=
  fun _ => Sum.elim (fun _ => 1) (fun j => if j = 0 then -1 else 0)

private theorem feasible_iff (v : (Fin 2 ⊕ Fin 2) → ℝ) :
    v ∈ fluxCone network ↔
      v (Sum.inr 0) = v (Sum.inl 0) + v (Sum.inl 1) ∧ ∀ i, 0 ≤ v i := by
  change (network *ᵥ v = 0 ∧ ∀ i, 0 ≤ v i) ↔ _
  have h : network *ᵥ v = 0 ↔
      v (Sum.inr 0) = v (Sum.inl 0) + v (Sum.inl 1) := by
    simp only [funext_iff, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      network, Sum.elim_inl, Sum.elim_inr]
    norm_num
    constructor <;> intro h <;> linarith
  rw [h]

private theorem projected_iff (x : Fin 2 → ℝ) :
    x ∈ projectedFluxCone network ↔ ∀ i, 0 ≤ x i := by
  constructor
  · rintro ⟨y, hy⟩ i
    exact (feasible_iff _).mp hy |>.2 (Sum.inl i)
  · intro hx
    refine ⟨fun j => if j = 0 then x 0 + x 1 else 0, (feasible_iff _).mpr ⟨?_, ?_⟩⟩
    · simp
    · intro i
      cases i with
      | inl i => exact hx i
      | inr j => fin_cases j <;> simp [add_nonneg (hx 0) (hx 1)]

private def generator (k : Fin 2) (r : ℝ) : Fin 2 → ℝ :=
  fun i => if i = k then r else 0

private theorem generator_ne_zero (k : Fin 2) (r : ℝ) (hr : 0 < r) :
    generator k r ≠ 0 := by
  intro h
  have := congrFun h k
  simp [generator] at this
  linarith

private theorem generator_extreme (k : Fin 2) (r : ℝ) (hr : 0 < r) :
    IsExtreme ℝ (projectedFluxCone network)
      ((fun a : ℝ => a • generator k r) '' Set.Ici 0) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    apply (projected_iff _).mpr
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, generator]
    split_ifs
    · exact mul_nonneg ha hr.le
    · simp
  · intro u hu v hv z hz hseg
    obtain ⟨a, ha, haz⟩ := hz
    obtain ⟨s, t, hs, ht, _, hst⟩ := hseg
    have hu' := (projected_iff u).mp hu
    have hv' := (projected_iff v).mp hv
    have hzero (i : Fin 2) (hi : i ≠ k) : u i = 0 := by
      have hzi : z i = 0 := by
        rw [← haz]
        simp [generator, hi]
      have hi' := congrFun hst i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzi] at hi'
      have hsu := mul_nonneg hs.le (hu' i)
      have htv := mul_nonneg ht.le (hv' i)
      have hmul : s * u i = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hs.ne'
    refine ⟨u k / r, div_nonneg (hu' k) hr.le, ?_⟩
    funext i
    by_cases hi : i = k
    · subst i
      simp [generator, ne_of_gt hr]
    · simp [generator, hi, hzero i hi]

example : ∃ (e : (Fin 2 ⊕ Fin 2) → ℝ) (a : ℝ),
    IsElementaryMode network e ∧ 0 < a ∧
      generator 0 1 = a • (fun i => e (Sum.inl i)) :=
  exists_elementaryMode_of_projected_extremeRay network (generator 0 1)
    (generator_ne_zero 0 1 (by norm_num)) (generator_extreme 0 1 (by norm_num))

example : ∃ (e : (Fin 2 ⊕ Fin 2) → ℝ) (a : ℝ),
    IsElementaryMode network e ∧ 0 < a ∧
      generator 1 3 = a • (fun i => e (Sum.inl i)) :=
  exists_elementaryMode_of_projected_extremeRay network (generator 1 3)
    (generator_ne_zero 1 3 (by norm_num)) (generator_extreme 1 3 (by norm_num))

example (k : Fin 2) (r : ℝ) (hr : 0 < r) :
    ∃ (e : (Fin 2 ⊕ Fin 2) → ℝ) (a : ℝ),
      IsElementaryMode network e ∧ 0 < a ∧
        generator k r = a • (fun i => e (Sum.inl i)) ∧ 0 < e (Sum.inr 0) := by
  obtain ⟨e, a, hem, ha, heq⟩ := exists_elementaryMode_of_projected_extremeRay
    network (generator k r) (generator_ne_zero k r hr) (generator_extreme k r hr)
  refine ⟨e, a, hem, ha, heq, ?_⟩
  have hbalance := (feasible_iff e).mp hem.1
  have hek : 0 < e (Sum.inl k) := by
    have h := congrFun heq k
    simp [generator] at h
    nlinarith
  have h0 := hbalance.2 (Sum.inl 0)
  have h1 := hbalance.2 (Sum.inl 1)
  have hsum : 0 < e (Sum.inl 0) + e (Sum.inl 1) := by
    fin_cases k
    · exact add_pos_of_pos_of_nonneg hek h1
    · exact add_pos_of_nonneg_of_pos h0 hek
  linarith [hbalance.1]

private def discardedDirection : (Fin 2 ⊕ Fin 2) → ℝ :=
  Sum.elim (fun _ => 0) (fun j => if j = 1 then 1 else 0)

private def redundantLift : (Fin 2 ⊕ Fin 2) → ℝ :=
  Sum.elim (generator 0 1) (fun _ => 1)

example : discardedDirection ∈ fluxCone network ∧ discardedDirection ≠ 0 ∧
    (fun i => discardedDirection (Sum.inl i)) = 0 := by
  refine ⟨(feasible_iff _).mpr ⟨?_, ?_⟩, ?_, rfl⟩
  · norm_num [discardedDirection]
  · intro i
    cases i with
    | inl i => norm_num [discardedDirection]
    | inr j => fin_cases j <;> norm_num [discardedDirection]
  · intro h
    have := congrFun h (Sum.inr 1)
    norm_num [discardedDirection] at this

example : redundantLift ∈ fluxCone network ∧
    (fun i => redundantLift (Sum.inl i)) = generator 0 1 ∧
      ¬ IsElementaryMode network redundantLift := by
  refine ⟨(feasible_iff _).mpr ⟨?_, ?_⟩, rfl, ?_⟩
  · norm_num [redundantLift, generator]
  · intro i
    cases i with
    | inl i => fin_cases i <;> norm_num [redundantLift, generator]
    | inr j => norm_num [redundantLift]
  · intro hem
    apply hem.2.2 discardedDirection
    · apply (feasible_iff _).mpr
      constructor
      · norm_num [discardedDirection]
      · intro i
        cases i with
        | inl i => norm_num [discardedDirection]
        | inr j => fin_cases j <;> norm_num [discardedDirection]
    · intro h
      have := congrFun h (Sum.inr 1)
      norm_num [discardedDirection] at this
    · apply Set.ssubset_iff_subset_ne.mpr
      constructor
      · intro i hi
        cases i with
        | inl i => simp [discardedDirection, Function.mem_support] at hi
        | inr j => simp [redundantLift, Function.mem_support]
      · intro h
        have hi : Sum.inl (0 : Fin 2) ∈ Function.support redundantLift := by
          norm_num [redundantLift, generator, Function.mem_support]
        have : Sum.inl (0 : Fin 2) ∈ Function.support discardedDirection := h.symm ▸ hi
        simp [discardedDirection, Function.mem_support] at this

end DomainsTest.Biology.Dynamics.ProjectedElementaryModes
