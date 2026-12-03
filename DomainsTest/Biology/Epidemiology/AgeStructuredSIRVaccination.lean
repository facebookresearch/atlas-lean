/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AgeStructuredSIRVaccination

/-!
# Tests for the nonlocal age-structured SIR model with vaccination campaigns

Non-vacuity witnesses for the hypotheses and the two solution notions, the cancellation of the
infection terms in the total balance, the layout of strips and slabs, and the jump condition at a
vaccination age read off an age-targeted solution.
-/

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRVaccination

open MeasureTheory Set Filter Topology
open Domains.Biology.Epidemiology.McKendrickVonFoerster (IsSolution charIntegral)
open Domains.Biology.Epidemiology.AgeStructuredSIRVaccination

/-! ### Hypotheses -/

-- Constant functions have bounded variation.
theorem boundedVariationOn_const (c : ℝ) (s : Set ℝ) : BoundedVariationOn (fun _ : ℝ => c) s := by
  have h : ((fun _ : ℝ => c) '' s).Subsingleton := fun x hx y hy => by
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; rfl
  simp [BoundedVariationOn, eVariationOn.constant_on h]

-- Constant functions have total variation `0`.
theorem eVariationOn_const (c : ℝ) (s : Set ℝ) : eVariationOn (fun _ : ℝ => c) s = 0 :=
  eVariationOn.constant_on fun x hx y hy => by
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; rfl

/-- A constant kernel `λ = 1` satisfies (λ) with `Λinf = 2` and `ΛL = 1`. -/
example : TransmissionBounds 2 1 (fun _ _ => 1) := by
  refine ⟨by norm_num, by norm_num, continuousOn_const, ⟨1, fun _ _ _ _ => by norm_num, ?_⟩,
    fun _ _ _ _ _ _ => by simp⟩
  intro a' _
  rw [eVariationOn_const, add_zero]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The zero rate satisfies (dr) with all constants `1`. -/
example (T : ℝ) : RateBounds T 1 1 1 (fun _ _ => 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨fun _ _ => aestronglyMeasurable_const,
    Eventually.of_forall fun _ => continuousOn_const⟩, ⟨0, by simp, ?_⟩, by simp,
    fun _ _ => ⟨MemLp.zero, by simp⟩, fun _ _ => by simpa using tendsto_const_nhds⟩
  intro t _
  rw [eVariationOn_const]
  simp

/-- The zero profile is an initial profile bounded by every `K`. -/
example (K : ℝ) : IsInitialProfileBoundedBy K (fun _ => 0) := by
  refine ⟨⟨fun _ _ => le_rfl, integrableOn_zero, boundedVariationOn_const _ _⟩, ?_, ?_⟩
  · simp
  · rw [eVariationOn_const]; exact bot_le

/-- The zero profile is an initial profile, and the zero inflow an inflow. -/
example (T : ℝ) : IsInitialProfile (fun _ => 0) ∧ IsInflow T (fun _ => 0) := by
  refine ⟨⟨fun _ _ => le_rfl, integrableOn_zero, ?_⟩, ⟨fun _ _ => le_rfl, integrableOn_zero, ?_⟩⟩
  · exact boundedVariationOn_const _ _
  · exact boundedVariationOn_const _ _

/-- Two vaccination ages `1 < 2`, a constant age-targeted control `1/2`, one campaign at time
`1` before the horizon `2`, and a constant time-targeted control `1/2`. -/
example (T : ℝ) : IsVaccinationAges ![(1 : ℝ), 2] ∧
    IsAgeControl T (fun (_ : Fin 2) (_ : ℝ) => (1 / 2 : ℝ)) ∧
    IsCampaignTimes 2 ![(1 : ℝ)] ∧ IsTimeControl (fun (_ : Fin 1) (_ : ℝ) => (1 / 2 : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, fun _ => ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩, ⟨?_, ?_⟩,
    fun _ => ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro j; fin_cases j <;> norm_num
  · exact boundedVariationOn_const _ _
  · exact Subsingleton.strictMono _
  · intro k; fin_cases k; norm_num
  · exact boundedVariationOn_const _ _

/-! ### Balance terms -/

/-- The infection terms cancel in the total balance: the balance terms add up to
`-d_S S - d_I I - d_R R`, the computation behind the source's (NEG). -/
example (m : Rates) (Φ S I R : ℝ → ℝ → ℝ) (t a : ℝ) :
    sourceS m Φ S t a + sourceI m Φ S I t a + sourceR m I R t a =
      -(m.deathS t a * S t a) - m.deathI t a * I t a - m.deathR t a * R t a := by
  simp only [sourceS, sourceI, sourceR]
  ring

/-- No infected individuals, no force of infection. -/
example (κ : ℝ → ℝ → ℝ) (t a : ℝ) : forceOfInfection κ (fun _ _ => 0) t a = 0 := by
  simp [forceOfInfection]

/-- With the constant kernel `λ = 2`, the force of infection is twice the number of infected
individuals: here `2 · 3 = 6` for `3` infected individuals spread uniformly over ages `[0, 1]`. -/
example (t a : ℝ) :
    forceOfInfection (fun _ _ => 2) (fun _ a' => (Icc (0 : ℝ) 1).indicator (fun _ => 3) a') t a =
      6 := by
  simp only [forceOfInfection]
  rw [integral_const_mul, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.2 Icc_subset_Ici_self, setIntegral_const]
  simp
  norm_num

/-- Shifting the rates in age and in time. -/
example (m : Rates) (c d t x : ℝ) :
    (m.shiftAge c).deathS t x = m.deathS t (c + x) ∧
      (m.shiftTime d).recovery t x = m.recovery (d + t) x ∧
      (m.shiftAge c).transmission = m.transmission := ⟨rfl, rfl, rfl⟩

/-! ### Strips and slabs -/

/-- Strip `0` starts at age `0`, strip `j + 1` at the vaccination age `ages j`; slab `j + 1`
starts at the campaign time `times j`, slab `j` ends there, and the last slab ends at `T`. -/
example {N : ℕ} (ages times : Fin N → ℝ) (T : ℝ) (j : Fin N) :
    stripStart ages 0 = 0 ∧ stripStart ages j.succ = ages j ∧ slabStart times j.succ = times j ∧
      slabEnd T times j.castSucc = times j ∧ slabEnd T times (Fin.last N) = T := by
  simp [stripStart, slabStart, slabEnd]

/-- With one campaign at time `1` and the horizon `2`, slab `0` is `[0, 1)` and slab `1` is
`[1, 2]`. -/
example : (1 / 2 : ℝ) ∈ slab 2 ![(1 : ℝ)] 0 ∧ (1 : ℝ) ∉ slab 2 ![(1 : ℝ)] 0 ∧
    (1 : ℝ) ∈ slab 2 ![(1 : ℝ)] 1 ∧ (2 : ℝ) ∈ slab 2 ![(1 : ℝ)] 1 ∧
    (3 : ℝ) ∉ slab 2 ![(1 : ℝ)] 1 := by
  refine ⟨⟨by simp [slabStart], by norm_num, fun j _ => ?_⟩, fun h => ?_,
    ⟨by simp [slabStart], by norm_num, fun j hj => ?_⟩,
    ⟨by norm_num [slabStart], le_rfl, fun j hj => ?_⟩, fun h => ?_⟩
  · fin_cases j; norm_num
  · exact (lt_irrefl _ (h.2.2 0 le_rfl)).elim
  · fin_cases j; simp at hj
  · fin_cases j; simp at hj
  · exact absurd h.2.1 (by norm_num)

/-! ### Solutions -/

-- The zero density is in `L¹` at every time, and its `L¹` distances vanish.
theorem memLp_zero_section (t : ℝ) :
    MemLp ((fun _ _ => (0 : ℝ)) t) 1 (volume.restrict (Ici (0 : ℝ))) :=
  MemLp.zero

theorem tendsto_eLpNorm_zero (s : Set ℝ) (t : ℝ) :
    Tendsto (fun t' => eLpNorm ((fun _ _ => (0 : ℝ)) t' - (fun _ _ => (0 : ℝ)) t) 1
        (volume.restrict (Ici (0 : ℝ))) +
      eLpNorm ((fun _ _ => (0 : ℝ)) t' - (fun _ _ => (0 : ℝ)) t) 1
        (volume.restrict (Ici (0 : ℝ))) +
      eLpNorm ((fun _ _ => (0 : ℝ)) t' - (fun _ _ => (0 : ℝ)) t) 1
        (volume.restrict (Ici (0 : ℝ)))) (𝓝[s] t) (𝓝 0) := by
  simpa using tendsto_const_nhds

/-- With zero balance terms, zero data are solved by the zero density. -/
theorem isSolution_zero (T : ℝ) (f : ℝ → ℝ → ℝ) (hf : ∀ t a, f t a = 0) (u₀ b : ℝ → ℝ)
    (hu₀ : ∀ a, u₀ a = 0) (hb : ∀ t, b t = 0) : IsSolution T f u₀ b (fun _ _ => 0) where
  initial a _ := (hu₀ a).symm
  boundary t _ _ := (hb t).symm
  integrable _ _ _ _ _ := by simp only [hf]; exact intervalIntegrable_const
  characteristic _ _ _ _ _ _ _ _ := by simp [charIntegral, hf]

/-- Non-vacuity of `IsAgeTargetedSolution`: with zero initial profiles and zero inflows, the zero
density solves the age-targeted problem, for every choice of rates, vaccination ages and control.
-/
example (T : ℝ) (m : Rates) {N : ℕ} (ages : Fin N → ℝ) (η : Fin N → ℝ → ℝ) :
    IsAgeTargetedSolution T m (fun _ => 0) (fun _ => 0) (fun _ => 0) ages η (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun t _ => ⟨memLp_zero_section t, memLp_zero_section t, memLp_zero_section t⟩,
    fun t _ => tendsto_eLpNorm_zero _ t,
    fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun k => ⟨?_, ?_, ?_⟩,
    fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩ <;>
  refine isSolution_zero _ _ (fun t a => by simp [sourceS, sourceI, sourceR]) _ _
    (fun _ => rfl) fun t => ?_ <;>
  induction k using Fin.cases <;> simp

/-- Non-vacuity of `IsTimeTargetedSolution`: with zero initial profiles and zero inflows, the zero
density solves the time-targeted problem, for every choice of rates, campaign times and control.
-/
example (T : ℝ) (m : Rates) {N : ℕ} (times : Fin N → ℝ) (ν : Fin N → ℝ → ℝ) :
    IsTimeTargetedSolution T m (fun _ => 0) (fun _ => 0) (fun _ => 0) times ν (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
    fun _ t _ => ⟨memLp_zero_section t, memLp_zero_section t, memLp_zero_section t⟩,
    fun _ t _ => tendsto_eLpNorm_zero _ t,
    fun k => ⟨?_, ?_, ?_⟩, fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩ <;>
  refine isSolution_zero _ _ (fun t a => by simp [sourceS, sourceI, sourceR]) _ _
    (fun a => ?_) fun _ => rfl <;>
  induction k using Fin.cases <;> simp

/-- The jump condition at a vaccination age, read off an age-targeted solution: for `0 < t ≤ T`,
the value of `S` at the vaccination age `ages j` (the value just after vaccination, on strip
`j + 1`) is `1 - η_j(t)` times the value of the strip function of strip `j` there, which is the
limit of `S` along the characteristic that reaches age `ages j` from below. -/
example (T : ℝ) (m : Rates) (Sb Ib Rb : ℝ → ℝ) {N : ℕ} (ages : Fin N → ℝ)
    (hages : IsVaccinationAges ages) (η : Fin N → ℝ → ℝ) (S₀ I₀ R₀ : ℝ → ℝ)
    (S I R : ℝ → ℝ → ℝ) (h : IsAgeTargetedSolution T m Sb Ib Rb ages η S₀ I₀ R₀ S I R)
    (j : Fin N) (t : ℝ) (ht : 0 < t) (hT : t ≤ T) :
    ∃ Sj Ij Rj : ℝ, S t (ages j) = (1 - η j t) * Sj ∧ I t (ages j) = Ij ∧
      R t (ages j) = Rj + η j t * Sj := by
  obtain ⟨-, -, Ss, Is, Rs, hsol, hasm⟩ := h
  have hstart : stripStart ages j.succ = ages j := by simp [stripStart]
  obtain ⟨hS, hI, hR⟩ := hasm j.succ t (ages j) ht.le hT hstart.le fun j' hj' =>
    hages.1 (Fin.lt_def.2 (by simp only [Fin.val_succ] at hj'; omega))
  obtain ⟨hsS, hsI, hsR⟩ := hsol j.succ
  refine ⟨Ss j.castSucc t (ages j - stripStart ages j.castSucc),
    Is j.castSucc t (ages j - stripStart ages j.castSucc),
    Rs j.castSucc t (ages j - stripStart ages j.castSucc), ?_, ?_, ?_⟩
  · rw [hS, hstart, sub_self, hsS.boundary t ht hT, Fin.cases_succ]
  · rw [hI, hstart, sub_self, hsI.boundary t ht hT, Fin.cases_succ]
  · rw [hR, hstart, sub_self, hsR.boundary t ht hT, Fin.cases_succ]

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRVaccination
