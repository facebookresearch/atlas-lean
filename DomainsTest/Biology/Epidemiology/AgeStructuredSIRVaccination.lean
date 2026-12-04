/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AgeStructuredSIRVaccination
import Mathlib.MeasureTheory.Integral.ExpDecay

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
`j + 1`) is `1 - η_j(t)` times the value of the strip function of strip `j` there. For increasing
positive vaccination ages, `IsAgeTargetedSolution.jump_at_age` shows that this value is the limit
of `S` along the characteristic that reaches age `ages j` from below. -/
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

/-! ### A campaign with a real jump -/

/-- The densities `(t, a) ↦ c e^{d + t - a}`, constant along characteristics. -/
noncomputable def expProfile (c d : ℝ) (t a : ℝ) : ℝ := c * Real.exp (d + t - a)

-- With a zero balance term, `expProfile c d` solves the McKendrick–von Foerster equation with its
-- own initial profile and inflow.
theorem isSolution_expProfile (T c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : ∀ t a, f t a = 0)
    (u₀ b : ℝ → ℝ) (hu₀ : ∀ a, 0 ≤ a → u₀ a = expProfile c d 0 a)
    (hb : ∀ t, 0 < t → t ≤ T → b t = expProfile c d t 0) :
    IsSolution T f u₀ b (expProfile c d) where
  initial a ha := (hu₀ a ha).symm
  boundary t ht hT := (hb t ht hT).symm
  integrable _ _ _ _ _ := by simp only [hf]; exact intervalIntegrable_const
  characteristic t a h _ _ _ _ _ := by
    simp only [charIntegral, hf, intervalIntegral.integral_zero, add_zero, expProfile]
    congr 2
    ring

-- Each section of `expProfile c d` is in `L¹([0, ∞))`.
theorem memLp_expProfile (c d t : ℝ) :
    MemLp (expProfile c d t) 1 (volume.restrict (Ici (0 : ℝ))) := by
  have hexp : IntegrableOn (fun a : ℝ => Real.exp (-1 * a)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (exp_neg_integrableOn_Ioi 0 one_pos)
  have h : expProfile c d t = fun a => (c * Real.exp (d + t)) * Real.exp (-1 * a) := by
    funext a
    simp only [expProfile, neg_one_mul, ← Real.exp_add, sub_eq_add_neg, mul_assoc]
  rw [h, memLp_one_iff_integrable]
  exact hexp.const_mul _

-- The sections of `expProfile c d` depend continuously on time in `L¹([0, ∞))`.
theorem tendsto_eLpNorm_expProfile (c d : ℝ) (s : Set ℝ) (t : ℝ) :
    Tendsto (fun t' => eLpNorm (expProfile c d t' - expProfile c d t) 1
      (volume.restrict (Ici (0 : ℝ)))) (𝓝[s] t) (𝓝 0) := by
  have h : ∀ t', expProfile c d t' - expProfile c d t =
      (c * (Real.exp (d + t') - Real.exp (d + t))) • fun a : ℝ => Real.exp (-a) := by
    intro t'
    funext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, expProfile, sub_eq_add_neg,
      Real.exp_add]
    ring
  simp_rw [h, eLpNorm_const_smul]
  have hfin : eLpNorm (fun a : ℝ => Real.exp (-a)) 1 (volume.restrict (Ici (0 : ℝ))) ≠ ⊤ := by
    have := memLp_expProfile 1 0 0
    have he : expProfile 1 0 0 = fun a : ℝ => Real.exp (-a) := by
      funext a; simp [expProfile, sub_eq_add_neg]
    rw [he] at this
    exact this.eLpNorm_ne_top
  have hk : Tendsto (fun t' => ‖c * (Real.exp (d + t') - Real.exp (d + t))‖ₑ) (𝓝[s] t) (𝓝 0) := by
    have hc : Continuous fun t' => c * (Real.exp (d + t') - Real.exp (d + t)) := by fun_prop
    have := (hc.tendsto t).eNorm
    simp only [sub_self, mul_zero, eNorm_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  simpa using ENNReal.Tendsto.mul_const hk (Or.inr hfin)

/-- All rates and the kernel zero. -/
def zeroRates : Rates := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

-- At time `1`, `S` jumps by half of its profile in `L¹`, and `S + R = e^{t - a}` throughout.
/-- A time-targeted solution with a real jump: no transmission and no deaths, susceptibles
`S(t, a) = e^{t - a}` (inflow `e^t`), and one campaign at time `1` that vaccinates half of them,
on `[0, 2]`. After the campaign `S = e^{t - a} / 2` and `R = e^{t - a} / 2`, newborns included
(inflows `e^t / 2` each). -/
example : IsTimeTargetedSolution 2 zeroRates
    (fun t => if t ≤ 1 then Real.exp t else Real.exp t / 2) (fun _ => 0)
    (fun t => if t ≤ 1 then 0 else Real.exp t / 2) ![(1 : ℝ)] (fun _ _ => 1 / 2)
    (fun a => Real.exp (-a)) (fun _ => 0) (fun _ => 0)
    (fun t a => if t < 1 then Real.exp (t - a) else Real.exp (t - a) / 2) (fun _ _ => 0)
    (fun t a => if t < 1 then 0 else Real.exp (t - a) / 2) := by
  refine ⟨![expProfile 1 0, expProfile (1 / 2) 1], fun _ => expProfile 0 0,
    ![expProfile 0 0, expProfile (1 / 2) 1], ?_, ?_, ?_, ?_⟩
  · intro k t _
    fin_cases k <;> exact ⟨memLp_expProfile _ _ _, memLp_expProfile _ _ _, memLp_expProfile _ _ _⟩
  · intro k t _
    fin_cases k <;>
    simpa using ((tendsto_eLpNorm_expProfile _ _ _ t).add
      (tendsto_eLpNorm_expProfile _ _ _ t)).add (tendsto_eLpNorm_expProfile _ _ _ t)
  · intro k
    induction k using Fin.cases with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;>
      refine isSolution_expProfile _ _ _ _ (fun t a => by
        simp [sourceS, sourceI, sourceR, zeroRates, Rates.shiftTime, forceOfInfection]) _ _
        (fun a _ => ?_) (fun t ht hT => ?_) <;>
      simp_all [expProfile, slabStart, slabEnd, sub_eq_add_neg]
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      refine ⟨?_, ?_, ?_⟩ <;>
      refine isSolution_expProfile _ _ _ _ (fun t a => by
        simp [sourceS, sourceI, sourceR, zeroRates, Rates.shiftTime, forceOfInfection]) _ _
        (fun a _ => ?_) (fun t ht hT => ?_) <;>
      simp only [Fin.cases_succ] <;>
      first
      | simp_all [expProfile, slabStart, sub_eq_add_neg, not_le.2 ht, div_eq_inv_mul]
      | (simp_all [expProfile, slabStart, sub_eq_add_neg, div_eq_inv_mul]; norm_num)
      | simp_all [expProfile, slabStart, sub_eq_add_neg, div_eq_inv_mul]
  · intro k t a hk hT _ hj
    induction k using Fin.cases with
    | zero =>
      have ht1 : t < 1 := by simpa using hj 0 le_rfl
      simp [ht1, expProfile, slabStart]
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have ht1 : ¬ t < 1 := by simp [slabStart] at hk; linarith
      simp only [ht1, ↓reduceIte, expProfile, slabStart, Fin.cons_succ]
      refine ⟨?_, by simp, ?_⟩ <;>
      · simp only [Matrix.cons_val_zero]
        rw [div_eq_inv_mul, one_div]
        congr 2
        ring

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRVaccination
