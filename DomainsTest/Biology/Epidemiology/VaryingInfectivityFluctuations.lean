/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VaryingInfectivityFluctuations

/-!
# Tests for the fluctuations of epidemics with varying infectivity and waning immunity

Witnesses for the definitions of `Domains.Biology.Epidemiology.VaryingInfectivityFluctuations`
and for the satisfiability of the assumptions on the profiles. The profiles are the deterministic
pair (one mark) `λ(t) = (1 - t)₊` and `γ(t) = min((t - 1)₊, 1)`: the infectivity is positive on
`[0, 1)` and the susceptibility on `(1, ∞)`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DomainsTest.Biology.Epidemiology.VaryingInfectivityFluctuations

open Domains.Biology.Epidemiology.VaryingInfectivityFluctuations

/-- The infectivity `(1 - t)₊`. -/
def lam1 : Unit → ℝ → ℝ := fun _ t => max (1 - t) 0

/-- The susceptibility `min((t - 1)₊, 1)`. -/
def gam1 : Unit → ℝ → ℝ := fun _ t => min (max (t - 1) 0) 1

/-- The infectious period of the profile is `1`. -/
example : duration lam1 () = 1 := by
  unfold duration
  refine le_antisymm (iSup₂_le fun t ht => ?_) ?_
  · have : t < 1 := by
      by_contra h
      have := ht.2
      simp [lam1] at this
      linarith [not_lt.mp h]
    simpa using this.le
  · refine le_of_forall_lt fun c hc => ?_
    have hcr : c.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hc.ne_top ENNReal.one_ne_top).2 hc
      simpa using this
    set t : ℝ := (c.toReal + 1) / 2 with ht
    have ht0 : 0 < t := by have := ENNReal.toReal_nonneg (a := c); rw [ht]; linarith
    have ht1 : t < 1 := by rw [ht]; linarith
    have hl : 0 < lam1 () t := by simp [lam1]; exact ht1
    refine lt_iSup_iff.2 ⟨t, lt_iSup_iff.2 ⟨⟨ht0, hl⟩, ?_⟩⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt hc.ne_top).2 (by rw [ht]; linarith)

/-- A function that is not càdlàg is sent to the zero path; a continuous one to itself. -/
example (T : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (t : Icc (0 : ℝ) T) : toSkorokhod T f t = f t := by
  have h : IsCadlag fun t : Icc (0 : ℝ) T => f t := (hf.comp continuous_subtype_val).isCadlag
  simp [toSkorokhod, h, MathlibExt.Probability.Martingale.SkorokhodSpace.mk]

/-- The rescaled difference. -/
example : fluctuation 4 5 3 = 4 := by
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [fluctuation, this]
  norm_num

/-- A function that is `1`-Lipschitz has increments bounded as in the moment assumptions, with
`φ = id`, exponent `2` for the increments and `4` for the products. -/
theorem moment_of_lipschitz (f : ℝ → ℝ) (hf : ∀ s t, |f t - f s| ≤ |t - s|) {s u t : ℝ}
    (hsu : s < u) (hut : u < t) :
    (f t - f s) ^ 2 ≤ (t - s) ^ 2 ∧ (f t - f u) ^ 2 * (f u - f s) ^ 2 ≤ (t - s) ^ 4 := by
  have h1 : (f t - f s) ^ 2 ≤ (t - s) ^ 2 := by
    refine sq_le_sq'  ?_ ?_ <;>
    · have := hf s t
      have h2 := abs_le.1 this
      rw [abs_of_pos (by linarith : 0 < t - s)] at h2
      linarith [h2.1, h2.2]
  refine ⟨h1, ?_⟩
  have h2 : (f t - f u) ^ 2 ≤ (t - u) ^ 2 := by
    have h := abs_le.1 (hf u t)
    rw [abs_of_pos (by linarith : 0 < t - u)] at h
    exact sq_le_sq' (by linarith [h.1]) (by linarith [h.2])
  have h3 : (f u - f s) ^ 2 ≤ (u - s) ^ 2 := by
    have h := abs_le.1 (hf s u)
    rw [abs_of_pos (by linarith : 0 < u - s)] at h
    exact sq_le_sq' (by linarith [h.1]) (by linarith [h.2])
  calc (f t - f u) ^ 2 * (f u - f s) ^ 2 ≤ (t - u) ^ 2 * (u - s) ^ 2 :=
        mul_le_mul h2 h3 (sq_nonneg _) (sq_nonneg _)
    _ ≤ (t - s) ^ 2 * (t - s) ^ 2 := by
        refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) (sq_nonneg _)
    _ = (t - s) ^ 4 := by ring

theorem lam1_lipschitz (s t : ℝ) : |lam1 () t - lam1 () s| ≤ |t - s| := by
  calc |max (1 - t) 0 - max (1 - s) 0| ≤ |(1 - t) - (1 - s)| := abs_max_sub_max_le_abs _ _ _
    _ = |t - s| := by rw [show (1 - t) - (1 - s) = -(t - s) by ring, abs_neg]

theorem gam1_lipschitz (s t : ℝ) : |gam1 () t - gam1 () s| ≤ |t - s| := by
  have h := abs_min_sub_min_le_max (max (t - 1) 0) 1 (max (s - 1) 0) 1
  have h2 : |max (t - 1) 0 - max (s - 1) 0| ≤ |t - s| := by
    calc |max (t - 1) 0 - max (s - 1) 0| ≤ |(t - 1) - (s - 1)| := abs_max_sub_max_le_abs _ _ _
      _ = |t - s| := by ring_nf
  simpa [gam1, max_le_iff, h2] using h.trans (by simpa using h2)

theorem rpow_two' (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem rpow_four' (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The assumptions on the profiles are satisfiable: the deterministic profile `(lam1, gam1)`
(one mark) satisfies them, with one piece, `α = ρ = 1`, `φ = ψ = id`, `α₁ = α₂ = 2` and
`β₁ = β₂ = 4`. -/
example : FluctuationAssumptions (Measure.dirac ()) lam1 gam1 := by
  have hlam : Continuous (lam1 ()) := by unfold lam1; fun_prop
  have hgam : Continuous (gam1 ()) := by unfold gam1; fun_prop
  refine ⟨⟨1, one_pos, fun _ j => if j = 0 then 0 else ⊤, fun _ j => if j = 0 then 0 else ⊤,
    fun _ _ => lam1 (), fun _ _ => gam1 (), 1, 1, by norm_num, by norm_num,
    fun _ => measurable_const, fun _ => measurable_const, ?_, ?_⟩, ?_, ?_⟩
  · refine ae_of_all _ fun e => ?_
    refine ⟨by simp, by simp, by simp, by simp, fun j hj => ?_, fun j => ⟨hlam, hgam⟩, ?_, ?_⟩
    · have : j = 0 := by omega
      subst this
      simp
    · intro t ht
      simp [lam1, ENNReal.ofReal_lt_top]
    · intro t ht
      simp [gam1, ENNReal.ofReal_lt_top]
  · intro T hT
    refine ⟨1, 1, ae_of_all _ fun e j hj s hs t ht => ⟨?_, ?_⟩, ?_⟩
    · simpa [Real.rpow_one] using lam1_lipschitz s t
    · simpa [Real.rpow_one] using gam1_lipschitz s t
    · intro j hj
      simp at hj
  · refine ⟨id, id, 2, 4, by norm_num, by norm_num, monotone_id, continuous_id, monotone_id,
      continuous_id, fun s u t hs hsu hut => ?_⟩
    obtain ⟨h1, h2⟩ := moment_of_lipschitz (lam1 ()) lam1_lipschitz hsu hut
    simp only [integral_dirac, id, rpow_two', rpow_four']
    exact ⟨h1, h2⟩
  · refine ⟨id, id, 2, 4, by norm_num, by norm_num, monotone_id, continuous_id, monotone_id,
      continuous_id, fun s u t hs hsu hut => ?_⟩
    obtain ⟨h1, h2⟩ := moment_of_lipschitz (gam1 ()) gam1_lipschitz hsu hut
    simp only [integral_dirac, id, rpow_two', rpow_four']
    exact ⟨h1, h2⟩

end DomainsTest.Biology.Epidemiology.VaryingInfectivityFluctuations
