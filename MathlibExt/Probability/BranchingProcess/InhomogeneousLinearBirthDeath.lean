/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The linear birth–death process with time-varying rates

In the linear birth–death process with time-varying rates every individual alive at time `t`
gives birth at rate `b t` and dies at rate `d t`, independently of the others. Started from one
individual at time `s`, the probabilities `p t n` of `n` individuals at time `t ≥ s` solve the
forward Kolmogorov equations (the master equation) `∂ₜ p t 0 = d t * p t 1` and
`∂ₜ p t (n + 1) = b t * n * p t n - (b t + d t) (n + 1) p t (n + 1) + d t (n + 2) p t (n + 2)`,
with `p s` the point mass at `1` (`IsForwardSolution`). With `ρ(s, t) = ∫_s^t (d - b)`,
`B(s, t) = ∫_s^t d(u) e^{ρ(s, u)} du` and `A(s, t) = ∫_s^t b(u) e^{ρ(s, u)} du`, Kendall's law is
`p t 0 = α = B / (1 + B)` and `p t (n + 1) = (1 - α) (1 - β) β ^ n` with `β = A / (1 + B)`.

This file proves, for rates continuous on `[s, ∞)` with `d ≥ 0` there, that Kendall's law solves
the forward equations, that every solution of the forward equations with values in `[0, 1]` has
Kendall's extinction probability `α`, and that the lineage started at time `s` therefore survives
in the long run with probability `1 / (1 + ∫_s^∞ d(u) e^{ρ(s, u)} du)`.

## Main definitions

* `rho b d s t`: `ρ(s, t) = ∫_s^t (d - b)`.
* `deathIntegral b d s t`, `birthIntegral b d s t`: `B(s, t)` and `A(s, t)`.
* `extinctionProb b d s t`, `geomRatio b d s t`: `α(s, t)` and `β(s, t)`.
* `prob b d s t`: Kendall's law at time `t` of the process started from one individual at `s`.
* `survivalProb b d s`: `1 / (1 + ∫_s^∞ d(u) e^{ρ(s, u)} du)`, `0` when the integral diverges.
* `IsForwardSolution b d s p`: `p` solves the forward equations from one individual at time `s`,
  with values in `[0, 1]`.

## Main results

* `prob_self`, `hasDerivAt_prob_zero`, `hasDerivAt_prob_succ`, `isForwardSolution_prob`: for
  nonnegative rates, Kendall's law is a solution of the forward equations with values in
  `[0, 1]`.
* `IsForwardSolution.eq_extinctionProb`: every such solution has `p t 0 = α(s, t)`.
* `tendsto_one_sub_extinctionProb`, `IsForwardSolution.tendsto_one_sub`: `1 - p t 0` tends to
  `survivalProb b d s` as `t → ∞`; `survivalProb_eq_of_integrableOn` gives it as
  `1 / (1 + ∫_s^∞ d(u) e^{ρ(s, u)} du)` with a Bochner integral when the integral converges.
* `survivalProb_eq_zero_of_le`: extinction is certain if `b ≤ d₀` after `s` for a constant death
  rate `d₀ > 0`.
* `tendsto_survivalProb_atTop`: for a constant death rate `d₀` and `b t → b_∞ > d₀`, the survival
  probability of a lineage started at time `s` tends to `1 - d₀ / b_∞` as `s → ∞`.
* `prob_const`, `survivalProb_const`: with constant rates these are the law
  `LinearBirthDeath.prob b d (t - s)` and the survival probability `1 - d / b` (for `d < b`) of
  `MathlibExt.Probability.LinearBirthDeath`.

## Implementation notes

The process itself is not constructed; it is described by its forward equations, as
`MathlibExt.Probability.LinearBirthDeath` does for constant rates. Uniqueness of the extinction
probability is proved along the characteristic of the generating-function equation through
`(0, T)`: `z(u) = α(u, T)` (`charZ_eq_extinctionProb`) solves `z' = -d + (b + d) z - b z²` with
`z T = 0`, and for a solution `p` of the forward equations the derivative of
`u ↦ ∑_{n ≤ N + 1} p u n * z u ^ n` telescopes to
`d (N + 2) p_(N+2) z^(N+1) - b (N + 1) p_(N+1) z^(N+2)`, which tends to `0` uniformly on `(s, T)`
as `N → ∞`, since `z` stays below some `z_max < 1` on `[s, T]`. So
`p T 0 = ∑_n p T n * z T ^ n = ∑_n p s n * z s ^ n = α(s, T)`; only finite sums appear.

## References

* D. G. Kendall, *On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948),
  1–15.
* L. Marrec and A.-F. Bitbol, *Adapt or perish: evolutionary rescue in a gradually deteriorating
  environment*, Genetics 216 (2020), 573–583, Supporting Information, section 1, Eqs. (S1)–(S6)
  (numbering of arXiv:2005.01625v2).
-/

@[expose] public section

open Real Filter Topology Set MeasureTheory

namespace MathlibExt.Probability.InhomogeneousLinearBirthDeath

/-! ### Kendall's quantities -/

/-- The exponent `ρ(s, t) = ∫_s^t (d u - b u) du` of Kendall's formulas for the linear
birth–death process with per-capita birth rate `b` and death rate `d`, from time `s` to time
`t`. -/
noncomputable def rho (b d : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ u in s..t, (d u - b u)

/-- Kendall's death integral `B(s, t) = ∫_s^t d u * exp (ρ(s, u)) du`. -/
noncomputable def deathIntegral (b d : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ u in s..t, d u * exp (rho b d s u)

/-- Kendall's birth integral `A(s, t) = ∫_s^t b u * exp (ρ(s, u)) du`. -/
noncomputable def birthIntegral (b d : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ u in s..t, b u * exp (rho b d s u)

/-- Kendall's extinction probability `α(s, t) = B(s, t) / (1 + B(s, t))`, with `B` the death
integral `deathIntegral b d s t`. For rates continuous on `[s, ∞)` with `d ≥ 0` there, every
solution `p` of the forward equations from one individual at time `s` has `p t 0 = α(s, t)` for
every `t ≥ s` (`IsForwardSolution.eq_extinctionProb`). -/
noncomputable def extinctionProb (b d : ℝ → ℝ) (s t : ℝ) : ℝ :=
  deathIntegral b d s t / (1 + deathIntegral b d s t)

/-- Kendall's geometric ratio `β(s, t) = A(s, t) / (1 + B(s, t))`, with `A` the birth integral
`birthIntegral b d s t` and `B` the death integral `deathIntegral b d s t`. -/
noncomputable def geomRatio (b d : ℝ → ℝ) (s t : ℝ) : ℝ :=
  birthIntegral b d s t / (1 + deathIntegral b d s t)

/-- Kendall's law at time `t` of the linear birth–death process with per-capita birth rate `b`
and death rate `d` started from one individual at time `s`: `prob b d s t 0 = α(s, t)` and
`prob b d s t (n + 1) = (1 - α(s, t)) (1 - β(s, t)) β(s, t) ^ n`, with `α = extinctionProb b d s t`
and `β = geomRatio b d s t`. For rates continuous and nonnegative on `[s, ∞)` it solves the
forward equations (`isForwardSolution_prob`). -/
noncomputable def prob (b d : ℝ → ℝ) (s t : ℝ) : ℕ → ℝ
  | 0 => extinctionProb b d s t
  | n + 1 => (1 - extinctionProb b d s t) * (1 - geomRatio b d s t) * geomRatio b d s t ^ n

/-- Kendall's survival probability `1 / (1 + ∫_s^∞ d u * exp (ρ(s, u)) du)`. The integral is a
lower Lebesgue integral in `ℝ≥0∞`, so the expression is `0` when the integral diverges. For rates
continuous on `[s, ∞)` with `d ≥ 0` there, it is the limit of `1 - p t 0` as `t → ∞` for every
solution `p` of the forward equations from one individual at time `s`
(`IsForwardSolution.tendsto_one_sub`). -/
noncomputable def survivalProb (b d : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((1 + ∫⁻ u in Ioi s, ENNReal.ofReal (d u * exp (rho b d s u)))⁻¹).toReal

/-- The forward Kolmogorov equations of the linear birth–death process with per-capita birth
rate `b` and death rate `d`, started from one individual at time `s`, for a family `p t n` (the
probability of `n` individuals at time `t`) with values in `[0, 1]` for `t ≥ s`: `p s` is the
point mass at `1`, each `t ↦ p t n` is continuous on `[s, ∞)`, and for `t > s`
`∂ₜ p t 0 = d t * p t 1` and
`∂ₜ p t (n + 1) = b t * n * p t n - (b t + d t) * (n + 1) * p t (n + 1)
  + d t * (n + 2) * p t (n + 2)`. -/
structure IsForwardSolution (b d : ℝ → ℝ) (s : ℝ) (p : ℝ → ℕ → ℝ) : Prop where
  initial : ∀ n, p s n = if n = 1 then 1 else 0
  nonneg : ∀ t, s ≤ t → ∀ n, 0 ≤ p t n
  le_one : ∀ t, s ≤ t → ∀ n, p t n ≤ 1
  continuousOn : ∀ n, ContinuousOn (fun t ↦ p t n) (Ici s)
  hasDerivAt_zero : ∀ t, s < t → HasDerivAt (fun u ↦ p u 0) (d t * p t 1) t
  hasDerivAt_succ : ∀ t, s < t → ∀ n : ℕ, HasDerivAt (fun u ↦ p u (n + 1))
    (b t * n * p t n - (b t + d t) * (n + 1) * p t (n + 1) + d t * (n + 2) * p t (n + 2)) t

variable {b d : ℝ → ℝ} {s t : ℝ}

/-! ### Continuity and derivatives in the final time -/

/-- A function continuous on every `[s, T]` is continuous on `[s, ∞)`. -/
private lemma continuousOn_Ici_of_forall_Icc {f : ℝ → ℝ}
    (h : ∀ T, s ≤ T → ContinuousOn f (Icc s T)) : ContinuousOn f (Ici s) := by
  intro t ht
  have hmem : Icc s (t + 1) ∈ 𝓝[Ici s] t :=
    mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact ((h (t + 1) (by linarith [mem_Ici.1 ht])) t
    ⟨mem_Ici.1 ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- The primitive `t ↦ ∫_s^t f` of a function continuous on `[s, ∞)` is continuous there. -/
private lemma continuousOn_primitive {f : ℝ → ℝ} (hf : ContinuousOn f (Ici s)) :
    ContinuousOn (fun t ↦ ∫ u in s..t, f u) (Ici s) := by
  refine continuousOn_Ici_of_forall_Icc fun T hT ↦ ?_
  have := intervalIntegral.continuousOn_primitive_interval
    (μ := volume) (a := s) (b := T) (f := f)
    ((hf.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set (by rw [uIcc_of_le hT]))
  rwa [uIcc_of_le hT] at this

/-- **FTC** on `[s, ∞)`: for `f` continuous on `[s, ∞)` and `t > s`, `t ↦ ∫_s^t f` has
derivative `f t` at `t`. -/
private lemma hasDerivAt_primitive {f : ℝ → ℝ} (hf : ContinuousOn f (Ici s)) (ht : s < t) :
    HasDerivAt (fun t ↦ ∫ u in s..t, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
    ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hf.continuousAt (Ici_mem_nhds ht))

section Rates

variable (hb : ContinuousOn b (Ici s)) (hd : ContinuousOn d (Ici s))
include hb hd

lemma continuousOn_rho : ContinuousOn (rho b d s) (Ici s) :=
  continuousOn_primitive (hd.sub hb)

lemma hasDerivAt_rho (ht : s < t) : HasDerivAt (rho b d s) (d t - b t) t :=
  hasDerivAt_primitive (f := fun u ↦ d u - b u) (hd.sub hb) ht

private lemma continuousOn_deathIntegrand :
    ContinuousOn (fun u ↦ d u * exp (rho b d s u)) (Ici s) :=
  hd.mul ((continuousOn_rho hb hd).rexp)

private lemma continuousOn_birthIntegrand :
    ContinuousOn (fun u ↦ b u * exp (rho b d s u)) (Ici s) :=
  hb.mul ((continuousOn_rho hb hd).rexp)

lemma continuousOn_deathIntegral : ContinuousOn (deathIntegral b d s) (Ici s) :=
  continuousOn_primitive (continuousOn_deathIntegrand hb hd)

lemma continuousOn_birthIntegral : ContinuousOn (birthIntegral b d s) (Ici s) :=
  continuousOn_primitive (continuousOn_birthIntegrand hb hd)

lemma hasDerivAt_deathIntegral (ht : s < t) :
    HasDerivAt (deathIntegral b d s) (d t * exp (rho b d s t)) t :=
  hasDerivAt_primitive (f := fun u ↦ d u * exp (rho b d s u)) (continuousOn_deathIntegrand hb hd)
    ht

lemma hasDerivAt_birthIntegral (ht : s < t) :
    HasDerivAt (birthIntegral b d s) (b t * exp (rho b d s t)) t :=
  hasDerivAt_primitive (f := fun u ↦ b u * exp (rho b d s u)) (continuousOn_birthIntegrand hb hd)
    ht

/-- Kendall's identity: for rates continuous on `[s, ∞)` and `t ≥ s`,
`1 + B(s, t) - A(s, t) = exp (ρ(s, t))`, from `∫_s^t (d - b) e^ρ = e^{ρ(s, t)} - 1`. -/
lemma one_add_deathIntegral_sub_birthIntegral (ht : s ≤ t) :
    1 + deathIntegral b d s t - birthIntegral b d s t = exp (rho b d s t) := by
  have hcont : ContinuousOn (fun u ↦ exp (rho b d s u)) (Icc s t) :=
    (continuousOn_rho hb hd).rexp.mono Icc_subset_Ici_self
  have hint : IntervalIntegrable (fun u ↦ (d u - b u) * exp (rho b d s u)) volume s t :=
    (((hd.sub hb).mul (continuousOn_rho hb hd).rexp).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont
    (fun u hu ↦ ((hasDerivAt_rho hb hd hu.1).exp).hasDerivWithinAt)
    (hint.congr fun u _ ↦ mul_comm _ _)
  have h0 : rho b d s s = 0 := by simp [rho]
  have hsub : deathIntegral b d s t - birthIntegral b d s t
      = ∫ u in s..t, (d u - b u) * exp (rho b d s u) := by
    rw [deathIntegral, birthIntegral, ← intervalIntegral.integral_sub
      ((continuousOn_deathIntegrand hb hd).mono Icc_subset_Ici_self
        |>.intervalIntegrable_of_Icc ht)
      ((continuousOn_birthIntegrand hb hd).mono Icc_subset_Ici_self
        |>.intervalIntegrable_of_Icc ht)]
    congr 1
    funext u
    ring
  rw [add_sub_assoc, hsub]
  have : ∫ u in s..t, (d u - b u) * exp (rho b d s u)
      = ∫ u in s..t, exp (rho b d s u) * (d u - b u) := by
    congr 1
    funext u
    ring
  rw [this, hftc, h0, exp_zero]
  ring

end Rates

/-- At time `s` the population is one individual: `prob b d s s` is the point mass at `1`. -/
theorem prob_self (b d : ℝ → ℝ) (s : ℝ) (n : ℕ) :
    prob b d s s n = if n = 1 then 1 else 0 := by
  rcases n with _ | _ | n <;>
    simp [prob, extinctionProb, geomRatio, deathIntegral, birthIntegral]

/-! ### Bounds -/

lemma deathIntegral_nonneg (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s ≤ t) :
    0 ≤ deathIntegral b d s t :=
  intervalIntegral.integral_nonneg ht fun u hu ↦ mul_nonneg (hd0 u hu.1) (exp_pos _).le

lemma birthIntegral_nonneg (hb0 : ∀ u, s ≤ u → 0 ≤ b u) (ht : s ≤ t) :
    0 ≤ birthIntegral b d s t :=
  intervalIntegral.integral_nonneg ht fun u hu ↦ mul_nonneg (hb0 u hu.1) (exp_pos _).le

private lemma one_add_deathIntegral_pos (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s ≤ t) :
    0 < 1 + deathIntegral b d s t := by
  linarith [deathIntegral_nonneg (b := b) hd0 ht]

lemma extinctionProb_nonneg (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s ≤ t) :
    0 ≤ extinctionProb b d s t :=
  div_nonneg (deathIntegral_nonneg hd0 ht) (one_add_deathIntegral_pos hd0 ht).le

-- `1 - α(s, t) = 1 / (1 + B(s, t))`.
lemma one_sub_extinctionProb (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s ≤ t) :
    1 - extinctionProb b d s t = 1 / (1 + deathIntegral b d s t) := by
  have := (one_add_deathIntegral_pos (b := b) hd0 ht).ne'
  rw [extinctionProb]
  field_simp
  ring

lemma extinctionProb_lt_one (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s ≤ t) :
    extinctionProb b d s t < 1 := by
  have h := one_sub_extinctionProb (b := b) hd0 ht
  have : 0 < 1 / (1 + deathIntegral b d s t) := by
    have := one_add_deathIntegral_pos (b := b) hd0 ht
    positivity
  linarith

section Rates

variable (hb : ContinuousOn b (Ici s)) (hd : ContinuousOn d (Ici s))
include hb hd

-- `1 - β(s, t) = exp (ρ(s, t)) / (1 + B(s, t))`.
lemma one_sub_geomRatio (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s ≤ t) :
    1 - geomRatio b d s t = exp (rho b d s t) / (1 + deathIntegral b d s t) := by
  have := (one_add_deathIntegral_pos (b := b) hd0 ht).ne'
  rw [geomRatio, ← one_add_deathIntegral_sub_birthIntegral hb hd ht]
  field_simp

lemma geomRatio_lt_one (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s ≤ t) :
    geomRatio b d s t < 1 := by
  have h := one_sub_geomRatio hb hd hd0 ht
  have : 0 < exp (rho b d s t) / (1 + deathIntegral b d s t) :=
    div_pos (exp_pos _) (one_add_deathIntegral_pos hd0 ht)
  linarith

lemma continuousOn_extinctionProb (hd0 : ∀ u, s ≤ u → 0 ≤ d u) :
    ContinuousOn (extinctionProb b d s) (Ici s) :=
  (continuousOn_deathIntegral hb hd).div (continuousOn_const.add (continuousOn_deathIntegral hb hd))
    fun _ hu ↦ (one_add_deathIntegral_pos hd0 hu).ne'

lemma continuousOn_geomRatio (hd0 : ∀ u, s ≤ u → 0 ≤ d u) :
    ContinuousOn (geomRatio b d s) (Ici s) :=
  (continuousOn_birthIntegral hb hd).div (continuousOn_const.add (continuousOn_deathIntegral hb hd))
    fun _ hu ↦ (one_add_deathIntegral_pos hd0 hu).ne'

-- `∂ₜ α(s, t) = d t * (1 - α(s, t)) * (1 - β(s, t))`.
lemma hasDerivAt_extinctionProb_right (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s < t) :
    HasDerivAt (extinctionProb b d s)
      (d t * (1 - extinctionProb b d s t) * (1 - geomRatio b d s t)) t := by
  have hB := hasDerivAt_deathIntegral hb hd ht
  have hpos := one_add_deathIntegral_pos (b := b) hd0 ht.le
  have hid := one_add_deathIntegral_sub_birthIntegral hb hd ht.le
  change HasDerivAt (fun x ↦ deathIntegral b d s x / (1 + deathIntegral b d s x)) _ t
  refine (hB.div (hB.const_add 1) hpos.ne').congr_deriv ?_
  simp only [extinctionProb, geomRatio]
  rw [← hid]
  field_simp

-- `∂ₜ β(s, t) = (1 - β(s, t)) * (b t - d t * β(s, t))`.
lemma hasDerivAt_geomRatio_right (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s < t) :
    HasDerivAt (geomRatio b d s)
      ((1 - geomRatio b d s t) * (b t - d t * geomRatio b d s t)) t := by
  have hA := hasDerivAt_birthIntegral hb hd ht
  have hB := hasDerivAt_deathIntegral hb hd ht
  have hpos := one_add_deathIntegral_pos (b := b) hd0 ht.le
  have hid := one_add_deathIntegral_sub_birthIntegral hb hd ht.le
  change HasDerivAt (fun x ↦ birthIntegral b d s x / (1 + deathIntegral b d s x)) _ t
  refine (hA.div (hB.const_add 1) hpos.ne').congr_deriv ?_
  simp only [geomRatio]
  rw [← hid]
  field_simp

/-! ### Kendall's law solves the forward equations -/

/-- Forward Kolmogorov equation for the empty state: for rates continuous on `[s, ∞)` with
`d ≥ 0` there, Kendall's law satisfies `∂ₜ p₀ = d t * p₁` at every `t > s`. -/
theorem hasDerivAt_prob_zero (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s < t) :
    HasDerivAt (fun u ↦ prob b d s u 0) (d t * prob b d s t 1) t := by
  convert hasDerivAt_extinctionProb_right hb hd hd0 ht using 1
  · rfl
  rw [show prob b d s t 1 = (1 - extinctionProb b d s t) * (1 - geomRatio b d s t) *
    geomRatio b d s t ^ 0 from rfl]
  ring

/-- Forward Kolmogorov equation for the state `n + 1`: for rates continuous on `[s, ∞)` with
`d ≥ 0` there, Kendall's law satisfies
`∂ₜ p_(n+1) = b t * n * p_n - (b t + d t) (n + 1) p_(n+1) + d t (n + 2) p_(n+2)` at every
`t > s`. -/
theorem hasDerivAt_prob_succ (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s < t) (n : ℕ) :
    HasDerivAt (fun u ↦ prob b d s u (n + 1))
      (b t * n * prob b d s t n - (b t + d t) * (n + 1) * prob b d s t (n + 1)
        + d t * (n + 2) * prob b d s t (n + 2)) t := by
  have hα := hasDerivAt_extinctionProb_right hb hd hd0 ht
  have hβ := hasDerivAt_geomRatio_right hb hd hd0 ht
  have := ((hα.const_sub 1).mul (hβ.const_sub 1)).mul (hβ.pow n)
  simp only [prob]
  convert this using 1
  set α := extinctionProb b d s t
  set β := geomRatio b d s t
  simp only [Pi.mul_apply, Pi.pow_apply]
  rcases n with _ | n
  · simp only [Nat.cast_zero, mul_zero, zero_mul, pow_zero, mul_one, zero_add, add_zero]
    ring
  · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring

/-- **Kendall's law solves the forward equations.** For birth and death rates `b`, `d` continuous
and nonnegative on `[s, ∞)`, Kendall's law `prob b d s` is a solution, with values in `[0, 1]`, of
the forward Kolmogorov equations of the linear birth–death process started from one individual at
time `s`. -/
theorem isForwardSolution_prob (hb0 : ∀ u, s ≤ u → 0 ≤ b u) (hd0 : ∀ u, s ≤ u → 0 ≤ d u) :
    IsForwardSolution b d s (prob b d s) where
  initial := prob_self b d s
  nonneg t ht n := by
    rcases n with _ | n
    · exact extinctionProb_nonneg hd0 ht
    · have h1 := extinctionProb_lt_one (b := b) hd0 ht
      have h2 := geomRatio_lt_one hb hd hd0 ht
      have h3 : 0 ≤ geomRatio b d s t :=
        div_nonneg (birthIntegral_nonneg hb0 ht) (one_add_deathIntegral_pos hd0 ht).le
      simp only [prob]
      have : 0 ≤ geomRatio b d s t ^ n := pow_nonneg h3 n
      have : 0 ≤ (1 - extinctionProb b d s t) * (1 - geomRatio b d s t) :=
        mul_nonneg (by linarith) (by linarith)
      positivity
  le_one t ht n := by
    rcases n with _ | n
    · exact (extinctionProb_lt_one hd0 ht).le
    · have h1 := extinctionProb_nonneg (b := b) hd0 ht
      have h2 := geomRatio_lt_one hb hd hd0 ht
      have h3 : 0 ≤ geomRatio b d s t :=
        div_nonneg (birthIntegral_nonneg hb0 ht) (one_add_deathIntegral_pos hd0 ht).le
      have h4 : geomRatio b d s t ^ n ≤ 1 := pow_le_one₀ h3 h2.le
      have h5 : 0 ≤ geomRatio b d s t ^ n := pow_nonneg h3 n
      simp only [prob]
      calc (1 - extinctionProb b d s t) * (1 - geomRatio b d s t) * geomRatio b d s t ^ n
          ≤ 1 * 1 * 1 := by gcongr <;> nlinarith
        _ = 1 := by ring
  continuousOn n := by
    rcases n with _ | n
    · exact continuousOn_extinctionProb hb hd hd0
    · exact ((continuousOn_const.sub (continuousOn_extinctionProb hb hd hd0)).mul
        (continuousOn_const.sub (continuousOn_geomRatio hb hd hd0))).mul
        ((continuousOn_geomRatio hb hd hd0).pow n)
  hasDerivAt_zero t ht := hasDerivAt_prob_zero hb hd hd0 ht
  hasDerivAt_succ t ht n := hasDerivAt_prob_succ hb hd hd0 ht n

end Rates

/-! ### The extinction probability is forced by the forward equations

Fix a horizon `T ≥ s`. The function `z u = W u / (1 + W u)`, with
`W u = exp (-ρ(s, u)) (B(s, T) - B(s, u))`, which is `B(u, T)` for `u ∈ [s, T]`
(`charW_eq_deathIntegral`), so that `z u = α(u, T)` there, solves the backward equation
`z' = -d + (b + d) z - b z²` on `(s, T)`, with `z T = 0` and `z s = α(s, T)`. For a solution `p` of
the forward equations, the derivative of `u ↦ ∑_{n ≤ N + 1} p u n * z u ^ n` telescopes to
`d (N + 2) p_(N+2) z^(N+1) - b (N + 1) p_(N+1) z^(N+2)`, which tends to `0` as `N → ∞` uniformly on
`(s, T)`, as `z ≤ z_max < 1` there. So that sum takes the same value `p T 0` at `T` as `z s` at
`s`. -/

/-- `W u = exp (-ρ(s, u)) (B(s, T) - B(s, u))`. -/
private noncomputable def charW (b d : ℝ → ℝ) (s T u : ℝ) : ℝ :=
  exp (-rho b d s u) * (deathIntegral b d s T - deathIntegral b d s u)

/-- The characteristic `z u = W u / (1 + W u)`. -/
private noncomputable def charZ (b d : ℝ → ℝ) (s T u : ℝ) : ℝ :=
  charW b d s T u / (1 + charW b d s T u)

private lemma charZ_self (b d : ℝ → ℝ) (s T : ℝ) :
    charZ b d s T s = extinctionProb b d s T := by
  simp [charZ, charW, extinctionProb, rho, deathIntegral]

private lemma charZ_right (b d : ℝ → ℝ) (s T : ℝ) : charZ b d s T T = 0 := by
  simp [charZ, charW]

/-- The right sides of the forward equations. -/
private noncomputable def forwardRHS (b d : ℝ → ℝ) (p : ℝ → ℕ → ℝ) (u : ℝ) : ℕ → ℝ
  | 0 => d u * p u 1
  | n + 1 => b u * n * p u n - (b u + d u) * (n + 1) * p u (n + 1) + d u * (n + 2) * p u (n + 2)

/-- The telescoping identity: along the backward equation `z' = -d + (b + d) z - b z²`, the
derivative of `∑_{n ≤ N} p_n z^n` is `d (N + 1) p_(N+1) z^N - b N p_N z^(N+1)`. -/
private lemma sum_forwardRHS (b d : ℝ → ℝ) (p : ℝ → ℕ → ℝ) (u z : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (forwardRHS b d p u n * z ^ n
      + p u n * (n * z ^ (n - 1) * (-d u + (b u + d u) * z - b u * z ^ 2)))
    = d u * (N + 1) * p u (N + 1) * z ^ N - b u * N * p u N * z ^ (N + 1) := by
  induction N with
  | zero => simp [forwardRHS]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [forwardRHS, Nat.add_sub_cancel]
    push_cast
    ring

section Characteristic

variable (hb : ContinuousOn b (Ici s)) (hd : ContinuousOn d (Ici s))
  (hd0 : ∀ u, s ≤ u → 0 ≤ d u) {T : ℝ}
include hb hd hd0

private lemma charW_nonneg {u : ℝ} (hu : u ∈ Icc s T) : 0 ≤ charW b d s T u := by
  have hint : ∀ v w, s ≤ v → v ≤ w →
      IntervalIntegrable (fun x ↦ d x * exp (rho b d s x)) volume v w := fun v w hv hvw ↦
    ((continuousOn_deathIntegrand hb hd).mono
      (Icc_subset_Ici_iff hvw |>.2 hv)).intervalIntegrable_of_Icc hvw
  have : deathIntegral b d s T - deathIntegral b d s u
      = ∫ x in u..T, d x * exp (rho b d s x) :=
    intervalIntegral.integral_interval_sub_left (hint s T le_rfl (hu.1.trans hu.2))
      (hint s u le_rfl hu.1)
  rw [charW, this]
  exact mul_nonneg (exp_pos _).le (intervalIntegral.integral_nonneg hu.2
    fun x hx ↦ mul_nonneg (hd0 x (hu.1.trans hx.1)) (exp_pos _).le)

omit hd0 in
/-- For rates continuous on `[s, ∞)` and `u ∈ [s, T]`, `W u = B(u, T)`. -/
private lemma charW_eq_deathIntegral {u : ℝ} (hu : u ∈ Icc s T) :
    charW b d s T u = deathIntegral b d u T := by
  have hint : ∀ v w, s ≤ v → v ≤ w →
      IntervalIntegrable (fun x ↦ d x * exp (rho b d s x)) volume v w := fun v w hv hvw ↦
    ((continuousOn_deathIntegrand hb hd).mono
      (Icc_subset_Ici_iff hvw |>.2 hv)).intervalIntegrable_of_Icc hvw
  have hi : ∀ w, s ≤ w → IntervalIntegrable (fun x ↦ d x - b x) volume s w := fun w hw ↦
    ((hd.sub hb).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hw
  have hρ : ∀ v, u ≤ v → rho b d u v = rho b d s v - rho b d s u := fun v hv ↦
    (intervalIntegral.integral_interval_sub_left (hi v (hu.1.trans hv)) (hi u hu.1)).symm
  have hB : deathIntegral b d s T - deathIntegral b d s u
      = ∫ x in u..T, d x * exp (rho b d s x) :=
    intervalIntegral.integral_interval_sub_left (hint s T le_rfl (hu.1.trans hu.2))
      (hint s u le_rfl hu.1)
  rw [charW, hB, deathIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hu.2] at hx
  rw [hρ x hx.1, sub_eq_add_neg, exp_add]
  ring

omit hd0 in
/-- For rates continuous on `[s, ∞)` and `u ∈ [s, T]`, `z u = α(u, T)`. -/
private lemma charZ_eq_extinctionProb {u : ℝ} (hu : u ∈ Icc s T) :
    charZ b d s T u = extinctionProb b d u T := by
  rw [charZ, charW_eq_deathIntegral hb hd hu, extinctionProb]

omit hd0 in
private lemma continuousOn_charW : ContinuousOn (charW b d s T) (Icc s T) :=
  (((continuousOn_rho hb hd).neg.rexp).mul
    (continuousOn_const.sub (continuousOn_deathIntegral hb hd))).mono Icc_subset_Ici_self

private lemma continuousOn_charZ : ContinuousOn (charZ b d s T) (Icc s T) :=
  (continuousOn_charW hb hd).div (continuousOn_const.add (continuousOn_charW hb hd))
    fun _ hu ↦ by linarith [charW_nonneg hb hd hd0 hu]

/-- For rates continuous on `[s, ∞)` with `d ≥ 0` there, `z` solves the backward equation
`z' = -d + (b + d) z - b z²` at every point of `(s, T)`. -/
private lemma hasDerivAt_charZ {u : ℝ} (hu : u ∈ Ioo s T) :
    HasDerivAt (charZ b d s T)
      (-d u + (b u + d u) * charZ b d s T u - b u * charZ b d s T u ^ 2) u := by
  have hρ := hasDerivAt_rho hb hd hu.1
  have hB := hasDerivAt_deathIntegral hb hd hu.1
  have hW : HasDerivAt (charW b d s T) (-(d u - b u) * charW b d s T u - d u) u := by
    have := (hρ.neg.exp).mul (hB.const_sub (deathIntegral b d s T))
    refine this.congr_deriv ?_
    simp only [charW]
    have : exp (-rho b d s u) * exp (rho b d s u) = 1 := by rw [← exp_add]; simp
    linear_combination (-(d u)) * this
  have hpos : 0 < 1 + charW b d s T u := by
    linarith [charW_nonneg hb hd hd0 (Ioo_subset_Icc_self hu)]
  refine (hW.div (hW.const_add 1) hpos.ne').congr_deriv ?_
  simp only [charZ]
  field_simp
  ring

private lemma exists_charZ_le :
    ∃ m, 0 ≤ m ∧ m < 1 ∧ ∀ u ∈ Icc s T, 0 ≤ charZ b d s T u ∧ charZ b d s T u ≤ m := by
  obtain ⟨C₀, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_charW hb hd)
  set C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨C / (1 + C), div_nonneg hC0 (by linarith), (div_lt_one (by linarith)).2 (by linarith),
    fun u hu ↦ ?_⟩
  have h0 := charW_nonneg hb hd hd0 hu
  have h1 : charW b d s T u ≤ C :=
    ((le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hC u hu)).trans (le_max_left _ _)
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [charZ, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end Characteristic

/-- **The forward equations force Kendall's extinction probability.** Let the birth and death
rates `b`, `d` be continuous on `[s, ∞)`, with `d ≥ 0` there. If `p` solves, with values in
`[0, 1]`, the forward Kolmogorov equations of the linear birth–death process started from one
individual at time `s` (`IsForwardSolution b d s p`), then `p T 0 = α(s, T)` for every `T ≥ s`. -/
theorem IsForwardSolution.eq_extinctionProb {p : ℝ → ℕ → ℝ} (hp : IsForwardSolution b d s p)
    (hb : ContinuousOn b (Ici s)) (hd : ContinuousOn d (Ici s)) (hd0 : ∀ u, s ≤ u → 0 ≤ d u)
    {T : ℝ} (hT : s ≤ T) : p T 0 = extinctionProb b d s T := by
  rcases hT.eq_or_lt with rfl | hsT
  · rw [hp.initial]
    simp [extinctionProb, deathIntegral]
  set z := charZ b d s T
  obtain ⟨m, hm0, hm1, hzm⟩ := exists_charZ_le (T := T) hb hd hd0
  have hIcc : Icc s T ⊆ Ici s := Icc_subset_Ici_self
  obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb.mono hIcc)
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.mono hIcc)
  set M := max Cb Cd
  -- the truncated generating functions along the characteristic
  set Φ : ℕ → ℝ → ℝ := fun N u ↦ ∑ n ∈ Finset.range (N + 2), p u n * z u ^ n
  have hΦT : ∀ N, Φ N T = p T 0 := by
    intro N
    simp only [Φ, z, charZ_right]
    rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [zero_pow hn]) (by simp)]
    simp
  have hΦs : ∀ N, Φ N s = z s := by
    intro N
    simp only [Φ, hp.initial]
    rw [Finset.sum_eq_single 1 (fun n _ hn ↦ by simp [hn]) (by simp)]
    simp
  have hpd : ∀ u, s < u → ∀ n, HasDerivAt (fun v ↦ p v n) (forwardRHS b d p u n) u := by
    intro u hu n
    rcases n with _ | n
    · exact hp.hasDerivAt_zero u hu
    · exact hp.hasDerivAt_succ u hu n
  have hΦd : ∀ N, ∀ u ∈ Ioo s T, HasDerivAt (Φ N)
      (d u * (N + 1 + 1) * p u (N + 1 + 1) * z u ^ (N + 1)
        - b u * (N + 1 : ℕ) * p u (N + 1) * z u ^ (N + 1 + 1)) u := by
    intro N u hu
    have hz := hasDerivAt_charZ hb hd hd0 hu
    have := HasDerivAt.fun_sum (u := Finset.range (N + 2))
      (A := fun n v ↦ p v n * z v ^ n) (x := u)
      (fun n _ ↦ (hpd u hu.1 n).mul (hz.pow n))
    convert this using 1
    rw [sum_forwardRHS b d p u (z u) (N + 1)]
    push_cast
    ring
  have hΦc : ∀ N, ContinuousOn (Φ N) (Icc s T) := by
    intro N
    exact continuousOn_finsetSum _ fun n _ ↦ ((hp.continuousOn n).mono Icc_subset_Ici_self).mul
      ((continuousOn_charZ hb hd hd0).pow n)
  -- the bound on the derivative
  have hbound : ∀ N : ℕ, |p T 0 - z s| ≤ 2 * M * (T - s) * ((N + 1 + 1) * m ^ (N + 1)) := by
    intro N
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Φ N) _ hsT (hΦc N) (hΦd N)
    rw [hΦT, hΦs] at hslope
    have hcI : c ∈ Icc s T := Ioo_subset_Icc_self hc
    have hzc := hzm c hcI
    have hbc : |b c| ≤ M := ((Real.norm_eq_abs _) ▸ hCb c hcI).trans (le_max_left _ _)
    have hdc : |d c| ≤ M := ((Real.norm_eq_abs _) ▸ hCd c hcI).trans (le_max_right _ _)
    have hp1 := hp.nonneg c hcI.1
    have hp2 := hp.le_one c hcI.1
    have hM : 0 ≤ M := (abs_nonneg _).trans hbc
    have hzpow : ∀ k, 0 ≤ z c ^ k ∧ z c ^ k ≤ m ^ k := fun k ↦
      ⟨pow_nonneg hzc.1 k, pow_le_pow_left₀ hzc.1 hzc.2 k⟩
    have hderiv : |d c * (N + 1 + 1) * p c (N + 1 + 1) * z c ^ (N + 1)
        - b c * (N + 1 : ℕ) * p c (N + 1) * z c ^ (N + 1 + 1)|
        ≤ 2 * M * ((N + 1 + 1) * m ^ (N + 1)) := by
      have hmle : m ^ (N + 1 + 1) ≤ m ^ (N + 1) := pow_le_pow_of_le_one hm0 hm1.le (by omega)
      have e1 : |d c * (N + 1 + 1) * p c (N + 1 + 1) * z c ^ (N + 1)|
          ≤ M * ((N + 1 + 1) * m ^ (N + 1)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hzpow _).1,
          abs_of_nonneg (hp1 _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ N + 1 + 1)]
        have := (hzpow (N + 1)).2
        have := hp2 (N + 1 + 1)
        calc |d c| * (N + 1 + 1) * p c (N + 1 + 1) * z c ^ (N + 1)
            ≤ M * (N + 1 + 1) * 1 * m ^ (N + 1) := by
              gcongr
              all_goals first
                | exact hp1 _
                | exact (hzpow _).1
          _ = M * ((N + 1 + 1) * m ^ (N + 1)) := by ring
      have e2 : |b c * (N + 1 : ℕ) * p c (N + 1) * z c ^ (N + 1 + 1)|
          ≤ M * ((N + 1 + 1) * m ^ (N + 1)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hzpow _).1,
          abs_of_nonneg (hp1 _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))]
        have := (hzpow (N + 1 + 1)).2
        have := hp2 (N + 1)
        calc |b c| * ((N + 1 : ℕ) : ℝ) * p c (N + 1) * z c ^ (N + 1 + 1)
            ≤ M * (N + 1 + 1) * 1 * m ^ (N + 1) := by
              gcongr
              all_goals first
                | exact hp1 _
                | exact (hzpow _).1
                | (push_cast; linarith)
          _ = M * ((N + 1 + 1) * m ^ (N + 1)) := by ring
      calc _ ≤ |d c * (N + 1 + 1) * p c (N + 1 + 1) * z c ^ (N + 1)|
            + |b c * (N + 1 : ℕ) * p c (N + 1) * z c ^ (N + 1 + 1)| := abs_sub _ _
        _ ≤ _ := by linarith
    have hTs : 0 < T - s := sub_pos.2 hsT
    rw [eq_div_iff hTs.ne'] at hslope
    rw [← hslope, abs_mul, abs_of_pos hTs]
    nlinarith [abs_nonneg (d c * (N + 1 + 1) * p c (N + 1 + 1) * z c ^ (N + 1)
        - b c * (N + 1 : ℕ) * p c (N + 1) * z c ^ (N + 1 + 1))]
  -- the bound tends to `0`
  have hlim : Tendsto (fun N : ℕ ↦ 2 * M * (T - s) * ((N + 1 + 1) * m ^ (N + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * m ^ N + m ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_nonneg hm0])).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1)
    have h2 := (h1.comp (tendsto_add_atTop_nat 1)).const_mul (2 * M * (T - s))
    rw [mul_zero] at h2
    refine h2.congr fun N ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have h0 : |p T 0 - z s| ≤ 0 := ge_of_tendsto' hlim hbound
  rw [← charZ_self b d s T]
  linarith [abs_nonpos_iff.1 h0]

/-! ### Survival in the long run -/

/-- For `x ≥ 0`, `((1 + ENNReal.ofReal x)⁻¹).toReal = 1 / (1 + x)`. -/
private lemma toReal_inv_one_add_ofReal {x : ℝ} (hx : 0 ≤ x) :
    ((1 + ENNReal.ofReal x)⁻¹).toReal = 1 / (1 + x) := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hx, ENNReal.toReal_one, one_div]

private lemma toReal_inv_one_add_antitone {x y : ENNReal} (h : x ≤ y) :
    ((1 + y)⁻¹).toReal ≤ ((1 + x)⁻¹).toReal :=
  ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (by simp)) (ENNReal.inv_le_inv.2 (by gcongr))

private lemma continuous_toReal_inv_one_add {x : ENNReal} :
    Tendsto (fun y : ENNReal ↦ ((1 + y)⁻¹).toReal) (𝓝 x) (𝓝 ((1 + x)⁻¹).toReal) :=
  (ENNReal.tendsto_toReal (ENNReal.inv_ne_top.2 (by simp))).comp
    (tendsto_inv_iff.2 (tendsto_const_nhds.add tendsto_id))

/-- **Kendall's survival probability is the limit of `1 - α(s, t)`.** For birth and death rates
continuous on `[s, ∞)` with `d ≥ 0` there, `1 - α(s, t) → 1 / (1 + ∫_s^∞ d u * exp (ρ(s, u)) du)`
as `t → ∞` (`survivalProb b d s`, which is `0` when the integral diverges). -/
theorem tendsto_one_sub_extinctionProb (hb : ContinuousOn b (Ici s)) (hd : ContinuousOn d (Ici s))
    (hd0 : ∀ u, s ≤ u → 0 ≤ d u) :
    Tendsto (fun t ↦ 1 - extinctionProb b d s t) atTop (𝓝 (survivalProb b d s)) := by
  set F : ℝ → ENNReal := fun u ↦ ENNReal.ofReal (d u * exp (rho b d s u))
  have hmono : Monotone fun t : ℝ ↦ Ioc s t := fun _ _ h ↦ Ioc_subset_Ioc_right h
  have hU : (⋃ t : ℝ, Ioc s t) = Ioi s := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨x, h, le_rfl⟩⟩
  have hlim : Tendsto (fun t ↦ ∫⁻ u in Ioc s t, F u) atTop (𝓝 (∫⁻ u in Ioi s, F u)) := by
    have := tendsto_measure_iUnion_atTop (μ := volume.withDensity F) hmono
    rw [hU, withDensity_apply _ measurableSet_Ioi] at this
    refine this.congr fun t ↦ ?_
    simp only [Function.comp_apply]
    rw [withDensity_apply _ measurableSet_Ioc]
  refine (continuous_toReal_inv_one_add.comp hlim).congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  simp only [Function.comp_apply]
  have hint : IntegrableOn (fun u ↦ d u * exp (rho b d s u)) (Ioc s t) :=
    ((continuousOn_deathIntegrand hb hd).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hB : ENNReal.ofReal (deathIntegral b d s t) = ∫⁻ u in Ioc s t, F u := by
    rw [deathIntegral, intervalIntegral.integral_of_le ht,
      ofReal_integral_eq_lintegral_ofReal hint]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu ↦
      mul_nonneg (hd0 u hu.1.le) (exp_pos _).le)
  rw [← hB, toReal_inv_one_add_ofReal (deathIntegral_nonneg hd0 ht),
    one_sub_extinctionProb hd0 ht]

/-- **Survival of the linear birth–death process with time-varying rates.** Let the birth and
death rates `b`, `d` be continuous on `[s, ∞)`, with `d ≥ 0` there, and let `p` solve, with values
in `[0, 1]`, the forward Kolmogorov equations of the process started from one individual at time
`s` (`IsForwardSolution b d s p`). Then `1 - p t 0 → 1 / (1 + ∫_s^∞ d u * exp (ρ(s, u)) du)` as
`t → ∞`, the right side being `survivalProb b d s` (`0` when the integral diverges). -/
theorem IsForwardSolution.tendsto_one_sub {p : ℝ → ℕ → ℝ} (hp : IsForwardSolution b d s p)
    (hb : ContinuousOn b (Ici s)) (hd : ContinuousOn d (Ici s)) (hd0 : ∀ u, s ≤ u → 0 ≤ d u) :
    Tendsto (fun t ↦ 1 - p t 0) atTop (𝓝 (survivalProb b d s)) := by
  refine (tendsto_one_sub_extinctionProb hb hd hd0).congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [hp.eq_extinctionProb hb hd hd0 ht]

/-- If `d ≥ 0` on `[s, ∞)` and `u ↦ d u * exp (ρ(s, u))` is integrable on `(s, ∞)`, Kendall's
survival probability is `1 / (1 + ∫_s^∞ d u * exp (ρ(s, u)) du)` with a Bochner integral. -/
theorem survivalProb_eq_of_integrableOn (hd0 : ∀ u, s ≤ u → 0 ≤ d u)
    (hint : IntegrableOn (fun u ↦ d u * exp (rho b d s u)) (Ioi s)) :
    survivalProb b d s = 1 / (1 + ∫ u in Ioi s, d u * exp (rho b d s u)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi s)] fun u ↦ d u * exp (rho b d s u) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu ↦
      mul_nonneg (hd0 u (le_of_lt hu)) (exp_pos _).le)
  rw [survivalProb, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    toReal_inv_one_add_ofReal (integral_nonneg_of_ae hnn)]

/-- If the birth rate never exceeds a constant death rate `d₀ > 0` after `s`, the process started
at `s` dies out: `survivalProb b (fun _ ↦ d₀) s = 0`. -/
theorem survivalProb_eq_zero_of_le {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hbd : ∀ u, s ≤ u → b u ≤ d₀) : survivalProb b (fun _ ↦ d₀) s = 0 := by
  have hρ : ∀ u, s ≤ u → 0 ≤ rho b (fun _ ↦ d₀) s u := fun u hu ↦
    intervalIntegral.integral_nonneg hu fun v hv ↦ sub_nonneg.2 (hbd v hv.1)
  have hinf : ∫⁻ u in Ioi s, ENNReal.ofReal (d₀ * exp (rho b (fun _ ↦ d₀) s u)) = ⊤ := by
    refine eq_top_iff.2 ?_
    calc (⊤ : ENNReal) = ∫⁻ _ in Ioi s, ENNReal.ofReal d₀ := by
          rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (by simpa using hd₀)]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ENNReal.ofReal_le_ofReal
          (le_mul_of_one_le_right hd₀.le (one_le_exp (hρ u (le_of_lt hu))))
  simp [survivalProb, hinf]

/-- For `c > 0` and `d₀ ≥ 0`, `∫_s^∞ d₀ e^{-c (u - s)} du = d₀ / c`, as a lower integral. -/
private lemma lintegral_exp_decay {c d₀ : ℝ} (hc : 0 < c) (hd₀ : 0 ≤ d₀) (s : ℝ) :
    ∫⁻ u in Ioi s, ENNReal.ofReal (d₀ * exp (-(c * (u - s)))) = ENNReal.ofReal (d₀ / c) := by
  have he : ∀ u : ℝ, d₀ * exp (-(c * (u - s))) = d₀ * exp (c * s) * exp (-c * u) := by
    intro u
    rw [mul_assoc, ← exp_add]
    ring_nf
  have hint : IntegrableOn (fun u ↦ d₀ * exp (-(c * (u - s)))) (Ioi s) := by
    simp_rw [he]
    exact (exp_neg_integrableOn_Ioi s hc).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi s)] fun u ↦ d₀ * exp (-(c * (u - s))) :=
    Eventually.of_forall fun u ↦ mul_nonneg hd₀ (exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  simp_rw [he]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) s]
  have h1 : exp (c * s) * exp (-c * s) = 1 := by rw [← exp_add]; simp
  have : d₀ * exp (c * s) * (-exp (-c * s) / -c) = d₀ * (exp (c * s) * exp (-c * s)) / c := by
    ring
  rw [this, h1, mul_one]

/-- A squeeze: if for every small `ε > 0`, eventually `l ε ≤ f s ≤ u ε`, where `l` and `u` are
continuous at `0` with value `L`, then `f → L`. -/
private lemma tendsto_of_forall_eventually_mem {f l u : ℝ → ℝ} {L δ : ℝ} (hδ : 0 < δ)
    (hl : ContinuousAt l 0) (hu : ContinuousAt u 0) (hl0 : l 0 = L) (hu0 : u 0 = L)
    (h : ∀ ε, 0 < ε → ε < δ → ∀ᶠ s in atTop, l ε ≤ f s ∧ f s ≤ u ε) :
    Tendsto f atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a < l ε ∧ ε < δ :=
      ((hl.eventually (lt_mem_nhds (hl0 ▸ ha))).and (Iio_mem_nhds hδ)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨ε, ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
    filter_upwards [h ε h4 h3] with s hs
    linarith [hs.1]
  · intro a ha
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε < a ∧ ε < δ :=
      ((hu.eventually (gt_mem_nhds (hu0 ▸ ha))).and (Iio_mem_nhds hδ)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨ε, ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
    filter_upwards [h ε h4 h3] with s hs
    linarith [hs.2]

/-- **Survival of a late start.** Let the death rate be a constant `d₀ ≥ 0` and the birth rate
`b`, continuous on `[a, ∞)`, tend to `bLim > d₀`. Then the survival probability of the process
started at time `s` tends to `1 - d₀ / bLim` as `s → ∞`: the survival probability with the
constant rates `bLim`, `d₀` (`survivalProb_const`). -/
theorem tendsto_survivalProb_atTop {a d₀ bLim : ℝ} (hd₀ : 0 ≤ d₀) (hlt : d₀ < bLim)
    (hb : ContinuousOn b (Ici a)) (hlim : Tendsto b atTop (𝓝 bLim)) :
    Tendsto (survivalProb b (fun _ ↦ d₀)) atTop (𝓝 (1 - d₀ / bLim)) := by
  have hbLim : 0 < bLim := hd₀.trans_lt hlt
  refine tendsto_of_forall_eventually_mem (δ := (bLim - d₀) / 2) (by linarith)
    (l := fun ε ↦ (bLim - d₀ - ε) / (bLim - ε)) (u := fun ε ↦ (bLim - d₀ + ε) / (bLim + ε))
    (by fun_prop (disch := simp; linarith)) (by fun_prop (disch := simp; linarith))
    (by field_simp; ring) (by field_simp; ring) fun ε hε hεδ ↦ ?_
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 ((hlim.eventually
    (Icc_mem_nhds (by linarith : bLim - ε < bLim) (by linarith : bLim < bLim + ε))))
  filter_upwards [eventually_ge_atTop (max a s₁)] with s hs
  have has : a ≤ s := (le_max_left _ _).trans hs
  have hs₁s : s₁ ≤ s := (le_max_right _ _).trans hs
  -- bounds on the exponent
  have hρ : ∀ u, s ≤ u → -((bLim - d₀ + ε) * (u - s)) ≤ rho b (fun _ ↦ d₀) s u ∧
      rho b (fun _ ↦ d₀) s u ≤ -((bLim - d₀ - ε) * (u - s)) := by
    intro u hu
    have hbI : IntervalIntegrable (fun v ↦ d₀ - b v) volume s u :=
      ((continuousOn_const.sub hb).mono
        (Icc_subset_Ici_iff hu |>.2 has)).intervalIntegrable_of_Icc hu
    have hbv : ∀ v ∈ Icc s u, b v ∈ Icc (bLim - ε) (bLim + ε) := fun v hv ↦ hs₁ v (hs₁s.trans hv.1)
    constructor
    · have := intervalIntegral.integral_mono_on hu intervalIntegrable_const hbI
        (f := fun _ ↦ d₀ - (bLim + ε)) fun v hv ↦ by linarith [(hbv v hv).2]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      simp only [rho]
      linarith
    · have := intervalIntegral.integral_mono_on hu hbI intervalIntegrable_const
        (g := fun _ ↦ d₀ - (bLim - ε)) fun v hv ↦ by linarith [(hbv v hv).1]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      simp only [rho]
      linarith
  have hlow : ENNReal.ofReal (d₀ / (bLim - d₀ + ε))
      ≤ ∫⁻ u in Ioi s, ENNReal.ofReal (d₀ * exp (rho b (fun _ ↦ d₀) s u)) := by
    rw [← lintegral_exp_decay (by linarith) hd₀ s]
    exact setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (hρ u (le_of_lt hu)).1) hd₀)
  have hup : ∫⁻ u in Ioi s, ENNReal.ofReal (d₀ * exp (rho b (fun _ ↦ d₀) s u))
      ≤ ENNReal.ofReal (d₀ / (bLim - d₀ - ε)) := by
    rw [← lintegral_exp_decay (by linarith) hd₀ s]
    exact setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (hρ u (le_of_lt hu)).2) hd₀)
  have h1 := toReal_inv_one_add_antitone hup
  have h2 := toReal_inv_one_add_antitone hlow
  rw [toReal_inv_one_add_ofReal (div_nonneg hd₀ (by linarith))] at h1 h2
  have h3 : bLim - d₀ - ε ≠ 0 := by linarith
  have h4 : bLim - ε ≠ 0 := by linarith
  have h5 : bLim - d₀ + ε ≠ 0 := by linarith
  have h6 : bLim + ε ≠ 0 := by linarith
  constructor
  · have e : 1 + d₀ / (bLim - d₀ - ε) = (bLim - ε) / (bLim - d₀ - ε) := by
      field_simp
      ring
    calc (bLim - d₀ - ε) / (bLim - ε) = 1 / (1 + d₀ / (bLim - d₀ - ε)) := by
          rw [e, one_div_div]
      _ ≤ _ := h1
  · have e : 1 + d₀ / (bLim - d₀ + ε) = (bLim + ε) / (bLim - d₀ + ε) := by
      field_simp
      ring
    calc survivalProb b (fun _ ↦ d₀) s ≤ 1 / (1 + d₀ / (bLim - d₀ + ε)) := h2
      _ = (bLim - d₀ + ε) / (bLim + ε) := by rw [e, one_div_div]

/-! ### Constant rates -/

private lemma rho_const (b d s u : ℝ) : rho (fun _ ↦ b) (fun _ ↦ d) s u = (d - b) * (u - s) := by
  simp [rho, intervalIntegral.integral_const]
  ring

/-- `∫_s^t k e^{(d - b)(u - s)} du = k (e^{(d - b)(t - s)} - 1) / (d - b)` for `b ≠ d`. -/
private lemma integral_const_mul_exp (b d k s t : ℝ) (hbd : b ≠ d) :
    ∫ u in s..t, k * exp ((d - b) * (u - s)) = k * (exp ((d - b) * (t - s)) - 1) / (d - b) := by
  have hdb : d - b ≠ 0 := sub_ne_zero.2 hbd.symm
  have hderiv : ∀ x ∈ uIcc s t, HasDerivAt (fun u ↦ k * exp ((d - b) * (u - s)) / (d - b))
      (k * exp ((d - b) * (x - s))) x := by
    intro x _
    have := ((((hasDerivAt_id' x).sub_const s).const_mul (d - b)).exp.const_mul k).div_const
      (d - b)
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u ↦ k * exp ((d - b) * (u - s))).intervalIntegrable s t)]
  simp only [sub_self, mul_zero, exp_zero]
  ring

/-- For `b, d, τ ≥ 0` with `b ≠ d`, write `E = e^{(b - d) τ}` and `E' = e^{(d - b) τ}`. Then
`k (E' - 1) / (d - b) / (1 + d (E' - 1) / (d - b)) = k (E - 1) / (b E - d)`. -/
private lemma const_ratio {b d k τ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hbd : b ≠ d) :
    k * (exp ((d - b) * τ) - 1) / (d - b) / (1 + d * (exp ((d - b) * τ) - 1) / (d - b))
      = k * (exp ((b - d) * τ) - 1) / (b * exp ((b - d) * τ) - d) := by
  set E := exp ((b - d) * τ)
  set E' := exp ((d - b) * τ)
  have hEE : E * E' = 1 := by rw [← exp_add]; ring_nf; simp
  have hdb : d - b ≠ 0 := sub_ne_zero.2 (Ne.symm hbd)
  have hden : b * E - d ≠ 0 := by
    rcases lt_or_gt_of_ne hbd with h | h
    · have : E ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ)
      nlinarith
    · have : 1 ≤ E := one_le_exp (mul_nonneg (by linarith) hτ)
      nlinarith
  have hden' : d * E' - b ≠ 0 := by
    rcases lt_or_gt_of_ne hbd with h | h
    · have : 1 ≤ E' := one_le_exp (mul_nonneg (by linarith) hτ)
      nlinarith
    · have : E' ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ)
      nlinarith
  have h1 : 1 + d * (E' - 1) / (d - b) = (d * E' - b) / (d - b) := by
    field_simp
    ring
  rw [h1, div_div_div_cancel_right₀ hdb, div_eq_div_iff hden' hden]
  linear_combination k * (b - d) * hEE

/-- **Constant rates.** With constant birth and death rates `b, d ≥ 0`, Kendall's law of the
process started at time `s` is, at time `t ≥ s`, the law `LinearBirthDeath.prob b d (t - s)` of
the linear birth–death process with these rates at time `t - s`. -/
theorem prob_const {b d s t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : s ≤ t) (n : ℕ) :
    prob (fun _ ↦ b) (fun _ ↦ d) s t n = LinearBirthDeath.prob b d (t - s) n := by
  have hτ : 0 ≤ t - s := sub_nonneg.2 ht
  have hα : extinctionProb (fun _ ↦ b) (fun _ ↦ d) s t
      = LinearBirthDeath.extinctionProb b d (t - s) := by
    simp only [extinctionProb, deathIntegral, rho_const, LinearBirthDeath.extinctionProb]
    split_ifs with hbd
    · subst hbd
      simp [intervalIntegral.integral_const, mul_comm]
    · rw [integral_const_mul_exp b d d s t hbd, const_ratio hb hd hτ hbd]
  have hβ : geomRatio (fun _ ↦ b) (fun _ ↦ d) s t = LinearBirthDeath.geomRatio b d (t - s) := by
    simp only [geomRatio, birthIntegral, deathIntegral, rho_const, LinearBirthDeath.geomRatio]
    split_ifs with hbd
    · subst hbd
      simp [intervalIntegral.integral_const, mul_comm]
    · rw [integral_const_mul_exp b d b s t hbd, integral_const_mul_exp b d d s t hbd,
        const_ratio hb hd hτ hbd]
  rcases n with _ | n
  · exact hα
  · simp only [prob, LinearBirthDeath.prob, hα, hβ]

/-- **Constant rates, survival.** With constant rates `0 ≤ d < b`, the survival probability is
`1 - d / b` whatever the starting time, as for the linear birth–death process with constant
rates (`LinearBirthDeath.tendsto_extinctionProb_of_lt`). -/
theorem survivalProb_const {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (s : ℝ) :
    survivalProb (fun _ ↦ b) (fun _ ↦ d) s = 1 - d / b := by
  have hb : 0 ≤ b := hd.trans hdb.le
  have h1 := tendsto_one_sub_extinctionProb (b := fun _ ↦ b) (d := fun _ ↦ d) (s := s)
    continuousOn_const continuousOn_const fun _ _ ↦ hd
  have h2 : Tendsto (fun t ↦ 1 - LinearBirthDeath.extinctionProb b d (t - s)) atTop
      (𝓝 (1 - d / b)) :=
    tendsto_const_nhds.sub ((LinearBirthDeath.tendsto_extinctionProb_of_lt hd hdb).comp
      ((tendsto_atTop_add_const_right _ (-s) tendsto_id).congr fun t ↦ by simp [sub_eq_add_neg]))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop s] with t ht
  have := prob_const hb hd ht 0
  simp only [prob, LinearBirthDeath.prob] at this
  rw [this]

end MathlibExt.Probability.InhomogeneousLinearBirthDeath
