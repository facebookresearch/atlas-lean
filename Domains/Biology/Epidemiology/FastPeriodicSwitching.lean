/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.ODE.ControlAffineAveraging
public import MathlibExt.Analysis.ODE.PWMPrimitiveBound
import Domains.Biology.Epidemiology.ICUConstrainedSIR
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Floor

/-!
# Fast periodic switching of SIR transmission

The SIR model with recovery rate `α`, contact rate `σ` and population size `N` is the
control-affine system of `MathlibExt.Analysis.ODE.ControlAffineAveraging` on
`EuclideanSpace ℝ (Fin 3)`, with state `(S, I, R)`, drift `f₀(S, I, R) = (0, -α I, α I)`
(`sirDrift`) and one input field `f₁(S, I, R) = (-σ S I / N, σ S I / N, 0)`
(`sirTransmission`) multiplied by a modulation `β₁(t)`. Its reproduction number under a constant
modulation `β` is `R₀ = β σ / α` (`reproductionNumber`). A lockdown policy that alternates `X`
open days at modulation `βp` with `Y` lockdown days at `βm` is `fpspModulation X Y βp βm`, a
pulse-width signal of period `X + Y` and duty cycle `DC = X / (X + Y)`.

## Main results

* `isSolution_of_sir`: a solution of the Kermack–McKendrick system with transmission rate `β σ`
  and removal rate `α` solves the control-affine system with constant modulation `β`.
* `isPositivelyInvariant_sirSimplex`: for `α ≥ 0`, `σ ≥ 0` and `N > 0`, the simplex
  `S, I, R ≥ 0`, `S + I + R = N` (`sirSimplex`) is positively invariant for every admissible
  modulation.
* `exists_sir_averaging_bound`: the averaging estimate `exists_averaging_bound` for the SIR model
  on `sirSimplex N`.
* `periodMean_fpspModulation`: the mean modulation of the lockdown policy is
  `DC βp + (1 - DC) βm`, and its reproduction number is `DC R₀(βp) + (1 - DC) R₀(βm)`.
* `exists_norm_sub_le_mul_period_fpsp`: for a fixed `X`-open, `Y`-lockdown policy and equal
  initial states, the switched and mean-modulation solutions differ by at most `α₂(t) (X + Y)`.
* `tendstoUniformlyOn_fpsp`: at a fixed duty cycle, as the period tends to zero, the switched SIR
  epidemic converges uniformly on every `[0, τ]` to the SIR epidemic with the mean modulation.

The suppression of an epidemic with `R₀(βp) > 1` by fast switching with
`DC R₀(βp) + (1 - DC) R₀(βm) < 1`, the outbreak threshold and the peak prevalence are not stated
here.

## References

* M. Bin, P. Y. K. Cheung, E. Crisostomi, P. Ferraro, H. Lhachemi, R. Murray-Smith, C. Myant,
  T. Parisini, R. Shorten, S. Stein and L. Stone, *Post-lockdown abatement of COVID-19 by fast
  periodic switching*, PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604:
  Results, sections "(i) The fast periodic switching policy (FPSP)" and "(ii) Theoretical
  underpinnings of FPSP", Eqs. (1)–(4); Methods, "Mathematical results", Theorem 1, Comment A.
* L. Freddi and D. Goreac, *Infinite horizon optimal control of a SIR epidemic under an ICU
  constraint*, arXiv:2306.10513, Theorem 2.1 (positivity of controlled SIR trajectories, reused
  through `Domains.Biology.Epidemiology.ICUConstrainedSIR`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.ODE.ControlAffineAveraging MathlibExt.Analysis.ODE.PWMPrimitiveBound

namespace Domains.Biology.Epidemiology.FastPeriodicSwitching

/-- **SIR recovery drift.** `sirDrift α x = (0, -α I, α I)` for `x = (S, I, R)`, that is
`I = x 1`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Results, Eq. (2) (`f₀`). -/
noncomputable def sirDrift (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, -(α * x 1), α * x 1]

/-- **SIR transmission field.** `sirTransmission σ N x = (-σ S I / N, σ S I / N, 0)` for
`x = (S, I, R)`. For `N = 0`, Lean's convention `a / 0 = 0` makes it `0`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Results, Eq. (2) (`f₁`). -/
noncomputable def sirTransmission (σ N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[-(σ * x 0 * x 1 / N), σ * x 0 * x 1 / N, 0]

/-- **Reproduction number of the SIR model.** `reproductionNumber β σ α = β σ / α`, for the
constant modulation `β`, contact rate `σ` and recovery rate `α`. For `α = 0`, Lean's convention
`a / 0 = 0` makes it `0`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", the paragraph before Comment B. -/
noncomputable def reproductionNumber (β σ α : ℝ) : ℝ := β * σ / α

/-- **SIR simplex.** `sirSimplex N` is the set of `x = (S, I, R)` with `S ≥ 0`, `I ≥ 0`,
`R ≥ 0` and `S + I + R = N`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Results, the text after Eq. (2) (`S, I, R ∈ [0, N]` in a population of `N` individuals). -/
def sirSimplex (N : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = N}

/-- **Lockdown switching policy.** `fpspModulation X Y βp βm t = βm + (βp - βm) * s t`, where
`s = pwmSignal (X + Y) (fun _ => X / (X + Y))`. By the definition of `pwmSignal`, for
`X + Y > 0` the signal `s` is `1` on `[k (X + Y), k (X + Y) + X)` and `0` on
`[k (X + Y) + X, (k + 1) (X + Y))` for every integer `k`: `X` open days at `βp`, then `Y`
lockdown days at `βm`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Results, Eq. (3), with period `T = X + Y` and duty cycle `DC = X / T`. -/
noncomputable def fpspModulation (X Y βp βm : ℝ) (t : ℝ) : ℝ :=
  βm + (βp - βm) * pwmSignal (X + Y) (fun _ => X / (X + Y)) t

private theorem hasDerivAt_vec3 {S I R : ℝ → ℝ} {S' I' R' t : ℝ} (hS : HasDerivAt S S' t)
    (hI : HasDerivAt I I' t) (hR : HasDerivAt R R' t) :
    HasDerivAt (fun t => !₂[S t, I t, R t]) !₂[S', I', R'] t := by
  have h : HasDerivAt (fun t => ![S t, I t, R t]) ![S', I', R'] t := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · simpa using hS
    · simpa using hI
    · simpa using hR
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

private theorem contDiff_coord (j : Fin 3) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) => x j) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

private theorem contDiff_sirDrift (α : ℝ) : ContDiff ℝ 1 (sirDrift α) := by
  refine (contDiff_piLp 2).2 fun j => ?_
  fin_cases j
  · simpa [sirDrift] using contDiff_const
  · simpa [sirDrift] using ((contDiff_coord 1).const_smul α).neg
  · simpa [sirDrift] using (contDiff_coord 1).const_smul α

private theorem contDiff_sirTransmission (σ N : ℝ) : ContDiff ℝ 1 (sirTransmission σ N) := by
  have h : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) => σ * x 0 * x 1 / N) :=
    ((contDiff_const.mul (contDiff_coord 0)).mul (contDiff_coord 1)).div_const N
  refine (contDiff_piLp 2).2 fun j => ?_
  fin_cases j
  · simpa [sirTransmission] using h.neg
  · simpa [sirTransmission] using h
  · simpa [sirTransmission] using contDiff_const

private theorem intervalIntegrable_sirField {α σ N : ℝ} {lo hi : Fin 1 → ℝ}
    {β : Fin 1 → ℝ → ℝ} (hβ : IsAdmissible lo hi β) {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsSolution (sirDrift α) (fun _ => sirTransmission σ N) β x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s))
      volume 0 t := by
  have hxc : ContinuousOn x (uIcc 0 t) := by
    rw [uIcc_of_le ht]; exact hx.continuousOn.mono Icc_subset_Ici_self
  have hb : IntervalIntegrable (β 0) volume 0 t := by
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := max |lo 0| |hi 0|) measure_Ioc_lt_top.ne
      (hβ 0).1.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs ((hβ 0).2 s).1 ((hβ 0).2 s).2
  have h1 : IntervalIntegrable (fun s => sirDrift α (x s)) volume 0 t :=
    ((contDiff_sirDrift α).continuous.comp_continuousOn hxc).intervalIntegrable
  have h2 : IntervalIntegrable (fun s => β 0 s • sirTransmission σ N (x s)) volume 0 t :=
    hb.smul_continuousOn ((contDiff_sirTransmission σ N).continuous.comp_continuousOn hxc)
  simpa [field] using h1.add h2

private theorem clm_apply_eq {α σ N : ℝ} {lo hi : Fin 1 → ℝ} {β : Fin 1 → ℝ → ℝ}
    (hβ : IsAdmissible lo hi β) {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsSolution (sirDrift α) (fun _ => sirTransmission σ N) β x₀ x)
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) :
    L (x t) = L x₀ + ∫ s in (0 : ℝ)..t,
      L (field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s)) := by
  rw [hx.integral_eq t ht, map_add,
    L.intervalIntegral_comp_comm (intervalIntegrable_sirField hβ hx ht)]

/-- **The SIR simplex is invariant for every admissible modulation.** Let `α ≥ 0`, `σ ≥ 0`
and `N > 0`, and let `lo`, `hi` be any bounds. Every solution of the SIR system with drift
`sirDrift α`, input field `sirTransmission σ N` and a modulation admissible for `lo`, `hi`
that starts in `sirSimplex N` stays in `sirSimplex N` at all times `t ≥ 0`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Results, the text after Eq. (2), and Methods, Theorem 1 (the set `K`); the positivity of `S`
and `I` is Freddi and Goreac, arXiv:2306.10513, Theorem 2.1. -/
theorem isPositivelyInvariant_sirSimplex {α σ N : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hN : 0 < N)
    {lo hi : Fin 1 → ℝ} :
    IsPositivelyInvariant (sirDrift α) (fun _ => sirTransmission σ N) lo hi (sirSimplex N) := by
  intro β hβ x₀ hx₀ x hx t ht
  obtain ⟨hS0, hI0, hR0, hsum0⟩ := hx₀
  set b := β 0 with hb_def
  have hbm : Measurable b := (hβ 0).1
  have hbmem : ∀ s, b s ∈ Icc (lo 0) (hi 0) := (hβ 0).2
  have hcoord : ∀ (j : Fin 3) (u : ℝ), 0 ≤ u → x u j = x₀ j + ∫ s in (0 : ℝ)..u,
      (field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s)) j := fun j u hu =>
    clm_apply_eq hβ hx (EuclideanSpace.proj j) hu
  have hfield : ∀ s, (field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s)) 0 =
        -(b s * (σ * x s 0 * x s 1 / N)) ∧
      (field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s)) 1 =
        -(α * x s 1) + b s * (σ * x s 0 * x s 1 / N) ∧
      (field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s)) 2 = α * x s 1 := by
    intro s
    simp [field, sirDrift, sirTransmission, hb_def]
  have hf0 : ∀ s, (field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s)) 0 =
      -(b s * (σ * x s 0 * x s 1 / N)) := fun s => (hfield s).1
  have hf1 : ∀ s, (field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s)) 1 =
      -(α * x s 1) + b s * (σ * x s 0 * x s 1 / N) := fun s => (hfield s).2.1
  have hf2 : ∀ s, (field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s)) 2 =
      α * x s 1 := fun s => (hfield s).2.2
  have hx0 : ∀ j, x 0 j = x₀ j := fun j => by
    rw [hcoord j 0 le_rfl, intervalIntegral.integral_same, add_zero]
  set u : ℝ → ℝ := fun τ => σ * (hi 0 - b τ) with hu_def
  have hu : ICUConstrainedSIR.IsAdmissible (σ * (hi 0 - lo 0)) u :=
    ⟨(measurable_const.sub hbm).const_mul σ, fun τ => mul_nonneg hσ (sub_nonneg.2 (hbmem τ).2),
      fun τ => mul_le_mul_of_nonneg_left (by linarith [(hbmem τ).1]) hσ⟩
  have hNne : N ≠ 0 := hN.ne'
  have hcont : ∀ j : Fin 3, ContinuousOn (fun τ => x τ j / N) (Ici 0) := fun j =>
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
      hx.continuousOn).div_const N
  have hsol : ICUConstrainedSIR.IsSolution (σ * hi 0) α u (fun τ => x τ 0 / N)
      (fun τ => x τ 1 / N) := by
    refine ⟨hcont 0, hcont 1, fun t ht => ?_, fun t ht => ?_⟩
    · have e1 : ∀ τ, (σ * hi 0 - u τ) * (x τ 0 / N) * (x τ 1 / N) =
          b τ * (σ * x τ 0 * x τ 1 / N) / N := fun τ => by
        simp only [hu_def]; field_simp; ring
      simp only [e1, intervalIntegral.integral_div, hcoord 0 t ht, hf0,
        intervalIntegral.integral_neg, hx0]
      ring
    · have e2 : ∀ τ, (σ * hi 0 - u τ) * (x τ 0 / N) * (x τ 1 / N) - α * (x τ 1 / N) =
          (-(α * x τ 1) + b τ * (σ * x τ 0 * x τ 1 / N)) / N := fun τ => by
        simp only [hu_def]; field_simp; ring
      simp only [e2, intervalIntegral.integral_div, hcoord 1 t ht, hf1, hx0]
      ring
  have hInn : ∀ τ, 0 ≤ τ → 0 ≤ x τ 1 := fun τ hτ => by
    have h := ICUConstrainedSIR.IsSolution.i_nonneg hu hsol
      (by simp only [hx0]; exact div_nonneg hI0 hN.le) hτ
    exact (div_nonneg_iff.1 h).resolve_right (fun h' => absurd h'.2 (not_le.2 hN)) |>.1
  have hSnn : 0 ≤ x t 0 := by
    have h := ICUConstrainedSIR.IsSolution.s_eq_mul_exp hu hsol ht
    have h' : 0 ≤ x t 0 / N := by
      rw [h]; exact mul_nonneg (by simp only [hx0]; exact div_nonneg hS0 hN.le) (Real.exp_pos _).le
    exact (div_nonneg_iff.1 h').resolve_right (fun h'' => absurd h''.2 (not_le.2 hN)) |>.1
  have hRnn : 0 ≤ x t 2 := by
    rw [hcoord 2 t ht]
    simp only [hf2]
    exact add_nonneg hR0 (intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg hα (hInn s hs.1))
  have hp : ∀ (j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = v j := fun j v => rfl
  have hsum : x t 0 + x t 1 + x t 2 = N := by
    have h := clm_apply_eq hβ hx (EuclideanSpace.proj 0 + EuclideanSpace.proj 1 +
      EuclideanSpace.proj 2) ht
    have hz : ∀ s, (EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (field (sirDrift α) (fun _ => sirTransmission σ N) β s (x s)) = 0 := fun s => by
      simp only [add_apply, hp, hf0, hf1, hf2]
      ring
    simp only [hz, intervalIntegral.integral_zero, add_zero, add_apply,
      hp] at h
    linarith
  exact ⟨hSnn, hInn t ht, hRnn, hsum⟩

private theorem isCompact_sirSimplex (N : ℝ) : IsCompact (sirSimplex N) := by
  have hp : ∀ j : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) => x j) := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact ((isClosed_le continuous_const (hp 0)).inter ((isClosed_le continuous_const (hp 1)).inter
      ((isClosed_le continuous_const (hp 2)).inter
        (isClosed_eq (((hp 0).add (hp 1)).add (hp 2)) continuous_const))))
  · refine isBounded_iff_forall_norm_le.2 ⟨|N|, fun x hx => ?_⟩
    obtain ⟨h0, h1, h2, hs⟩ := hx
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨abs_nonneg _, ?_⟩
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [← hs]
    nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]

/-- **Kermack–McKendrick solutions solve the switched model at constant modulation.** If
`(S, I, R)` solves the Kermack–McKendrick system with transmission rate `β σ`, removal rate `α`
and population size `N` for `t ≥ 0`, then `t ↦ (S t, I t, R t)` solves the control-affine
system with drift `sirDrift α`, input field `sirTransmission σ N` and constant modulation `β`,
started at `(S 0, I 0, R 0)`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Results, Eq. (2) (the SIR model in the form of Eq. (1) with `n = 3`, `m = 1`). -/
theorem isSolution_of_sir {β σ α N : ℝ} {S I R : ℝ → ℝ}
    (h : MathlibExt.Biology.Epidemiology.SIR.IsSolution (β * σ) α N S I R) :
    IsSolution (sirDrift α) (fun _ : Fin 1 => sirTransmission σ N) (fun _ _ => β)
      !₂[S 0, I 0, R 0] (fun t => !₂[S t, I t, R t]) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => !₂[S t, I t, R t])
      (field (sirDrift α) (fun _ : Fin 1 => sirTransmission σ N) (fun _ _ => β) t
        !₂[S t, I t, R t]) t := by
    intro t ht
    have := hasDerivAt_vec3 (h.hasDerivAt_susceptible t ht) (h.hasDerivAt_infected t ht)
      (h.hasDerivAt_removed t ht)
    convert this using 1
    ext j
    fin_cases j <;> simp [field, sirDrift, sirTransmission] <;> ring
  have hc : ContinuousOn (fun t => !₂[S t, I t, R t]) (Ici 0) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  refine ⟨hc, fun t ht => ?_⟩
  have hxc := hc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
  have hfc : ContinuousOn (fun u => field (sirDrift α) (fun _ : Fin 1 => sirTransmission σ N)
      (fun _ _ => β) u !₂[S u, I u, R u]) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    simp only [field, Finset.univ_unique, Finset.sum_singleton]
    exact ((contDiff_sirDrift α).continuous.comp_continuousOn hxc).add
      (((contDiff_sirTransmission σ N).continuous.comp_continuousOn hxc).const_smul β)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hd u (by
    rw [uIcc_of_le ht] at hu; exact hu.1)) hfc.intervalIntegrable]
  abel

/-- **Averaging estimate for the switched SIR model.** Let `α ≥ 0`, `σ ≥ 0` and `N > 0`, and
let `lo`, `hi` be any bounds. There are `α₁ α₂ α₃ : ℝ → ℝ`, each strictly increasing and
nonnegative on `[0, ∞)`, such that for all `x₀, y₀ ∈ sirSimplex N`, a period `T 0 > 0`, a
modulation `β 0` admissible for `lo`, `hi` and `T 0`-periodic, a constant
`βstar 0 ∈ [lo 0, hi 0]`, every solution `x` with modulation `β` from `x₀`, every solution `y`
with the constant modulation `βstar` from `y₀` (drift `sirDrift α`, input field
`sirTransmission σ N`), every `t ≥ 0` and every `s ∈ [0, t]`,
`‖x s - y s‖ ≤ α₁ t * ‖x₀ - y₀‖ + α₂ t * P + α₃ t * A`, with `P = ⨆ i, T i` and
`A = ⨆ i, |periodMean (T i) (β i) - βstar i|`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", Theorem 1 and Eq. (11), for the SIR model of Eq. (2). -/
theorem exists_sir_averaging_bound {α σ N : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hN : 0 < N)
    (lo hi : Fin 1 → ℝ) :
    ∃ α₁ α₂ α₃ : ℝ → ℝ, (StrictMonoOn α₁ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₁ t) ∧
      (StrictMonoOn α₂ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₂ t) ∧
      (StrictMonoOn α₃ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₃ t) ∧
      ∀ x₀ ∈ sirSimplex N, ∀ y₀ ∈ sirSimplex N, ∀ (T : Fin 1 → ℝ) (β : Fin 1 → ℝ → ℝ)
        (βstar : Fin 1 → ℝ), (∀ i, 0 < T i) → IsAdmissible lo hi β →
        (∀ i, Function.Periodic (β i) (T i)) → (∀ i, βstar i ∈ Icc (lo i) (hi i)) →
        ∀ x y, IsSolution (sirDrift α) (fun _ => sirTransmission σ N) β x₀ x →
        IsSolution (sirDrift α) (fun _ => sirTransmission σ N) (fun i _ => βstar i) y₀ y →
        ∀ t, 0 ≤ t → ∀ s ∈ Icc 0 t,
        ‖x s - y s‖ ≤ α₁ t * ‖x₀ - y₀‖ + α₂ t * (⨆ i, T i) +
          α₃ t * ⨆ i, |periodMean (T i) (β i) - βstar i| :=
  exists_averaging_bound (contDiff_sirDrift α) (fun _ => contDiff_sirTransmission σ N)
    (isCompact_sirSimplex N) (isPositivelyInvariant_sirSimplex hα hσ hN)

private theorem pwmSignal_const_mem_Icc (ε c t : ℝ) : pwmSignal ε (fun _ => c) t ∈ Icc 0 1 := by
  unfold pwmSignal
  split_ifs <;> simp

private theorem measurable_pwmSignal_const (ε c : ℝ) :
    Measurable (pwmSignal ε (fun _ => c)) := by
  have hfl : Measurable (fun t : ℝ => ((⌊t / ε⌋ : ℤ) : ℝ)) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.div_const ε))
  unfold pwmSignal
  exact Measurable.ite (measurableSet_lt (measurable_id.sub (hfl.mul_const ε)) measurable_const)
    measurable_const measurable_const

private theorem pwmSignal_const_periodic {ε c : ℝ} (hε : 0 < ε) :
    Function.Periodic (pwmSignal ε (fun _ => c)) ε := by
  intro t
  have h : ⌊(t + ε) / ε⌋ = ⌊t / ε⌋ + 1 := by
    rw [show (t + ε) / ε = t / ε + 1 by field_simp, Int.floor_add_one]
  have h2 : t + ε - ((⌊t / ε⌋ : ℝ) + 1) * ε = t - (⌊t / ε⌋ : ℝ) * ε := by ring
  simp only [pwmSignal, h, Int.cast_add, Int.cast_one, h2]

private theorem fpsp_admissible {X Y βp βm : ℝ} (hβ : βm ≤ βp) :
    IsAdmissible (fun _ : Fin 1 => βm) (fun _ => βp) (fun _ => fpspModulation X Y βp βm) :=
  fun _ => ⟨measurable_const.add (measurable_const.mul (measurable_pwmSignal_const _ _)),
    fun t => by
      have h := pwmSignal_const_mem_Icc (X + Y) (X / (X + Y)) t
      simp only [fpspModulation]
      constructor <;> nlinarith [h.1, h.2]⟩

/-- **Averaged modulation and reproduction number of a lockdown policy.** Let `X ≥ 0`,
`Y ≥ 0` and `X + Y > 0`, and let `DC = X / (X + Y)`. The mean of `fpspModulation X Y βp βm`
over one period `X + Y` is `DC βp + (1 - DC) βm`, and the reproduction number of that mean,
`reproductionNumber (periodMean (X + Y) (fpspModulation X Y βp βm)) σ α`, equals
`DC * reproductionNumber βp σ α + (1 - DC) * reproductionNumber βm σ α`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Results, the average mode `βᵢ* = DC βᵢ⁺ + (1 - DC) βᵢ⁻` after Eq. (3), and section "(i) The
fast periodic switching policy (FPSP)" (the weighted average `R₀*`). -/
theorem periodMean_fpspModulation {X Y βp βm σ α : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : 0 < X + Y) :
    periodMean (X + Y) (fpspModulation X Y βp βm) =
        X / (X + Y) * βp + (1 - X / (X + Y)) * βm ∧
      reproductionNumber (periodMean (X + Y) (fpspModulation X Y βp βm)) σ α =
        X / (X + Y) * reproductionNumber βp σ α +
          (1 - X / (X + Y)) * reproductionNumber βm σ α := by
  have hd : X / (X + Y) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hX hXY.le, (div_le_one hXY).2 (by linarith)⟩
  have hcyc := integral_pwmSignal_cycle (X + Y) (fun _ => X / (X + Y)) 0 hXY hd
  simp only [Int.cast_zero, zero_mul, zero_add, one_mul] at hcyc
  have hmean : periodMean (X + Y) (fpspModulation X Y βp βm) =
      X / (X + Y) * βp + (1 - X / (X + Y)) * βm := by
    unfold periodMean fpspModulation
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegrable_pwmSignal _ _ _ _).const_mul _), intervalIntegral.integral_const_mul,
      hcyc, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  refine ⟨hmean, ?_⟩
  rw [hmean]
  unfold reproductionNumber
  ring

/-- **Linear averaging bound for the fast periodic switching policy.** Let `α ≥ 0`, `σ ≥ 0`,
`N > 0` and `βm ≤ βp`. There is a function `α₂ : ℝ → ℝ`, strictly increasing and nonnegative on
`[0, ∞)`, with the following property. For every `X ≥ 0`, `Y ≥ 0` with `X + Y > 0`, every
`x₀ ∈ sirSimplex N`, every solution `x` of the system with drift `sirDrift α`, input field
`sirTransmission σ N` and modulation `fpspModulation X Y βp βm` from `x₀`, and every solution `y`
of the same system with the constant mean modulation
`X / (X + Y) * βp + (1 - X / (X + Y)) * βm` from the same `x₀`, satisfy
`‖x s - y s‖ ≤ α₂ t * (X + Y)` for every `t ≥ 0` and `s ∈ [0, t]`.

Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Results, Eq. (5), and Methods, "Mathematical results", Theorem 1 and Comment A1, specialized to
the policy of Eq. (3). -/
theorem exists_norm_sub_le_mul_period_fpsp {α σ N βp βm : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σ)
    (hN : 0 < N) (hβ : βm ≤ βp) :
    ∃ α₂ : ℝ → ℝ, (StrictMonoOn α₂ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₂ t) ∧
      ∀ X Y, 0 ≤ X → 0 ≤ Y → 0 < X + Y →
      ∀ x₀ ∈ sirSimplex N, ∀ x y,
      IsSolution (sirDrift α) (fun _ : Fin 1 => sirTransmission σ N)
        (fun _ => fpspModulation X Y βp βm) x₀ x →
      IsSolution (sirDrift α) (fun _ : Fin 1 => sirTransmission σ N)
        (fun _ _ => X / (X + Y) * βp + (1 - X / (X + Y)) * βm) x₀ y →
      ∀ t, 0 ≤ t → ∀ s ∈ Icc 0 t, ‖x s - y s‖ ≤ α₂ t * (X + Y) := by
  obtain ⟨α₂, hα₂, hbound⟩ := exists_norm_sub_le_mul_iSup_period
    (ι := Fin 1) (f₀ := sirDrift α) (f := fun _ => sirTransmission σ N)
    (lo := fun _ => βm) (hi := fun _ => βp) (K := sirSimplex N)
    (contDiff_sirDrift α) (fun _ => contDiff_sirTransmission σ N) (isCompact_sirSimplex N)
    (isPositivelyInvariant_sirSimplex hα hσ hN)
  refine ⟨α₂, hα₂, fun X Y hX hY hXY x₀ hx₀ x y hx hy t ht s hs => ?_⟩
  have hper : Function.Periodic (fpspModulation X Y βp βm) (X + Y) := by
    intro u
    simp only [fpspModulation]
    rw [pwmSignal_const_periodic (c := X / (X + Y)) hXY u]
  have hmean : periodMean (X + Y) (fpspModulation X Y βp βm) =
      X / (X + Y) * βp + (1 - X / (X + Y)) * βm :=
    (periodMean_fpspModulation (βp := βp) (βm := βm) (σ := σ) (α := α) hX hY hXY).1
  have h := hbound x₀ hx₀ (fun _ : Fin 1 => X + Y)
    (fun _ => fpspModulation X Y βp βm)
    (fun _ => X / (X + Y) * βp + (1 - X / (X + Y)) * βm) (fun _ => hXY)
    (fpsp_admissible hβ) (fun _ => hper) (fun _ => hmean) x y hx hy t ht s hs
  simpa using h

/-- **Fast switching converges to the averaged SIR epidemic.** Let `α ≥ 0`, `σ ≥ 0`, `N > 0`,
`DC ∈ [0, 1]` and `βm ≤ βp`. For `k` in a type with a filter `l`, let `T k > 0` with `T k`
tending to `0` along `l`, and let `x₀ ∈ sirSimplex N`. If each `x k` solves the SIR system
(drift `sirDrift α`, input field `sirTransmission σ N`) with modulation
`fpspModulation (DC * T k) ((1 - DC) * T k) βp βm` from `x₀`, and `y` solves it with the
constant modulation `DC * βp + (1 - DC) * βm` from `x₀`, then `x k` converges to `y` uniformly
on `[0, τ]` along `l`, for every `τ`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", Comment A2 and Eq. (12), for the policy of Eq. (3). -/
theorem tendstoUniformlyOn_fpsp {α σ N : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hN : 0 < N)
    {DC βp βm : ℝ} (hDC : DC ∈ Icc (0 : ℝ) 1) (hβ : βm ≤ βp) {κ : Type*} {l : Filter κ}
    {T : κ → ℝ} (hT : ∀ k, 0 < T k) (hTl : Tendsto T l (𝓝 0))
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ sirSimplex N)
    {x : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ k, IsSolution (sirDrift α) (fun _ : Fin 1 => sirTransmission σ N)
      (fun _ => fpspModulation (DC * T k) ((1 - DC) * T k) βp βm) x₀ (x k))
    (hy : IsSolution (sirDrift α) (fun _ : Fin 1 => sirTransmission σ N)
      (fun _ _ => DC * βp + (1 - DC) * βm) x₀ y) (τ : ℝ) :
    TendstoUniformlyOn x y l (Icc 0 τ) := by
  have hsum : ∀ k, DC * T k + (1 - DC) * T k = T k := fun k => by ring
  refine tendstoUniformlyOn_of_tendsto_iSup_period (ι := Fin 1) (contDiff_sirDrift α)
    (fun _ => contDiff_sirTransmission σ N) (isCompact_sirSimplex N)
    (isPositivelyInvariant_sirSimplex hα hσ hN) (T := fun k (_ : Fin 1) => T k)
    (β := fun k (_ : Fin 1) => fpspModulation (DC * T k) ((1 - DC) * T k) βp βm)
    (fun k _ => hT k) (fun k => fpsp_admissible hβ) (fun k _ => ?_) (fun k _ => ?_)
    (by simpa using hTl) hx₀ hx hy τ
  · have := pwmSignal_const_periodic (c := DC * T k / (DC * T k + (1 - DC) * T k))
      (show 0 < DC * T k + (1 - DC) * T k by rw [hsum]; exact hT k)
    intro t
    have e : t + T k = t + (DC * T k + (1 - DC) * T k) := by rw [hsum]
    simp only [fpspModulation]
    rw [e, this t]
  · have h := (periodMean_fpspModulation (βp := βp) (βm := βm) (σ := σ) (α := α)
      (mul_nonneg hDC.1 (hT k).le)
      (mul_nonneg (sub_nonneg.2 hDC.2) (hT k).le) (by rw [hsum]; exact hT k)).1
    rw [hsum] at h
    rw [h, mul_div_assoc, div_self (hT k).ne', mul_one]

end Domains.Biology.Epidemiology.FastPeriodicSwitching
