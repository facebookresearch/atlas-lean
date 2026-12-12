/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize
public import Domains.Biology.Epidemiology.SIRSingleSwitchIntervention
public import MathlibExt.Analysis.SpecialFunctions.LambertWPrincipalBranch
public import Mathlib.Topology.MetricSpace.Thickening
import Domains.Biology.Epidemiology.ICUConstrainedSIR
import MathlibExt.Analysis.SpecialFunctions.Exp.ExpNeg
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Herd-immunity steady states and final-size-optimal social distancing

In time units of the infectious period, `τ = γ t`, the SIR model with a time-varying
reproduction number `ℛ(τ) = β(τ) / γ` reads `Ṡ = -ℛ(τ) S I`, `İ = ℛ(τ) S I - I` on the state space
`𝒳 = {(S, I) : S, I ≥ 0, S + I ≤ 1}` (`stateSpace`). Solutions are taken in the integral form of
the controlled system of `FixedDurationLockdownFinalSize` with `β = γ = 1` and contact control
`ℛ`, `IsSolution 1 1 ℛ S I`. Social distancing is a control in `Ω_ℛ` (`controlSet`): the
schedules `ℛ = R̄ u` with `u` in the set `U_{α,τs,τf}` of
`FixedDurationLockdownFinalSize.controlSet` for `α = Rmin / R̄`, where `R̄ = Rmax` is the
reproduction number without intervention; for `R̄ > 0` these are the schedules with
`Rmin ≤ ℛ ≤ R̄` on a window `[τs, τf]` and `ℛ = R̄` elsewhere (`mem_controlSet_iff`). The
herd-immunity level is `S* = min {1, 1 / R̄}` (`herdImmunity`). The final susceptible fraction is
`Φ(S, I) = SIRSingleSwitchIntervention.finalSusceptible R̄ S I`, whose limit along the
uncontrolled flow is `SIRSingleSwitchIntervention.tendsto_finalSusceptible_of_isSolution`;
`finalSusceptible_eq_lambertW` writes it as `Φ(S, I) = -W₀(-R̄ S e^{-R̄ (S + I)}) / R̄`, with `W₀`
the principal real branch `lambertW` of the Lambert W function.

## Main results

Throughout, `R̄ = Rmax > 0`; for the uncontrolled model `ℛ ≡ R̄`.

* `finalSusceptible_eq_lambertW`: `Φ(S, I) = -W₀(-R̄ S e^{-R̄ (S + I)}) / R̄`, for every real `R̄`.
* `finalSusceptible_eq_iff`: for `S, I ≥ 0` and `R̄ x ≤ 1`, `Φ(S, I) = x` iff
  `x e^{-R̄ x} = S e^{-R̄ (S + I)}`; `finalSusceptible_zero_of_mul_le`,
  `finalSusceptible_zero_le`: `Φ(S, 0) = S` if `0 ≤ S` and `R̄ S ≤ 1`, and `Φ(S, 0) ≤ S` if `S ≥ 0`.
* `exists_infected_peak`: if an uncontrolled trajectory starts in `𝒳` with `I(0) > 0` and
  `R̄ S(0) > 1`, it reaches `S = 1 / R̄` at its global infectious peak, whose exact value is
  `I(0) + S(0) - R̄⁻¹ (1 + log (R̄ S(0)))`.
* `isMaxOn_finalSusceptible`, `finalSusceptible_herdImmunity`: `(S*, 0)` maximizes `Φ` over `𝒳`
  with value `S*`; `finalSusceptible_lt_herdImmunity`: `Φ(S, I) < S*` on `𝒳` when `I > 0`;
  `isLUB_finalSusceptible`: `S*` is the supremum of `Φ` over the states of `𝒳` with `I > 0`;
  `eq_of_finalSusceptible_eq_herdImmunity`: `(S*, 0)` is the only maximizer on `𝒳`;
  `continuousOn_finalSusceptible`: `Φ` is continuous on `𝒳`.
* `isMaxOn_finalSusceptible_of_add_le`, `isMaxOn_finalSusceptible_of_lt_add`: over the states
  of `𝒳` with `I ≥ δ`, `Φ` is maximal at `(S*, δ)` if `δ ≥ 0` and `S* + δ ≤ 1`, and at
  `(1 - δ, δ)` if `0 ≤ δ ≤ 1` and `S* + δ > 1`.
* `eq_of_infected_zero`: if `I(0) = 0` the state never moves.
* `isAsymptoticallyStableSet_stableEquilibria`: the herd-immunity equilibrium set
  `𝒳_s^st = {(S̄, 0) : 0 ≤ S̄ ≤ S*}` (`stableEquilibria`) is asymptotically stable
  (`IsAsymptoticallyStableSet`) with domain of attraction `𝒳 \ 𝒳_s^un`, where
  `𝒳_s^un = {(S̄, 0) : S* < S̄ ≤ 1}` (`unstableEquilibria`); `isAsymptoticallyStableSet_iff`:
  among closed sets of disease-free states it is the only one.
* `isStableSet_singleton`, `not_isAttractiveSet_singleton`: each point of `𝒳_s^st` is stable,
  but no relative neighbourhood of it in `𝒳` is attracted to it;
  `not_isStableSet_singleton_of_mem_unstableEquilibria`: the points of `𝒳_s^un` are unstable
  equilibria (`isSolution_const`).
* `tendsto_finalSusceptible_of_mem_controlSet`: for `0 < Rmin ≤ Rmax`, `τf ≥ 0`,
  `ℛ ∈ Ω_ℛ` and `(S(0), I(0)) ∈ 𝒳` with `I(0) > 0`, `I(τf) > 0` and
  `S(τ) → Φ(S(τf), I(τf)) < S*`; `dist_lt_of_herdImmunity_sub_lt`: under the same hypotheses
  a limit within `κ` of `S*` forces `(S(τf), I(τf))` within `η` of `(S*, 0)`.

## References

* J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
  *Minimizing the epidemic final size while containing the infected peak prevalence in SIR
  systems*, Automatica 144 (2022), 110496, Sections 2 and 3 and the Appendix; arXiv:2111.05652v1
  (2021), Sections 2 and 3 and Appendices 1 and 2.
-/

@[expose] public section

open Real Set Filter Metric MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.HerdImmunityFinalSize

open FixedDurationLockdownFinalSize (IsSolution finalSizeInvariant basicReproductionNumber)
open SIRSingleSwitchIntervention (finalSusceptible finalSusceptibleOfFirstIntegral firstIntegral
  finalSusceptibleOfFirstIntegral_spec finalSusceptibleOfFirstIntegral_strictMonoOn
  eq_finalSusceptible tendsto_finalSusceptible_of_isSolution)
open MetaMathlibExt (lambertW lambertW_eq_iff neg_one_le_lambertW lambertW_nonpos lambertW_of_lt
  lambertW_neg_exp_neg_one lambertW_zero continuousOn_lambertW lambertMap_apply
  existsUnique_lambertMap_preimage)

/-! ### Definitions -/

/-- **Herd-immunity threshold.** For the reproduction number `R̄ = Rmax` without intervention,
`S* = min {1, 1 / R̄}`, where `1 / R̄ = R̄⁻¹` follows Lean's convention `0⁻¹ = 0`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, eq. (4). -/
noncomputable def herdImmunity (Rmax : ℝ) : ℝ := min 1 Rmax⁻¹

/-- **State space of the normalized SIR model.** `𝒳` is the set of pairs `(S, I)` of susceptible
and infectious fractions with `S ≥ 0`, `I ≥ 0` and `S + I ≤ 1`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2 (the set `𝒳` after eq. (2)). -/
def stateSpace : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- **Admissible social-distancing controls.** For the reproduction number `R̄ = Rmax` without
intervention, `Ω_ℛ` is the set of schedules `ℛ = R̄ u`, that is `ℛ(τ) = R̄ u(τ)`, with `u` in the
set `U_{α,τs,τf}` of `FixedDurationLockdownFinalSize.controlSet` for `α = Rmin / R̄`: the
measurable `u` with `α ≤ u(τ) ≤ 1` for `τ ∈ [τs, τf]` and `u(τ) = 1` for every other `τ`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2, eq. (2). -/
noncomputable def controlSet (Rmin Rmax τs τf : ℝ) : Set (ℝ → ℝ) :=
  (fun u t => Rmax * u t) '' FixedDurationLockdownFinalSize.controlSet (Rmin / Rmax) τs τf

/-- **Disease-free states.** The pairs `(S̄, 0)` with `0 ≤ S̄ ≤ 1`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2 (the equilibrium set `𝒳_s`). -/
def diseaseFreeStates : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ x.2 = 0}

/-- **Herd-immunity equilibrium set.** `𝒳_s^st` is the set of pairs `(S̄, 0)` with
`0 ≤ S̄ ≤ S*`, where `S* = herdImmunity Rmax`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2, Theorem 2.1 (the set `𝒳_s^st`). -/
def stableEquilibria (Rmax : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ herdImmunity Rmax ∧ x.2 = 0}

/-- **Disease-free states beyond herd immunity.** `𝒳_s^un` is the set of pairs `(S̄, 0)` with
`S* < S̄ ≤ 1`, where `S* = herdImmunity Rmax`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2, Corollary 2.1 (iv) (the set `𝒳_s^un`). -/
def unstableEquilibria (Rmax : ℝ) : Set (ℝ × ℝ) :=
  {x | herdImmunity Rmax < x.1 ∧ x.1 ≤ 1 ∧ x.2 = 0}

/-- **Stability of a set for the uncontrolled SIR model.** `A` is `ε`-`δ` stable for
`Ṡ = -R̄ S I`, `İ = R̄ S I - I` with `R̄ = Rmax`: for every `ε > 0` there is `δ > 0` such that every
solution (`IsSolution 1 1 (fun _ => Rmax) S I`) starting in `stateSpace` at distance less than
`δ` from `A` stays at distance less than `ε` from `A` for all `τ ≥ 0`. Distances are those of
`ℝ × ℝ`, the maximum of the coordinate distances; being at distance less than `δ` from `A` means
lying in `thickening δ A`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Appendix 1, Definition 5.3. -/
def IsStableSet (Rmax : ℝ) (A : Set (ℝ × ℝ)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ S I : ℝ → ℝ, IsSolution 1 1 (fun _ => Rmax) S I →
    (S 0, I 0) ∈ stateSpace → (S 0, I 0) ∈ thickening δ A →
      ∀ t, 0 ≤ t → (S t, I t) ∈ thickening ε A

/-- **Attractivity of a set for the uncontrolled SIR model.** `A` attracts `D`: every solution of
`Ṡ = -R̄ S I`, `İ = R̄ S I - I` with `R̄ = Rmax` starting in `D` lies, for every `ε > 0`, in
`thickening ε A` for all large `τ`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Appendix 1, Definition 5.2. -/
def IsAttractiveSet (Rmax : ℝ) (D A : Set (ℝ × ℝ)) : Prop :=
  ∀ S I : ℝ → ℝ, IsSolution 1 1 (fun _ => Rmax) S I → (S 0, I 0) ∈ D →
    ∀ ε > 0, ∀ᶠ t in atTop, (S t, I t) ∈ thickening ε A

/-- **Asymptotic stability of a set.** `A` is asymptotically stable with domain of attraction `D`:
`IsStableSet Rmax A` and `IsAttractiveSet Rmax D A`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Appendix 1, Definition 5.4. -/
def IsAsymptoticallyStableSet (Rmax : ℝ) (D A : Set (ℝ × ℝ)) : Prop :=
  IsStableSet Rmax A ∧ IsAttractiveSet Rmax D A

/-! ### Social-distancing controls -/

/-- **Social-distancing controls as bounds on the reproduction number.** For `R̄ = Rmax > 0`,
`ℛ ∈ Ω_ℛ` if and only if `ℛ` is measurable, `Rmin ≤ ℛ(τ) ≤ R̄` for `τ ∈ [τs, τf]` and `ℛ(τ) = R̄`
for every other `τ`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2, eq. (2). -/
theorem mem_controlSet_iff {Rmin Rmax τs τf : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rmax) :
    ρ ∈ controlSet Rmin Rmax τs τf ↔ Measurable ρ ∧
      (∀ t ∈ Icc τs τf, Rmin ≤ ρ t ∧ ρ t ≤ Rmax) ∧ ∀ t ∉ Icc τs τf, ρ t = Rmax := by
  constructor
  · rintro ⟨u, ⟨hm, hin, hout⟩, rfl⟩
    refine ⟨measurable_const.mul hm, fun t ht => ?_, fun t ht => by simp only [hout t ht, mul_one]⟩
    obtain ⟨h1, h2⟩ := hin t ht
    refine ⟨?_, by simpa using mul_le_mul_of_nonneg_left h2 hR.le⟩
    have := mul_le_mul_of_nonneg_left h1 hR.le
    rwa [mul_div_cancel₀ _ hR.ne'] at this
  · rintro ⟨hm, hin, hout⟩
    refine ⟨fun t => ρ t / Rmax, ⟨hm.div_const _, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := hin t ht
      exact ⟨div_le_div_of_nonneg_right h1 hR.le, (div_le_one hR).2 h2⟩
    · simp only [hout t ht, div_self hR.ne']
    · funext t
      exact mul_div_cancel₀ _ hR.ne'

/-! ### Bridges to the controlled SIR models of the library -/

private theorem toICU {ρ u S I : ℝ → ℝ} {Rmax : ℝ} (h : IsSolution 1 1 ρ S I)
    (hu : ∀ t, u t = Rmax - ρ t) : ICUConstrainedSIR.IsSolution Rmax 1 u S I where
  continuousOn_s := h.continuousOn_susceptible
  continuousOn_i := h.continuousOn_infected
  s_eq t ht := by
    rw [h.susceptible_eq t ht]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => by simp only [hu]; ring
  i_eq t ht := by
    rw [h.infected_eq t ht]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => by simp only [hu]; ring

private theorem admissible_zero : ICUConstrainedSIR.IsAdmissible 0 (fun _ : ℝ => (0 : ℝ)) :=
  ⟨measurable_const, fun _ => le_rfl, fun _ => le_rfl⟩

private theorem isAdmissible {ρ : ℝ → ℝ} {Rmin Rmax : ℝ} (hm : Measurable ρ)
    (hb : ∀ t, Rmin ≤ ρ t ∧ ρ t ≤ Rmax) :
    ICUConstrainedSIR.IsAdmissible (Rmax - Rmin) (fun t => Rmax - ρ t) where
  measurable := measurable_const.sub hm
  nonneg t := by linarith [(hb t).2]
  le t := by linarith [(hb t).1]

private theorem bounds_of_mem_controlSet {ρ : ℝ → ℝ} {Rmin Rmax τs τf : ℝ}
    (hρ : ρ ∈ controlSet Rmin Rmax τs τf) (hR : 0 < Rmax) (hle : Rmin ≤ Rmax) :
    Measurable ρ ∧ ∀ t, Rmin ≤ ρ t ∧ ρ t ≤ Rmax := by
  obtain ⟨hm, hin, hout⟩ := (mem_controlSet_iff hR).1 hρ
  refine ⟨hm, fun t => ?_⟩
  by_cases ht : t ∈ Icc τs τf
  · exact hin t ht
  · rw [hout t ht]
    exact ⟨hle, le_rfl⟩

private theorem toICU_const {S I : ℝ → ℝ} {Rmax : ℝ} (h : IsSolution 1 1 (fun _ => Rmax) S I) :
    ICUConstrainedSIR.IsSolution Rmax 1 (fun _ => 0) S I :=
  toICU h fun _ => (sub_self Rmax).symm

private theorem uIcc_subset_Ici {t : ℝ} (ht : 0 ≤ t) : uIcc 0 t ⊆ Ici 0 := by
  rw [uIcc_of_le ht]
  exact Icc_subset_Ici_self

private theorem ofICU {S I : ℝ → ℝ} {Rmax : ℝ}
    (h : ICUConstrainedSIR.IsSolution Rmax 1 (fun _ => 0) S I) :
    IsSolution 1 1 (fun _ => Rmax) S I where
  continuousOn_susceptible := h.continuousOn_s
  continuousOn_infected := h.continuousOn_i
  intervalIntegrable_incidence t ht := by
    have hS := h.continuousOn_s.mono (uIcc_subset_Ici ht)
    have hI := h.continuousOn_i.mono (uIcc_subset_Ici ht)
    exact ContinuousOn.intervalIntegrable (by fun_prop)
  susceptible_eq t ht := by
    rw [h.s_eq t ht]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => by ring
  infected_eq t ht := by
    rw [h.i_eq t ht]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => by ring

private theorem integral_shift {f g : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 (T + t)) (hfg : ∀ x, T < x → f x = g x) :
    ∫ s in (0 : ℝ)..(T + t), f s = (∫ s in (0 : ℝ)..T, f s) + ∫ s in (0 : ℝ)..t, g (T + s) := by
  have h1 : uIcc 0 T ⊆ uIcc 0 (T + t) := by
    rw [uIcc_of_le hT, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have h2 : uIcc T (T + t) ⊆ uIcc 0 (T + t) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hT le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.mono_set h1) (hf.mono_set h2)]
  congr 1
  rw [intervalIntegral.integral_comp_add_left g T, add_zero]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le (by linarith)] at hx
  exact hfg x hx.1

private theorem shift {ρ S I : ℝ → ℝ} {Rmax T : ℝ} (h : IsSolution 1 1 ρ S I) (hT : 0 ≤ T)
    (hρ : ∀ t, T < t → ρ t = Rmax) :
    IsSolution 1 1 (fun _ => Rmax) (fun t => S (T + t)) (fun t => I (T + t)) := by
  have hmaps : MapsTo (fun t => T + t) (Ici 0) (Ici 0) := fun t ht => by
    simp only [mem_Ici] at ht ⊢
    linarith
  have hcS : ContinuousOn (fun t => S (T + t)) (Ici 0) :=
    h.continuousOn_susceptible.comp (continuous_const.add continuous_id).continuousOn hmaps
  have hcI : ContinuousOn (fun t => I (T + t)) (Ici 0) :=
    h.continuousOn_infected.comp (continuous_const.add continuous_id).continuousOn hmaps
  have hIint : ∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t := fun t ht =>
    (h.continuousOn_infected.mono (uIcc_subset_Ici ht)).intervalIntegrable
  refine ⟨hcS, hcI, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (((continuousOn_const (c := Rmax * 1)).mul (hcS.mono (uIcc_subset_Ici ht))).mul
      (hcI.mono (uIcc_subset_Ici ht))).intervalIntegrable
  · have e1 := h.susceptible_eq (T + t) (by linarith)
    have e0 := h.susceptible_eq T hT
    rw [integral_shift (g := fun s => Rmax * 1 * S s * I s) hT ht
      (h.intervalIntegrable_incidence (T + t) (by linarith))
      (fun x hx => by rw [hρ x hx])] at e1
    simp only [add_zero]
    linarith
  · have e1 := h.infected_eq (T + t) (by linarith)
    have e0 := h.infected_eq T hT
    rw [integral_shift (g := fun s => Rmax * 1 * S s * I s - 1 * I s) hT ht
      ((h.intervalIntegrable_incidence (T + t) (by linarith)).sub
        ((hIint (T + t) (by linarith)).const_mul 1))
      (fun x hx => by rw [hρ x hx])] at e1
    simp only [add_zero]
    linarith

/-- Restarted at time `1`, an integral-form solution of the uncontrolled model solves the SIR
system of `SIRSingleSwitchIntervention`, which asks for derivatives at every `t ≥ 0`. -/
private theorem toSIR {Rmax : ℝ} (c : ℝ) {S I : ℝ → ℝ} (h : IsSolution 1 1 (fun _ => Rmax) S I) :
    MathlibExt.Biology.Epidemiology.SIR.IsSolution (1 * Rmax) 1 1 (fun t => S (1 + t))
      (fun t => I (1 + t)) (fun t => c - S (1 + t) - I (1 + t)) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt S (-(Rmax * 1 * S (1 + t) * I (1 + t))) (1 + t) ∧
      HasDerivAt I (Rmax * 1 * S (1 + t) * I (1 + t) - 1 * I (1 + t)) (1 + t) := fun t ht =>
    h.hasDerivAt_of_eqOn (b := 2 + t) (c := Rmax) le_rfl (fun _ _ => rfl)
      ⟨by linarith, by linarith⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · convert (hd t ht).1.comp_const_add 1 t using 1
    ring
  · convert (hd t ht).2.comp_const_add 1 t using 1
    ring
  · convert (((hd t ht).1.comp_const_add 1 t).const_sub c).sub
      ((hd t ht).2.comp_const_add 1 t) using 1
    ring

/-! ### Solutions of the uncontrolled and controlled systems -/

/-- **Trajectories of the uncontrolled model exist.** For every real `R̄` and all `S₀, I₀ ≥ 0`,
`Ṡ = -R̄ S I`, `İ = R̄ S I - I` has a solution on `[0, ∞)` (in the integral form
`IsSolution 1 1 (fun _ => R̄) S I`) with `S(0) = S₀` and `I(0) = I₀`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1 (the solution of system (1) with `ℛ ≡ R̄`, for given initial
conditions). -/
theorem exists_isSolution (Rmax : ℝ) {S₀ I₀ : ℝ} (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) :
    ∃ S I : ℝ → ℝ, IsSolution 1 1 (fun _ => Rmax) S I ∧ S 0 = S₀ ∧ I 0 = I₀ := by
  obtain ⟨S, I, h, hS, hI⟩ :=
    ICUConstrainedSIR.exists_isSolution_const (β := Rmax) zero_le_one 0 hS₀ hI₀
  exact ⟨S, I, ofICU h, hS, hI⟩

/-- **Disease-free states are equilibria.** For every real `R̄` and `s`, the constant pair
`(S, I) = (s, 0)` solves `Ṡ = -R̄ S I`, `İ = R̄ S I - I` on `[0, ∞)`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2 (the equilibria of system (1), obtained by zeroing its
right-hand side) and Appendix 1, Definition 5.1. -/
theorem isSolution_const (Rmax s : ℝ) :
    IsSolution 1 1 (fun _ => Rmax) (fun _ => s) (fun _ => 0) where
  continuousOn_susceptible := continuousOn_const
  continuousOn_infected := continuousOn_const
  intervalIntegrable_incidence _ _ := by
    simp only [mul_zero]
    exact intervalIntegrable_const
  susceptible_eq _ _ := by simp
  infected_eq _ _ := by simp

/-- **No infection, no dynamics.** If a solution of `Ṡ = -R̄ S I`, `İ = R̄ S I - I` has
`I(0) = 0`, then `S(τ) = S(0)` and `I(τ) = 0` for every `τ ≥ 0`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Appendix 2, proof of Theorem 2.1 (`I(0) = 0` gives `I(τ) = 0` for all
`τ ≥ 0`). -/
theorem eq_of_infected_zero {Rmax : ℝ} {S I : ℝ → ℝ} (h : IsSolution 1 1 (fun _ => Rmax) S I)
    (hI : I 0 = 0) {t : ℝ} (ht : 0 ≤ t) : S t = S 0 ∧ I t = 0 := by
  have hC := toICU_const h
  have hI' : ∀ τ, 0 ≤ τ → I τ = 0 := fun τ hτ => by
    rw [hC.i_eq_mul_exp admissible_zero hτ, hI, zero_mul]
  refine ⟨?_, hI' t ht⟩
  rw [h.susceptible_eq t ht, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun τ hτ => ?_]
  · simp
  · rw [uIcc_of_le ht] at hτ
    simp [hI' τ hτ.1]

/-- **The state space is invariant under admissible controls.** Let `0 < Rmax`, `Rmin ≤ Rmax` and
`ℛ ∈ Ω_ℛ = controlSet Rmin Rmax τs τf`. A solution of `Ṡ = -ℛ(τ) S I`, `İ = ℛ(τ) S I - I`
(`IsSolution 1 1 ℛ S I`) that starts in `stateSpace` stays in `stateSpace` for all `τ ≥ 0`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2 (the constraint `(S, I) ∈ 𝒳` for all `τ ≥ 0`). -/
theorem mem_stateSpace {Rmin Rmax τs τf : ℝ} {ρ S I : ℝ → ℝ} (hR : 0 < Rmax) (hle : Rmin ≤ Rmax)
    (hρ : ρ ∈ controlSet Rmin Rmax τs τf) (h : IsSolution 1 1 ρ S I)
    (h0 : (S 0, I 0) ∈ stateSpace) {t : ℝ} (ht : 0 ≤ t) : (S t, I t) ∈ stateSpace := by
  obtain ⟨hm, hb⟩ := bounds_of_mem_controlSet hρ hR hle
  have hA := isAdmissible hm hb
  have hC := toICU (u := fun t => Rmax - ρ t) h fun _ => rfl
  obtain ⟨hS0, hI0, hsum⟩ := h0
  have hSt : 0 ≤ S t := by
    rw [hC.s_eq_mul_exp hA ht]
    exact mul_nonneg hS0 (Real.exp_pos _).le
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t, I τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ => hC.i_nonneg hA hI0 hτ.1
  have hadd := hC.add_eq hA ht
  exact ⟨hSt, hC.i_nonneg hA hI0 ht, by linarith⟩

/-! ### Elementary properties of the herd-immunity level and of `Φ` -/

private theorem herdImmunity_pos {R : ℝ} (hR : 0 < R) : 0 < herdImmunity R :=
  lt_min one_pos (inv_pos.2 hR)

private theorem herdImmunity_le_one (R : ℝ) : herdImmunity R ≤ 1 := min_le_left _ _

private theorem mul_herdImmunity_le_one {R : ℝ} (hR : 0 < R) : R * herdImmunity R ≤ 1 := by
  calc R * herdImmunity R ≤ R * R⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le
    _ = 1 := mul_inv_cancel₀ hR.ne'

private theorem herdImmunity_of_lt_one {R : ℝ} (h : herdImmunity R < 1) :
    herdImmunity R = R⁻¹ := by
  unfold herdImmunity at h ⊢
  rcases min_choice 1 R⁻¹ with e | e
  · rw [e] at h
    exact absurd h (lt_irrefl 1)
  · exact e

private theorem exp_split (R S I : ℝ) :
    S * Real.exp (-(R * (S + I))) = S * Real.exp (-(R * S)) * Real.exp (-(R * I)) := by
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem neg_exp_neg_one_le_arg {R S I : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hI : 0 ≤ I) :
    -Real.exp (-1) ≤ -(R * S * Real.exp (-(R * (S + I)))) := by
  rw [neg_le_neg_iff, mul_assoc, exp_split, ← mul_assoc, ← mul_assoc]
  have h2 : Real.exp (-(R * I)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h3 : 0 ≤ R * S * Real.exp (-(R * S)) := by positivity
  calc R * S * Real.exp (-(R * S)) * Real.exp (-(R * I))
      ≤ R * S * Real.exp (-(R * S)) * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ ≤ Real.exp (-1) := by rw [mul_one]; exact mul_exp_neg_le_exp_neg_one (R * S)

/-- `a ↦ a e^{-R a}` increases on `[0, 1/R]`. -/
private theorem mul_exp_le_mul_exp {R a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : R * b ≤ 1) : a * Real.exp (-(R * a)) ≤ b * Real.exp (-(R * b)) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(R * (b - a)))) hb0
  have h2 : a ≤ b * Real.exp (-(R * (b - a))) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hb)]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(R * a))).le
  rwa [mul_assoc, ← Real.exp_add, show -(R * (b - a)) + -(R * a) = -(R * b) by ring] at h3

private theorem mul_exp_le_herdImmunity {R S : ℝ} (hR : 0 < R) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    S * Real.exp (-(R * S)) ≤ herdImmunity R * Real.exp (-(R * herdImmunity R)) := by
  rcases lt_or_ge (herdImmunity R) 1 with h | h
  · rw [herdImmunity_of_lt_one h, mul_inv_cancel₀ hR.ne']
    have := mul_exp_neg_le_exp_neg_one (R * S)
    calc S * Real.exp (-(R * S)) = R⁻¹ * (R * S * Real.exp (-(R * S))) := by
          field_simp
      _ ≤ R⁻¹ * Real.exp (-1) := mul_le_mul_of_nonneg_left this (inv_pos.2 hR).le
  · have he : herdImmunity R = 1 := le_antisymm (herdImmunity_le_one R) h
    rw [he]
    exact mul_exp_le_mul_exp hS0 hS1 (by have := mul_herdImmunity_le_one hR; rwa [he] at this)

private theorem firstIntegral_mem {R S I : ℝ} (hR : 0 < R) (hS : 0 ≤ S) (hI : 0 ≤ I) :
    firstIntegral R S I ∈ Icc 0 (Real.exp (-1) / R) := by
  have h := neg_exp_neg_one_le_arg hR.le hS hI
  refine ⟨by unfold firstIntegral; positivity, (le_div_iff₀ hR).2 ?_⟩
  unfold firstIntegral
  linarith [show S * Real.exp (-(R * (S + I))) * R = R * S * Real.exp (-(R * (S + I))) by ring]

/-- **Lambert-W form of the final susceptible fraction.** For all reals `R̄`, `S` and `I`, the
final susceptible fraction `Φ(S, I) = SIRSingleSwitchIntervention.finalSusceptible R̄ S I` equals
`-W₀(-R̄ S e^{-R̄ (S + I)}) / R̄`, with `W₀ = lambertW` the principal real branch of the Lambert W
function.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, eq. (6). -/
theorem finalSusceptible_eq_lambertW (R S I : ℝ) :
    finalSusceptible R S I = -lambertW (-(R * S * Real.exp (-(R * (S + I))))) / R := by
  have hm : R * S * Real.exp (-(R * (S + I))) = R * firstIntegral R S I := by
    rw [firstIntegral, mul_assoc]
  rw [hm]
  unfold finalSusceptible finalSusceptibleOfFirstIntegral
  split_ifs with h
  · have hy := (existsUnique_lambertMap_preimage _ h).exists.choose_spec
    rw [(lambertW_eq_iff h.le (existsUnique_lambertMap_preimage _ h).exists.choose.2.le).2
      (by rwa [lambertMap_apply] at hy)]
  · have hW : lambertW (-(R * firstIntegral R S I)) = -1 := by
      rcases (not_lt.1 h).lt_or_eq with h' | h'
      · exact lambertW_of_lt h'
      · rw [h', lambertW_neg_exp_neg_one]
    rw [hW, neg_neg]

/-- **The final-size relation on the closed state space.** Let `R̄ > 0`, `S, I ≥ 0` and
`R̄ x ≤ 1`. Then `Φ(S, I) = x` if and only if `x e^{-R̄ x} = S e^{-R̄ (S + I)}`. This extends
`SIRSingleSwitchIntervention.finalSusceptible_spec`, stated for `S, I > 0`, and
`SIRSingleSwitchIntervention.eq_finalSusceptible`, stated for `x ∈ [0, 1/R̄]`, to all `S, I ≥ 0`
and all `x` with `R̄ x ≤ 1`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, eqs. (5) and (6). -/
theorem finalSusceptible_eq_iff {R S I x : ℝ} (hR : 0 < R) (hS : 0 ≤ S) (hI : 0 ≤ I)
    (hx : R * x ≤ 1) :
    finalSusceptible R S I = x ↔ x * Real.exp (-(R * x)) = S * Real.exp (-(R * (S + I))) := by
  have hm := firstIntegral_mem hR hS hI
  constructor
  · rintro rfl
    have hm' : R * firstIntegral R S I ≤ Real.exp (-1) := by
      linarith [(le_div_iff₀ hR).1 hm.2, mul_comm R (firstIntegral R S I)]
    exact (finalSusceptibleOfFirstIntegral_spec hR hm.1 hm').2
  · intro h
    have hx0 : 0 ≤ x := not_lt.1 fun hc => by
      linarith [mul_neg_of_neg_of_pos hc (Real.exp_pos (-(R * x))),
        mul_nonneg hS (Real.exp_pos (-(R * (S + I)))).le]
    exact (eq_finalSusceptible hR ⟨hx0, by rw [le_div_iff₀ hR]; linarith⟩ h).symm

/-- **Nonnegativity of the final susceptible fraction.** For `R̄ > 0`, every real `I` and `S ≥ 0`,
`Φ(S, I) ≥ 0`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, eq. (6). -/
theorem finalSusceptible_nonneg {R S : ℝ} (I : ℝ) (hR : 0 < R) (hS : 0 ≤ S) :
    0 ≤ finalSusceptible R S I := by
  rw [finalSusceptible_eq_lambertW]
  refine div_nonneg (neg_nonneg.2 (lambertW_nonpos ?_)) hR.le
  have : 0 ≤ R * S * Real.exp (-(R * (S + I))) := by positivity
  linarith

/-- **Disease-free states with `R̄ S ≤ 1` keep their susceptible fraction.** For `R̄ > 0` and
`0 ≤ S` with `R̄ S ≤ 1`, `Φ(S, 0) = S`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, eq. (6), and Appendix 2, proof of Lemma 2.1. -/
theorem finalSusceptible_zero_of_mul_le {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S) (hRS : R * S ≤ 1) :
    finalSusceptible R S 0 = S :=
  (finalSusceptible_eq_iff hR hS le_rfl hRS).2 (by rw [add_zero])

/-- **The final susceptible fraction of a disease-free state does not exceed it.** For `R̄ > 0` and
`S ≥ 0`, `Φ(S, 0) ≤ S`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, eq. (6). -/
theorem finalSusceptible_zero_le {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S) :
    finalSusceptible R S 0 ≤ S := by
  rcases le_total (R * S) 1 with h | h
  · exact (finalSusceptible_zero_of_mul_le hR hS h).le
  · rw [finalSusceptible_eq_lambertW, div_le_iff₀ hR]
    have := neg_one_le_lambertW (-(R * S * Real.exp (-(R * (S + 0)))))
    linarith

/-! ### Maximum of the final susceptible fraction -/

/-- **Final susceptible fraction at the herd-immunity state.** For `R̄ > 0`, `Φ(S*, 0) = S*`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, Lemma 2.1. -/
theorem finalSusceptible_herdImmunity {R : ℝ} (hR : 0 < R) :
    finalSusceptible R (herdImmunity R) 0 = herdImmunity R :=
  finalSusceptible_zero_of_mul_le hR (herdImmunity_pos hR).le (mul_herdImmunity_le_one hR)

/-- **Herd immunity bounds the final susceptible fraction.** For `R̄ > 0` and `(S, I) ∈ 𝒳`,
`Φ(S, I) ≤ S*`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, Lemma 2.1. -/
theorem finalSusceptible_le_herdImmunity {R S I : ℝ} (hR : 0 < R) (hx : (S, I) ∈ stateSpace) :
    finalSusceptible R S I ≤ herdImmunity R := by
  obtain ⟨hS, hI, hsum⟩ := hx
  simp only at hS hI hsum
  rw [← finalSusceptible_herdImmunity hR]
  refine (finalSusceptibleOfFirstIntegral_strictMonoOn hR).monotoneOn (firstIntegral_mem hR hS hI)
    (firstIntegral_mem hR (herdImmunity_pos hR).le le_rfl) ?_
  rw [firstIntegral, firstIntegral, exp_split, add_zero]
  calc S * Real.exp (-(R * S)) * Real.exp (-(R * I)) ≤ S * Real.exp (-(R * S)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by nlinarith)) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_exp_le_herdImmunity hR hS (by linarith)

/-- **Maximum of the final susceptible fraction over the state space.** For `R̄ > 0`, the
herd-immunity state `(S*, 0)` lies in `𝒳` and maximizes `(S, I) ↦ Φ(S, I)` over `𝒳`; the maximum
value is `Φ(S*, 0) = S*` (`finalSusceptible_herdImmunity`).

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, Lemma 2.1, and Appendix 2, proof of Lemma 2.1. -/
theorem isMaxOn_finalSusceptible {R : ℝ} (hR : 0 < R) :
    (herdImmunity R, 0) ∈ stateSpace ∧
      IsMaxOn (fun x : ℝ × ℝ => finalSusceptible R x.1 x.2) stateSpace (herdImmunity R, 0) := by
  refine ⟨⟨(herdImmunity_pos hR).le, le_rfl, by simpa using herdImmunity_le_one R⟩, ?_⟩
  intro x hx
  change finalSusceptible R x.1 x.2 ≤ finalSusceptible R (herdImmunity R) 0
  rw [finalSusceptible_herdImmunity hR]
  exact finalSusceptible_le_herdImmunity hR hx

/-- **Strict herd-immunity bound for infected states.** For `R̄ > 0`, `(S, I) ∈ 𝒳` and `I > 0`,
`Φ(S, I) < S*`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, Lemma 2.1 and Property 2.1 (ii)–(iv). -/
theorem finalSusceptible_lt_herdImmunity {R S I : ℝ} (hR : 0 < R) (hx : (S, I) ∈ stateSpace)
    (hI : 0 < I) : finalSusceptible R S I < herdImmunity R := by
  obtain ⟨hS, -, hsum⟩ := hx
  simp only at hS hsum
  rcases eq_or_lt_of_le hS with h0 | hpos
  · rw [← h0, finalSusceptible_eq_lambertW]
    simpa [lambertW_zero] using herdImmunity_pos hR
  rw [← finalSusceptible_herdImmunity hR]
  refine (finalSusceptibleOfFirstIntegral_strictMonoOn hR) (firstIntegral_mem hR hS hI.le)
    (firstIntegral_mem hR (herdImmunity_pos hR).le le_rfl) ?_
  rw [firstIntegral, firstIntegral, exp_split, add_zero]
  calc S * Real.exp (-(R * S)) * Real.exp (-(R * I)) < S * Real.exp (-(R * S)) * 1 :=
        mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.2 (by nlinarith)) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_exp_le_herdImmunity hR hS (by linarith)

/-- **The herd-immunity state is the only maximizer.** For `R̄ > 0` and `(S, I) ∈ 𝒳`, if
`Φ(S, I) = S*`, then `(S, I) = (S*, 0)`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, Lemma 2.1, and Appendix 2, proof of Lemma 2.1. -/
theorem eq_of_finalSusceptible_eq_herdImmunity {R S I : ℝ} (hR : 0 < R)
    (hx : (S, I) ∈ stateSpace) (h : finalSusceptible R S I = herdImmunity R) :
    (S, I) = (herdImmunity R, 0) := by
  obtain ⟨hS, hI, hsum⟩ := hx
  simp only at hS hI hsum
  rcases eq_or_lt_of_le hI with hI0 | hIpos
  · subst hI0
    rcases le_or_gt S (herdImmunity R) with hle | hgt
    · rw [finalSusceptible_zero_of_mul_le hR hS
        ((mul_le_mul_of_nonneg_left hle hR.le).trans (mul_herdImmunity_le_one hR))] at h
      rw [h]
    · have hlt1 : herdImmunity R < 1 := by linarith
      have he := herdImmunity_of_lt_one hlt1
      have hRS : R * S ≠ 1 := by
        intro hc
        have : S = R⁻¹ := by field_simp; linarith
        rw [he] at hgt
        exact absurd this hgt.ne'
      have hlt : finalSusceptible R S 0 < finalSusceptible R (herdImmunity R) 0 := by
        refine (finalSusceptibleOfFirstIntegral_strictMonoOn hR) (firstIntegral_mem hR hS le_rfl)
          (firstIntegral_mem hR (herdImmunity_pos hR).le le_rfl) ?_
        rw [firstIntegral, firstIntegral, add_zero, add_zero, he, mul_inv_cancel₀ hR.ne']
        have := mul_exp_neg_lt_exp_neg_one hRS
        calc S * Real.exp (-(R * S)) = R⁻¹ * (R * S * Real.exp (-(R * S))) := by field_simp
          _ < R⁻¹ * Real.exp (-1) := mul_lt_mul_of_pos_left this (inv_pos.2 hR)
      rw [finalSusceptible_herdImmunity hR, h] at hlt
      exact absurd hlt (lt_irrefl _)
  · exact absurd h (finalSusceptible_lt_herdImmunity hR ⟨hS, hI, hsum⟩ hIpos).ne

/-- **Maximum of the final susceptible fraction under a prevalence floor, interior case.** Let
`R̄ > 0` and `δ ≥ 0` with `S* + δ ≤ 1`. Then `(S*, δ)` lies in `𝒳`, has `I = δ`, and maximizes `Φ`
over the states of `𝒳` with `I ≥ δ`; the maximum value is
`Φ(S*, δ) = -W₀(-R̄ S* e^{-R̄ (S* + δ)}) / R̄`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, Lemma 2.1, and Appendix 2, proof of Lemma 2.1. -/
theorem isMaxOn_finalSusceptible_of_add_le {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (h : herdImmunity R + δ ≤ 1) :
    (herdImmunity R, δ) ∈ stateSpace ∧
      IsMaxOn (fun x : ℝ × ℝ => finalSusceptible R x.1 x.2) {x | x ∈ stateSpace ∧ δ ≤ x.2}
        (herdImmunity R, δ) := by
  refine ⟨⟨(herdImmunity_pos hR).le, hδ, h⟩, ?_⟩
  rintro ⟨S, I⟩ ⟨⟨hS, hI, hsum⟩, hδI⟩
  simp only at hS hI hsum hδI
  change finalSusceptible R S I ≤ finalSusceptible R (herdImmunity R) δ
  refine (finalSusceptibleOfFirstIntegral_strictMonoOn hR).monotoneOn (firstIntegral_mem hR hS hI)
    (firstIntegral_mem hR (herdImmunity_pos hR).le hδ) ?_
  rw [firstIntegral, firstIntegral, exp_split, exp_split]
  exact mul_le_mul (mul_exp_le_herdImmunity hR hS (by linarith))
    (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (mul_nonneg (herdImmunity_pos hR).le (Real.exp_pos _).le)

/-- **Maximum of the final susceptible fraction under a prevalence floor, boundary case.** Let
`R̄ > 0` and `0 ≤ δ ≤ 1` with `S* + δ > 1`. Then `(1 - δ, δ)` lies in `𝒳` and maximizes `Φ` over the
states of `𝒳` with `I ≥ δ`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, Lemma 2.1, and Appendix 2, proof of Lemma 2.1. -/
theorem isMaxOn_finalSusceptible_of_lt_add {R δ : ℝ} (hR : 0 < R) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : 1 < herdImmunity R + δ) :
    (1 - δ, δ) ∈ stateSpace ∧
      IsMaxOn (fun x : ℝ × ℝ => finalSusceptible R x.1 x.2) {x | x ∈ stateSpace ∧ δ ≤ x.2}
        (1 - δ, δ) := by
  refine ⟨⟨by simpa using hδ1, hδ0, by simp⟩, ?_⟩
  rintro ⟨S, I⟩ ⟨⟨hS, hI, hsum⟩, hδI⟩
  simp only at hS hI hsum hδI
  change finalSusceptible R S I ≤ finalSusceptible R (1 - δ) δ
  refine (finalSusceptibleOfFirstIntegral_strictMonoOn hR).monotoneOn (firstIntegral_mem hR hS hI)
    (firstIntegral_mem hR (by linarith) hδ0) ?_
  rw [firstIntegral, firstIntegral, exp_split, exp_split]
  have hb : R * (1 - δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) hR.le).trans (mul_herdImmunity_le_one hR)
  exact mul_le_mul (mul_exp_le_mul_exp hS (by linarith) hb)
    (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (mul_nonneg (by linarith) (Real.exp_pos _).le)

private theorem isCompact_stateSpace : IsCompact stateSpace := by
  have hc : IsClosed stateSpace :=
    (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const
      continuous_snd).inter (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset hc ?_
  rintro ⟨S, I⟩ ⟨hS, hI, hsum⟩
  simp only at hS hI hsum
  exact ⟨⟨hS, hI⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

/-- **Continuity of the final susceptible fraction.** For `R̄ > 0`, `(S, I) ↦ Φ(S, I)` is continuous
on `𝒳`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, Property 2.1 (v) (`S_∞ → S*` as the state tends to
`(S*, 0)`). -/
theorem continuousOn_finalSusceptible {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun x : ℝ × ℝ => finalSusceptible R x.1 x.2) stateSpace := by
  have harg : Continuous fun x : ℝ × ℝ => -(R * x.1 * Real.exp (-(R * (x.1 + x.2)))) := by
    fun_prop
  have hmaps : MapsTo (fun x : ℝ × ℝ => -(R * x.1 * Real.exp (-(R * (x.1 + x.2))))) stateSpace
      (Ici (-Real.exp (-1))) := fun x hx => neg_exp_neg_one_le_arg hR.le hx.1 hx.2.1
  exact (((continuousOn_lambertW.comp harg.continuousOn hmaps).neg).div_const R).congr
    fun x _ => finalSusceptible_eq_lambertW R x.1 x.2

/-- **Supremum of the final susceptible fraction.** For `R̄ > 0`, `S*` is the least upper bound of
`Φ(S, I)` over the states `(S, I) ∈ 𝒳` with `I > 0`; it is not attained there
(`finalSusceptible_lt_herdImmunity`).

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.1, Lemma 2.1 and Property 2.1 (v). -/
theorem isLUB_finalSusceptible {R : ℝ} (hR : 0 < R) :
    IsLUB ((fun x : ℝ × ℝ => finalSusceptible R x.1 x.2) '' {x | x ∈ stateSpace ∧ 0 < x.2})
      (herdImmunity R) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact finalSusceptible_le_herdImmunity hR hx.1
  set s := herdImmunity R with hs
  have hs0 : 0 < s := herdImmunity_pos hR
  have hs1 : s ≤ 1 := herdImmunity_le_one R
  let γ : ℝ → ℝ × ℝ := fun η => (s * (1 - η), s * η)
  have hγc : Continuous γ := by fun_prop
  have hmaps : MapsTo γ (Icc 0 1) stateSpace := fun η hη =>
    ⟨mul_nonneg hs0.le (by linarith [hη.2]), mul_nonneg hs0.le hη.1, by
      change s * (1 - η) + s * η ≤ 1
      linarith⟩
  have hcont := ((continuousOn_finalSusceptible hR).comp hγc.continuousOn hmaps) 0
    ⟨le_rfl, zero_le_one⟩
  have hγ0 : γ 0 = (s, 0) := by simp [γ]
  have hlim : Tendsto (fun η => finalSusceptible R (γ η).1 (γ η).2) (𝓝[>] 0) (𝓝 s) := by
    have ht := hcont.tendsto
    simp only [Function.comp_def, hγ0] at ht
    rw [finalSusceptible_herdImmunity hR] at ht
    exact ht.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
  refine le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun η hη => ?_)
  exact hb ⟨γ η, ⟨hmaps ⟨hη.1.le, hη.2.le⟩, mul_pos hs0 hη.1⟩, rfl⟩

/-- **A near-maximal final susceptible fraction forces a state near herd immunity.** For `R̄ > 0`
and every `η > 0` there is `κ > 0` such that every `x ∈ 𝒳` with `Φ(x) > S* - κ` lies at distance
less than `η` from `(S*, 0)` (distances of `ℝ × ℝ`, the maximum of the coordinate distances).

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 3, Lemma 3.1 (ii), and Section 2.2, Corollary 2.1 (ii). -/
theorem exists_dist_lt_of_herdImmunity_sub_lt {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ κ > 0, ∀ x ∈ stateSpace, herdImmunity R - κ < finalSusceptible R x.1 x.2 →
      dist x (herdImmunity R, 0) < η := by
  set K := stateSpace ∩ {x | η ≤ dist x (herdImmunity R, 0)} with hKdef
  have hK : IsCompact K :=
    isCompact_stateSpace.inter_right (isClosed_le continuous_const (continuous_id.dist
      continuous_const))
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hc
    have hxK : x ∈ K := ⟨hx, not_lt.1 hc⟩
    rw [he] at hxK
    exact hxK
  obtain ⟨y, hyK, hmax⟩ :=
    hK.exists_isMaxOn hne ((continuousOn_finalSusceptible hR).mono inter_subset_left)
  have hy : finalSusceptible R y.1 y.2 < herdImmunity R := by
    refine lt_of_le_of_ne (finalSusceptible_le_herdImmunity hR hyK.1) fun he => ?_
    have hyeq := eq_of_finalSusceptible_eq_herdImmunity hR hyK.1 he
    have h2 := hyK.2
    simp only [mem_ofPred_eq, Prod.mk.eta] at h2 hyeq
    rw [hyeq, dist_self] at h2
    linarith
  refine ⟨herdImmunity R - finalSusceptible R y.1 y.2, by linarith, fun x hx hgt => ?_⟩
  by_contra hc
  have hxy : finalSusceptible R x.1 x.2 ≤ finalSusceptible R y.1 y.2 := hmax ⟨hx, not_lt.1 hc⟩
  linarith

/-! ### Final size of the uncontrolled epidemic -/

private theorem firstIntegral_eq_of_finalSizeInvariant_eq {R S I S' I' : ℝ} (hR : 0 < R)
    (hS' : 0 < S') (hS : 0 < S) (h : finalSizeInvariant R S' I' = finalSizeInvariant R S I) :
    firstIntegral R S' I' = firstIntegral R S I := by
  unfold finalSizeInvariant at h
  unfold firstIntegral
  have e : R * R⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
  have h1 : Real.log S' + -(R * (S' + I')) = Real.log S + -(R * (S + I)) := by
    have hm := congrArg (fun z => R * z) h
    linarith [show R * R⁻¹ * Real.log S' = Real.log S' by rw [e, one_mul],
      show R * R⁻¹ * Real.log S = Real.log S by rw [e, one_mul]]
  have := congrArg Real.exp h1
  rwa [Real.exp_add, Real.exp_add, Real.exp_log hS', Real.exp_log hS] at this

/-- The final-size limit of `SIRSingleSwitchIntervention.tendsto_finalSusceptible_of_isSolution`,
transferred to the integral form `IsSolution 1 1 (fun _ => Rmax) S I` by restarting at time `1`,
together with `I(τ) → 0` from `IsSolution.tendsto_final_size`. -/
private theorem tendsto_of_isSolution {Rmax : ℝ} {S I : ℝ → ℝ} (hR : 0 < Rmax)
    (h : IsSolution 1 1 (fun _ => Rmax) S I) (h0 : (S 0, I 0) ∈ stateSpace) (hI : 0 < I 0) :
    Tendsto S atTop (𝓝 (finalSusceptible Rmax (S 0) (I 0))) ∧ Tendsto I atTop (𝓝 0) := by
  have hC := toICU_const h
  obtain ⟨hS0, -, -⟩ := h0
  simp only at hS0
  rcases eq_or_lt_of_le hS0 with hz | hpos
  · have hSt : ∀ t, 0 ≤ t → S t = 0 := fun t ht => by
      rw [hC.s_eq_mul_exp admissible_zero ht, ← hz, zero_mul]
    have hIt : ∀ t, 0 ≤ t → I t = I 0 * Real.exp (-t) := fun t ht => by
      rw [hC.i_eq_mul_exp admissible_zero ht]
      congr 2
      rw [intervalIntegral.integral_congr (g := fun _ => (-1 : ℝ)) fun τ hτ => ?_]
      · simp
      · rw [uIcc_of_le ht] at hτ
        simp [hSt τ hτ.1]
    refine ⟨?_, ?_⟩
    · have hΦ : finalSusceptible Rmax (S 0) (I 0) = 0 := by
        simp [finalSusceptible_eq_lambertW, ← hz, lambertW_zero]
      rw [hΦ]
      exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨0, fun t ht => (hSt t ht).symm⟩)
    · have ht : Tendsto (fun t => I 0 * Real.exp (-t)) atTop (𝓝 (I 0 * 0)) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.const_mul _
      rw [mul_zero] at ht
      exact ht.congr' (eventually_atTop.2 ⟨0, fun t ht => (hIt t ht).symm⟩)
  have hS1 : 0 < S 1 := by
    rw [hC.s_eq_mul_exp admissible_zero zero_le_one]
    exact mul_pos hpos (Real.exp_pos _)
  have hI1 : 0 < I 1 := hC.i_pos admissible_zero hI zero_le_one
  have hsir := toSIR (S 1 + I 1) h
  have hR0 : (fun t => S 1 + I 1 - S (1 + t) - I (1 + t)) 0 = 0 := by simp
  have hS1' : 0 < (fun t => S (1 + t)) 0 := by simpa using hS1
  have hI1' : 0 < (fun t => I (1 + t)) 0 := by simpa using hI1
  have hlimS := tendsto_finalSusceptible_of_isSolution hsir one_pos hR hS1' hI1' hR0.ge
  obtain ⟨-, -, -, hlimI, -⟩ := hsir.tendsto_final_size (by positivity) one_pos zero_le_one
    hS1'.le hI1'.le hR0.ge
  have hcons := h.finalSizeInvariant_eq_of_eqOn one_ne_zero (c := Rmax) hR.ne' le_rfl
    zero_le_one (fun _ _ => rfl) hpos
  have hfi : firstIntegral Rmax (S 1) (I 1) = firstIntegral Rmax (S 0) (I 0) :=
    firstIntegral_eq_of_finalSizeInvariant_eq hR hS1 hpos
      (by simpa [basicReproductionNumber] using hcons)
  have hback : Tendsto (fun t : ℝ => t + -1) atTop atTop := tendsto_atTop_add_const_right _ _
    tendsto_id
  refine ⟨?_, ?_⟩
  · have hΦ : finalSusceptible Rmax (S (1 + 0)) (I (1 + 0)) =
        finalSusceptible Rmax (S 0) (I 0) := by
      rw [add_zero]
      exact congrArg (finalSusceptibleOfFirstIntegral Rmax) hfi
    rw [hΦ] at hlimS
    refine (hlimS.comp hback).congr fun t => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  · refine (hlimI.comp hback).congr fun t => ?_
    simp only [Function.comp_apply]
    congr 1
    ring

/-- **Infectious peak of the uncontrolled normalized SIR model.** Let `(S, I)` solve
`Ṡ = -R S I`, `İ = R S I - I` from a state in `𝒳` with `I(0) > 0`. If `1 < R S(0)`, then
necessarily `R > 0`, there is a time `t ≥ 0` at which `S(t) = 1 / R`, and `I(t)` is the global
maximum of `I` on `[0, ∞)`, with

`I(t) = I(0) + S(0) - R⁻¹ (1 + log (R S(0)))`.

The positive-infection hypothesis makes explicit the nontrivial epidemic case: with `I(0) = 0`,
the state is constant and never reaches `S = 1 / R`. The source assumes throughout that
“Susceptible `S(τ)` and infectious `I(τ)` are positive” and takes
`(S(0), I(0)) = (1 - ε, ε)` with `0 < ε ≪ 1`.

`Domains.Biology.SIRPeak.peak_and_timeChange` states the same peak-height formula for the SIR
module's `MathlibExt.Biology.Epidemiology.SIR.IsSolution` trajectories, together with a time-change
representation and a characterization of all peak times.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
Automatica 144 (2022), 110496, Section 2.1, Eq. (2). -/
theorem exists_infected_peak {R : ℝ} {S I : ℝ → ℝ}
    (h : IsSolution 1 1 (fun _ => R) S I) (h0 : (S 0, I 0) ∈ stateSpace) (hI : 0 < I 0)
    (hRS : 1 < R * S 0) :
    ∃ t, 0 ≤ t ∧ S t = R⁻¹ ∧
      I t = I 0 + S 0 - R⁻¹ * (1 + Real.log (R * S 0)) ∧
      ∀ u, 0 ≤ u → I u ≤ I t := by
  have hR : 0 < R := by
    by_contra hR
    have : R ≤ 0 := not_lt.1 hR
    nlinarith [mul_nonpos_of_nonpos_of_nonneg this h0.1]
  have hS0 : 0 < S 0 := by
    by_contra hS
    have : S 0 ≤ 0 := not_lt.1 hS
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hR.le this]
  have hS1 : S 0 ≤ 1 := by linarith [h0.2.2, h0.2.1]
  have hR1 : 1 < R :=
    hRS.trans_le (by simpa using mul_le_mul_of_nonneg_left hS1 hR.le)
  have hSinv : R⁻¹ < S 0 := by
    have : 1 < S 0 * R := by simpa [mul_comm] using hRS
    simpa [one_div] using (div_lt_iff₀ hR).2 this
  have hherd : herdImmunity R = R⁻¹ := by
    unfold herdImmunity
    exact min_eq_right ((inv_lt_one₀ hR).2 hR1).le
  have hΦ : finalSusceptible R (S 0) (I 0) < R⁻¹ := by
    rw [← hherd]
    exact finalSusceptible_lt_herdImmunity hR h0 hI
  have hlim := (tendsto_of_isSolution hR h h0 hI).1
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hΦ))
  set T' := max T 0
  have hST' : S T' < R⁻¹ := hT T' (le_max_left _ _)
  have hcont : ContinuousOn S (Icc 0 T') :=
    h.continuousOn_susceptible.mono Icc_subset_Ici_self
  have himg : R⁻¹ ∈ S '' Icc 0 T' :=
    intermediate_value_Icc' (le_max_right T 0) hcont ⟨hST'.le, hSinv.le⟩
  obtain ⟨t, ht, hSt⟩ := himg
  have hcons := h.finalSizeInvariant_eq_of_eqOn one_ne_zero (c := R) hR.ne' le_rfl ht.1
    (fun _ _ => rfl) hS0
  simp only [basicReproductionNumber, div_one, mul_one] at hcons
  have hpeak : I t = I 0 + S 0 - R⁻¹ * (1 + Real.log (R * S 0)) := by
    have hc := hcons
    unfold finalSizeInvariant at hc
    rw [hSt, Real.log_inv] at hc
    rw [Real.log_mul hR.ne' hS0.ne']
    linear_combination hc
  refine ⟨t, ht.1, hSt, hpeak, fun u hu => ?_⟩
  have hC := toICU_const h
  have hSu : 0 < S u := hC.s_pos admissible_zero hS0 hu
  have hconsu := h.finalSizeInvariant_eq_of_eqOn one_ne_zero (c := R) hR.ne' le_rfl hu
    (fun _ _ => rfl) hS0
  simp only [basicReproductionNumber, div_one, mul_one] at hconsu
  have hlevel := ICUConstrainedSIR.level_le (inv_pos.2 hR) hSu
    (finalSizeInvariant R (S 0) (I 0))
  unfold finalSizeInvariant at hcons hconsu hlevel
  rw [hSt] at hcons
  linarith

/-! ### Stability of the herd-immunity equilibrium set -/

private theorem envelope {Rmax : ℝ} {S I : ℝ → ℝ} (hR : 0 < Rmax)
    (h : IsSolution 1 1 (fun _ => Rmax) S I) (h0 : (S 0, I 0) ∈ stateSpace) {t : ℝ}
    (ht : 0 ≤ t) :
    finalSusceptible Rmax (S 0) (I 0) ≤ S t ∧ S t ≤ S 0 ∧ 0 ≤ I t ∧ S t + I t ≤ S 0 + I 0 := by
  have hC := toICU_const h
  have hS0 : 0 ≤ S 0 := h0.1
  have hI0 : 0 ≤ I 0 := h0.2.1
  have hle : ∀ τ, 0 ≤ τ → S τ ≤ S 0 := fun τ hτ => hC.s_le admissible_zero hR.le hS0 hI0 hτ
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t, I τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ => hC.i_nonneg admissible_zero hI0 hτ.1
  have hadd := hC.add_eq admissible_zero ht
  refine ⟨?_, hle t ht, hC.i_nonneg admissible_zero hI0 ht, by linarith⟩
  rcases eq_or_lt_of_le hI0 with hz | hIpos
  · rw [(eq_of_infected_zero h hz.symm ht).1, ← hz]
    exact finalSusceptible_zero_le hR hS0
  rcases eq_or_lt_of_le hS0 with hz | hSpos
  · rw [hC.s_eq_mul_exp admissible_zero ht, ← hz, zero_mul]
    simp [finalSusceptible_eq_lambertW, lambertW_zero]
  have hanti := hC.strictAntiOn_s admissible_zero hR hSpos hIpos
  refine le_of_tendsto (tendsto_of_isSolution hR h h0 hIpos).1
    (eventually_atTop.2 ⟨t, fun τ hτ => ?_⟩)
  exact hanti.antitoneOn (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hτ)) hτ

private theorem mem_stableEquilibria_stateSpace {Rmax : ℝ} {e : ℝ × ℝ}
    (he : e ∈ stableEquilibria Rmax) : e ∈ stateSpace :=
  ⟨he.1, he.2.2.symm ▸ le_rfl, by rw [he.2.2, add_zero]; exact he.2.1.trans (herdImmunity_le_one _)⟩

private theorem uniform_stable {Rmax ε : ℝ} (hR : 0 < Rmax) (hε : 0 < ε) :
    ∃ δ > 0, ∀ e ∈ stableEquilibria Rmax, ∀ S I : ℝ → ℝ, IsSolution 1 1 (fun _ => Rmax) S I →
      (S 0, I 0) ∈ stateSpace → dist (S 0, I 0) e < δ → ∀ t, 0 ≤ t → dist (S t, I t) e < ε := by
  have huc := isCompact_stateSpace.uniformContinuousOn_of_continuous
    (continuousOn_finalSusceptible hR)
  obtain ⟨δ₁, hδ₁, H⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by linarith)
  refine ⟨min δ₁ (ε / 4), lt_min hδ₁ (by linarith), fun e he S I h h0 hd t ht => ?_⟩
  have heX := mem_stableEquilibria_stateSpace he
  have hΦe : finalSusceptible Rmax e.1 e.2 = e.1 := by
    rw [he.2.2]
    exact finalSusceptible_zero_of_mul_le hR he.1
      ((mul_le_mul_of_nonneg_left he.2.1 hR.le).trans (mul_herdImmunity_le_one hR))
  have hclose := H _ h0 e heX (hd.trans_le (min_le_left _ _))
  rw [hΦe, Real.dist_eq, abs_lt] at hclose
  have hd' := hd.trans_le (min_le_right _ _)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hd'
  simp only at hclose hd'
  obtain ⟨h1, h2, h3, h4⟩ := envelope hR h h0 ht
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt, he.2.2]
  simp only
  have he2 : e.2 = 0 := he.2.2
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **The herd-immunity equilibrium set is stable.** For `R̄ > 0`, `𝒳_s^st` is `ε`-`δ` stable for
`Ṡ = -R̄ S I`, `İ = R̄ S I - I`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2, Theorem 2.1, and Appendix 2, proof of Theorem 2.1. -/
theorem isStableSet_stableEquilibria {Rmax : ℝ} (hR : 0 < Rmax) :
    IsStableSet Rmax (stableEquilibria Rmax) := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := uniform_stable hR hε
  refine ⟨δ, hδ, fun S I h h0 hδ0 t ht => ?_⟩
  obtain ⟨e, he, hd⟩ := mem_thickening_iff.1 hδ0
  exact mem_thickening_iff.2 ⟨e, he, H e he S I h h0 hd t ht⟩

/-- **Each herd-immunity equilibrium is stable.** For `R̄ > 0` and every `p ∈ 𝒳_s^st`, the
singleton `{p}` is `ε`-`δ` stable for `Ṡ = -R̄ S I`, `İ = R̄ S I - I`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2, Corollary 2.1 (ii), and Appendix 2, proof of Theorem 2.1
(local `ε`-`δ` stability of each `x̄ ∈ 𝒳_s^st`). -/
theorem isStableSet_singleton {Rmax : ℝ} {p : ℝ × ℝ} (hR : 0 < Rmax)
    (hp : p ∈ stableEquilibria Rmax) : IsStableSet Rmax {p} := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := uniform_stable hR hε
  refine ⟨δ, hδ, fun S I h h0 hδ0 t ht => ?_⟩
  rw [thickening_singleton] at hδ0 ⊢
  exact H p hp S I h h0 hδ0 t ht

/-- **The herd-immunity equilibrium set attracts.** For `R̄ > 0`, every solution of
`Ṡ = -R̄ S I`, `İ = R̄ S I - I` starting in `𝒳` but not in `𝒳_s^un` approaches `𝒳_s^st`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2, Theorem 2.1, and Appendix 2, proof of Theorem 2.1. -/
theorem isAttractiveSet_stableEquilibria {Rmax : ℝ} (hR : 0 < Rmax) :
    IsAttractiveSet Rmax (stateSpace \ unstableEquilibria Rmax) (stableEquilibria Rmax) := by
  intro S I h ⟨h0, hnu⟩ ε hε
  rcases eq_or_lt_of_le h0.2.1 with hI | hI
  · have hS1 : S 0 ≤ herdImmunity Rmax := by
      by_contra hc
      exact hnu ⟨not_le.1 hc, by linarith [h0.2.2, hI], hI.symm⟩
    refine eventually_atTop.2 ⟨0, fun t ht => ?_⟩
    obtain ⟨hSt, hIt⟩ := eq_of_infected_zero h hI.symm ht
    refine mem_thickening_iff.2 ⟨(S 0, 0), ⟨h0.1, hS1, rfl⟩, ?_⟩
    rw [hSt, hIt, dist_self]
    exact hε
  · obtain ⟨hS, hIl⟩ := tendsto_of_isSolution hR h h0 hI
    have hmem : (finalSusceptible Rmax (S 0) (I 0), (0 : ℝ)) ∈ stableEquilibria Rmax :=
      ⟨finalSusceptible_nonneg _ hR h0.1, finalSusceptible_le_herdImmunity hR h0, rfl⟩
    exact ((hS.prodMk_nhds hIl).eventually (ball_mem_nhds _ hε)).mono fun t ht =>
      mem_thickening_iff.2 ⟨_, hmem, ht⟩

/-- **Asymptotic stability of the herd-immunity equilibrium set.** Let `R̄ > 0` and consider the
uncontrolled normalized SIR model `Ṡ = -R̄ S I`, `İ = R̄ S I - I` on
`𝒳 = {(S, I) : S ≥ 0, I ≥ 0, S + I ≤ 1}`. With `S* = min {1, 1 / R̄}`, let

* `𝒳_s^st = {(S̄, 0) : 0 ≤ S̄ ≤ S*}` be `stableEquilibria R̄`, and
* `𝒳_s^un = {(S̄, 0) : S* < S̄ ≤ 1}` be `unstableEquilibria R̄`.

Then `𝒳_s^st` is stable (`IsStableSet`) and attracts every trajectory starting in
`𝒳 \ 𝒳_s^un` (`IsAttractiveSet`); that conjunction is
`IsAsymptoticallyStableSet R̄ (𝒳 \ 𝒳_s^un) 𝒳_s^st`. Thus the theorem's stated domain includes every
state in `𝒳` except the disease-free equilibria above the herd-immunity threshold.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
Automatica 144 (2022), 110496, Section 2.2, Theorem 1, and the Appendix (proof of Theorem 1);
Theorem 2.1 and Appendix 2 in arXiv:2111.05652v1. -/
theorem isAsymptoticallyStableSet_stableEquilibria {Rmax : ℝ} (hR : 0 < Rmax) :
    IsAsymptoticallyStableSet Rmax (stateSpace \ unstableEquilibria Rmax)
      (stableEquilibria Rmax) :=
  ⟨isStableSet_stableEquilibria hR, isAttractiveSet_stableEquilibria hR⟩

private theorem not_isStableSet_of_lt {Rmax : ℝ} {A : Set (ℝ × ℝ)} {a : ℝ × ℝ} (hR : 0 < Rmax)
    (hA : ∀ x ∈ A, x.2 = 0) (ha : a ∈ A) (ha1 : herdImmunity Rmax < a.1) (ha2 : a.1 ≤ 1) :
    ¬ IsStableSet Rmax A := by
  set s := herdImmunity Rmax with hsdef
  have hs0 : 0 < s := herdImmunity_pos hR
  have hsinv : s = Rmax⁻¹ := herdImmunity_of_lt_one (by linarith)
  set c := a.1 - s - s * Real.log (a.1 / s) with hcdef
  have hc : 0 < c := by
    have hne : a.1 / s ≠ 1 := fun h => by
      rw [div_eq_one_iff_eq hs0.ne'] at h
      linarith
    have hl := Real.log_lt_sub_one_of_pos (div_pos (hs0.trans ha1) hs0) hne
    have : s * Real.log (a.1 / s) < s * (a.1 / s - 1) := mul_lt_mul_of_pos_left hl hs0
    rw [mul_sub, mul_div_cancel₀ _ hs0.ne', mul_one] at this
    linarith
  intro hst
  obtain ⟨δ, hδ, H⟩ := hst c hc
  set η := min (δ / 2) ((a.1 - s) / 2) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  have hηs : η < a.1 - s := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨S, I, h, hS0, hI0⟩ := exists_isSolution Rmax (S₀ := a.1 - η) (by linarith) hη0.le
  have h0 : (S 0, I 0) ∈ stateSpace := by
    rw [hS0, hI0]
    exact ⟨by linarith, hη0.le, by simp only; linarith⟩
  have hδ0 : (S 0, I 0) ∈ thickening δ A := by
    refine mem_thickening_iff.2 ⟨a, ha, ?_⟩
    rw [hS0, hI0, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hA a ha]
    simp only [sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos hη0, max_self]
    exact hηδ
  have hlt := finalSusceptible_lt_herdImmunity hR h0 (by rw [hI0]; exact hη0)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_of_isSolution hR h h0
    (by rw [hI0]; exact hη0)).1.eventually (gt_mem_nhds hlt))
  set T' := max T 0
  have hT' : S T' < s := hT T' (le_max_left _ _)
  have hcont : ContinuousOn S (Icc 0 T') :=
    h.continuousOn_susceptible.mono Icc_subset_Ici_self
  obtain ⟨t, ht, hSt⟩ := intermediate_value_Icc' (le_max_right T 0) hcont
    ⟨hT'.le, by rw [hS0]; linarith⟩
  have hcons := h.finalSizeInvariant_eq_of_eqOn one_ne_zero (c := Rmax) hR.ne' le_rfl ht.1
    (fun _ _ => rfl) (by rw [hS0]; linarith)
  simp only [basicReproductionNumber, div_one, mul_one] at hcons
  unfold finalSizeInvariant at hcons
  rw [hSt, hS0, hI0, ← hsinv] at hcons
  have hlog : Real.log (a.1 - η) ≤ Real.log a.1 := Real.log_le_log (by linarith) (by linarith)
  have hIt : c ≤ I t := by
    rw [hcdef, Real.log_div (by linarith) hs0.ne']
    nlinarith
  obtain ⟨z, hz, hzd⟩ := mem_thickening_iff.1 (H S I h h0 hδ0 t ht.1)
  have h2 : dist (I t) z.2 ≤ dist (S t, I t) z := le_max_right _ _
  rw [hA z hz, Real.dist_eq, sub_zero] at h2
  linarith [le_abs_self (I t)]

/-- **Disease-free states beyond herd immunity are unstable.** For `R̄ > 0` and every
`p ∈ 𝒳_s^un`, the singleton `{p}` is not `ε`-`δ` stable for `Ṡ = -R̄ S I`, `İ = R̄ S I - I`:
a small introduction of infection carries `S` below `S*` (`p` itself is an equilibrium by
`isSolution_const`).

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2, Corollary 2.1 (iv), and Appendix 2, proof of Theorem 2.1. -/
theorem not_isStableSet_singleton_of_mem_unstableEquilibria {Rmax : ℝ} {p : ℝ × ℝ}
    (hR : 0 < Rmax) (hp : p ∈ unstableEquilibria Rmax) : ¬ IsStableSet Rmax {p} :=
  not_isStableSet_of_lt hR (fun x hx => by rw [mem_singleton_iff.1 hx]; exact hp.2.2)
    (mem_singleton p) hp.1 hp.2.1

/-- **Uniqueness of the asymptotically stable equilibrium set.** Let `R̄ > 0` and let `A` be a
closed set of disease-free states. Then `A` is asymptotically stable for `Ṡ = -R̄ S I`,
`İ = R̄ S I - I` with domain of attraction `𝒳 \ 𝒳_s^un` if and only if `A = 𝒳_s^st`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2, Theorem 2.1 (the unique asymptotically stable set), and
Appendix 2, proof of Theorem 2.1 (smallest attractive and largest stable equilibrium set). -/
theorem isAsymptoticallyStableSet_iff {Rmax : ℝ} {A : Set (ℝ × ℝ)} (hR : 0 < Rmax)
    (hA : IsClosed A) (hAd : A ⊆ diseaseFreeStates) :
    IsAsymptoticallyStableSet Rmax (stateSpace \ unstableEquilibria Rmax) A ↔
      A = stableEquilibria Rmax := by
  refine ⟨fun ⟨hst, hat⟩ => Subset.antisymm (fun a ha => ?_) (fun e he => ?_), ?_⟩
  · obtain ⟨ha0, ha1, ha2⟩ := hAd ha
    refine ⟨ha0, not_lt.1 fun hgt => ?_, ha2⟩
    exact not_isStableSet_of_lt hR (fun x hx => (hAd hx).2.2) ha hgt ha1 hst
  · have heX := mem_stableEquilibria_stateSpace he
    have hnu : e ∉ unstableEquilibria Rmax := fun hu => absurd hu.1 (not_lt.2 he.2.1)
    have hee : ((e.1, 0) : ℝ × ℝ) = e := Prod.ext rfl he.2.2.symm
    rw [← hA.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hD : ((fun _ : ℝ => e.1) 0, (fun _ : ℝ => (0 : ℝ)) 0) ∈
        stateSpace \ unstableEquilibria Rmax := by
      simp only
      rw [hee]
      exact ⟨heX, hnu⟩
    obtain ⟨t, ht⟩ := (hat _ _ (isSolution_const Rmax e.1) hD ε hε).exists
    obtain ⟨a, ha, hd⟩ := mem_thickening_iff.1 ht
    rw [hee] at hd
    exact ⟨a, ha, hd⟩
  · rintro rfl
    exact isAsymptoticallyStableSet_stableEquilibria hR

private theorem not_isAttractiveSet_of_ne {Rmax δ : ℝ} {p q : ℝ × ℝ} (hqX : q ∈ stateSpace)
    (hq2 : q.2 = 0) (hqd : dist q p < δ) (hqp : q ≠ p) :
    ¬ IsAttractiveSet Rmax (stateSpace ∩ ball p δ) {p} := by
  intro hat
  have hee : ((q.1, 0) : ℝ × ℝ) = q := Prod.ext rfl hq2.symm
  have hD : ((fun _ : ℝ => q.1) 0, (fun _ : ℝ => (0 : ℝ)) 0) ∈ stateSpace ∩ ball p δ := by
    simp only
    rw [hee]
    exact ⟨hqX, hqd⟩
  obtain ⟨t, ht⟩ := (hat _ _ (isSolution_const Rmax q.1) hD (dist q p) (dist_pos.2 hqp)).exists
  rw [thickening_singleton, mem_ball] at ht
  rw [hee] at ht
  exact lt_irrefl _ ht

/-- **No herd-immunity equilibrium attracts on its own.** For every real `R̄`, every
`p ∈ 𝒳_s^st` and every `δ > 0`, the singleton `{p}` does not attract the states of `𝒳` at
distance less than `δ` from `p`: nearby disease-free states are equilibria different from `p`.
So no single equilibrium of `𝒳_s^st` is asymptotically stable with a domain of attraction
containing a relative neighbourhood of `p` in `𝒳`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 2.2, Corollary 2.1 (ii), and Appendix 2, Remark 5.1. -/
theorem not_isAttractiveSet_singleton {Rmax δ : ℝ} {p : ℝ × ℝ} (hp : p ∈ stableEquilibria Rmax)
    (hδ : 0 < δ) : ¬ IsAttractiveSet Rmax (stateSpace ∩ ball p δ) {p} := by
  have hp1 : p.1 ≤ 1 := hp.2.1.trans (herdImmunity_le_one _)
  have hp0 : 0 ≤ p.1 := hp.1
  set m := min δ (1 / 2) / 2 with hmdef
  have hm0 : 0 < m := by positivity
  have hmδ : m < δ := by
    have := min_le_left δ (1 / 2)
    linarith
  have hm4 : m ≤ 1 / 4 := by
    have := min_le_right δ (1 / 2)
    linarith
  have hdist : ∀ x : ℝ, dist ((x, 0) : ℝ × ℝ) p = |x - p.1| := fun x => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp.2.2, sub_zero, abs_zero,
      max_eq_left (abs_nonneg _)]
  rcases lt_or_ge p.1 (1 / 2) with hlt | hge
  · refine not_isAttractiveSet_of_ne (q := (p.1 + m, 0))
      ⟨by simp only; linarith, le_rfl, by simp only; linarith⟩ rfl ?_ ?_
    · rw [hdist, add_sub_cancel_left, abs_of_pos hm0]
      exact hmδ
    · intro he
      have := congrArg Prod.fst he
      simp only at this
      linarith
  · refine not_isAttractiveSet_of_ne (q := (p.1 - m, 0))
      ⟨by simp only; linarith, le_rfl, by simp only; linarith⟩ rfl ?_ ?_
    · rw [hdist, sub_sub_cancel_left, abs_neg, abs_of_pos hm0]
      exact hmδ
    · intro he
      have := congrArg Prod.fst he
      simp only at this
      linarith

/-! ### Final size under finite-time social distancing -/

/-- **Steady-state upper bound under social distancing.** Let `0 < Rmin ≤ Rmax`, `τf ≥ 0` and
`ℛ ∈ Ω_ℛ = controlSet Rmin Rmax τs τf`, and let `(S, I)` solve `Ṡ = -ℛ(τ) S I`,
`İ = ℛ(τ) S I - I` on `[0, ∞)` from a state `(S(0), I(0)) ∈ 𝒳` with `I(0) > 0`, for instance
`(1 - ε, ε)` with `0 < ε < 1`. Then the prevalence is still positive at `τf`, the state at `τf`
lies in `𝒳`, `I(τ) → 0`, `S(τ) → S_∞ = Φ(S(τf), I(τf))` (with `Φ` for `R̄ = Rmax`), and
`S_∞ < S*`; so the final size `1 - S_∞` exceeds `1 - S*`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 3, Lemma 3.1 (i). -/
theorem tendsto_finalSusceptible_of_mem_controlSet {Rmin Rmax τs τf : ℝ} {ρ S I : ℝ → ℝ}
    (hRmin : 0 < Rmin) (hle : Rmin ≤ Rmax) (hτf : 0 ≤ τf) (hρ : ρ ∈ controlSet Rmin Rmax τs τf)
    (h : IsSolution 1 1 ρ S I) (h0 : (S 0, I 0) ∈ stateSpace) (hI : 0 < I 0) :
    0 < I τf ∧ (S τf, I τf) ∈ stateSpace ∧
      Tendsto S atTop (𝓝 (finalSusceptible Rmax (S τf) (I τf))) ∧ Tendsto I atTop (𝓝 0) ∧
      finalSusceptible Rmax (S τf) (I τf) < herdImmunity Rmax := by
  have hR : 0 < Rmax := hRmin.trans_le hle
  obtain ⟨hm, hb⟩ := bounds_of_mem_controlSet hρ hR hle
  have hA := isAdmissible hm hb
  have hC := toICU (u := fun t => Rmax - ρ t) h fun _ => rfl
  have hIf : 0 < I τf := hC.i_pos hA hI hτf
  have hX := mem_stateSpace hR hle hρ h h0 hτf
  have hout := ((mem_controlSet_iff hR).1 hρ).2.2
  have hsh := shift h hτf fun t ht => hout t fun hm => absurd hm.2 (not_le.2 ht)
  obtain ⟨h1, h2⟩ := tendsto_of_isSolution hR hsh (by simpa using hX) (by simpa using hIf)
  simp only [add_zero] at h1
  have hback : Tendsto (fun t => t + -τf) atTop atTop := tendsto_atTop_add_const_right _ _
    tendsto_id
  refine ⟨hIf, hX, ?_, ?_, finalSusceptible_lt_herdImmunity hR hX hIf⟩
  · refine (h1.comp hback).congr fun t => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  · refine (h2.comp hback).congr fun t => ?_
    simp only [Function.comp_apply]
    congr 1
    ring

/-- **The minimal final size needs a quasi-steady state at the end of distancing.** Let
`0 < Rmin ≤ Rmax`. For every `η > 0` there is `κ > 0` such that, for every `τs`, every `τf ≥ 0`,
every `ℛ ∈ Ω_ℛ = controlSet Rmin Rmax τs τf` and every solution `(S, I)` of
`Ṡ = -ℛ(τ) S I`, `İ = ℛ(τ) S I - I` from `(S(0), I(0)) ∈ 𝒳` with `I(0) > 0`, if
`S_∞ = Φ(S(τf), I(τf)) > S* - κ`, then `(S(τf), I(τf))` lies at distance less than `η` from
`(S*, 0)`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
*Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*,
arXiv:2111.05652v1 (2021), Section 3, Lemma 3.1 (ii). -/
theorem dist_lt_of_herdImmunity_sub_lt {Rmin Rmax η : ℝ} (hRmin : 0 < Rmin) (hle : Rmin ≤ Rmax)
    (hη : 0 < η) :
    ∃ κ > 0, ∀ τs τf : ℝ, ∀ ρ S I : ℝ → ℝ, 0 ≤ τf → ρ ∈ controlSet Rmin Rmax τs τf →
      IsSolution 1 1 ρ S I → (S 0, I 0) ∈ stateSpace → 0 < I 0 →
        herdImmunity Rmax - κ < finalSusceptible Rmax (S τf) (I τf) →
          dist (S τf, I τf) (herdImmunity Rmax, 0) < η := by
  obtain ⟨κ, hκ, H⟩ := exists_dist_lt_of_herdImmunity_sub_lt (hRmin.trans_le hle) hη
  exact ⟨κ, hκ, fun τs τf ρ S I hτf hρ h h0 hI hgt =>
    H _ (tendsto_finalSusceptible_of_mem_controlSet hRmin hle hτf hρ h h0 hI).2.1 hgt⟩

end Domains.Biology.Epidemiology.HerdImmunityFinalSize
