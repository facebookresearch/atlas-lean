/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp


/-!
# Cahn–Hilliard mass and energy balances for tumor growth

Smooth domains and the no-flux divergence-theorem hypothesis, the Ginzburg–Landau energy
density and energy, diffusive and conservative fluxes, dissipation density, and classical
no-flux solutions. The mass and energy balances are proved for the source-driven
tumor-growth model.

Sources: M. Fritz, "Tumor evolution models of phase-field type with nonlocal effects and
angiogenesis", Bull. Math. Biol. 85 (2023), 44, Section 2.1, Equations 2.1–2.2,
https://doi.org/10.1007/s11538-023-01151-6; J. W. Cahn and J. E. Hilliard, "Free energy of a
nonuniform system. I. Interfacial free energy", J. Chem. Phys. 28 (1958), 258–267,
https://doi.org/10.1063/1.1744102.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff
open MathlibExt.Probability.FokkerPlanck (grad divergence)

namespace WantedExt.Biology.CahnHilliardTumorGrowthWanted

/-- A bounded smooth domain with its outward Euclidean unit normal. -/
def SmoothDomain {d : ℕ} (Ω : Set (Fin d → ℝ))
    (ν : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    volume (frontier Ω) = 0 ∧
    ∀ x ∈ frontier Ω, ∃ U : Set (Fin d → ℝ), ∃ r : (Fin d → ℝ) → ℝ,
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ r U ∧ r x = 0 ∧
      (∀ y ∈ U, y ∈ Ω ↔ r y < 0) ∧ grad r x ≠ 0 ∧
      ν x = (Real.sqrt (∑ i, (grad r x i) ^ 2))⁻¹ • grad r x

/-- The zero-normal-flux instance of the divergence theorem, including integrability. -/
def NoFluxDivergenceTheorem {d : ℕ} (Ω : Set (Fin d → ℝ))
    (ν : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∀ F : (Fin d → ℝ) → Fin d → ℝ,
    (∀ x ∈ closure Ω, ContDiffAt ℝ 1 F x) →
    IntegrableOn (divergence F) Ω →
    (∀ x ∈ frontier Ω, ∑ i, F x i * ν x i = 0) →
    ∫ x in Ω, divergence F x = 0

/-- The Ginzburg–Landau energy density `Ψ(φ) + (ε²/2) |∇φ|²`, with `|∇φ|²` the Euclidean squared
spatial gradient. -/
noncomputable def energyDensity {d : ℕ} (Ψ : ℝ → ℝ) (ε : ℝ)
    (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  Ψ (φ t x) + ε ^ 2 / 2 * ∑ i, (grad (φ t) x i) ^ 2

/-- The Ginzburg–Landau energy integrated over the domain. -/
noncomputable def energy {d : ℕ} (Ω : Set (Fin d → ℝ)) (Ψ : ℝ → ℝ) (ε : ℝ)
    (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, energyDensity Ψ ε φ t x

/-- The diffusive flux `m(φ) ∇μ`: the mobility at the phase field times the spatial gradient of
the chemical potential. -/
noncomputable def diffusiveFlux {d : ℕ} (m : ℝ → ℝ)
    (φ μ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  m (φ t x) • grad (μ t) x

/-- The conservative flux, advection minus diffusion. -/
noncomputable def conservativeFlux {d : ℕ} (m : ℝ → ℝ)
    (φ μ : ℝ → (Fin d → ℝ) → ℝ)
    (v : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  φ t x • v t x - diffusiveFlux m φ μ t x

/-- The mobility-weighted squared chemical-potential gradient `m(φ) |∇μ|²` (nonnegative where
`m(φ) ≥ 0`). -/
noncomputable def dissipationDensity {d : ℕ} (m : ℝ → ℝ)
    (φ μ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  m (φ t x) * ∑ i, (grad (μ t) x i) ^ 2

/-- Classical solution of the Cahn–Hilliard tumor-growth system on `I`: for `t ∈ I` and `x` in
the closure of `Ω`, `φ` and `μ` are `C²` and `v` is `C¹` near `(t, x)`, and `φ ∈ [0, 1]`; in
`Ω`, `∂ₜφ + div(φ v − m(φ) ∇μ) = S` and `μ = Ψ'(φ) − ε² Δφ`; on the boundary, `∇φ · ν = 0`,
`m(φ) ∇μ · ν = 0` and `v · ν = 0`; and `φ`, `S`, the energy and dissipation densities, `μ S`
and `φ v · ∇μ` are integrable on `Ω` at each `t ∈ I`. -/
def IsNoFluxSolutionOn {d : ℕ} (Ω : Set (Fin d → ℝ))
    (ν : (Fin d → ℝ) → Fin d → ℝ) (I : Set ℝ) (Ψ m : ℝ → ℝ) (ε : ℝ)
    (φ μ S : ℝ → (Fin d → ℝ) → ℝ)
    (v : ℝ → (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ closure Ω,
    ContDiffAt ℝ 2 (Function.uncurry φ) (t, x) ∧
    ContDiffAt ℝ 2 (Function.uncurry μ) (t, x) ∧
    ContDiffAt ℝ 1 (Function.uncurry v) (t, x)) ∧
  (∀ t ∈ I, ∀ x ∈ closure Ω, φ t x ∈ Icc 0 1) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    deriv (fun τ => φ τ x) t + divergence (conservativeFlux m φ μ v t) x = S t x) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    μ t x = deriv Ψ (φ t x) - ε ^ 2 * divergence (grad (φ t)) x) ∧
  (∀ t ∈ I, ∀ x ∈ frontier Ω,
    (∑ i, grad (φ t) x i * ν x i) = 0 ∧
    m (φ t x) * (∑ i, grad (μ t) x i * ν x i) = 0 ∧
    (∑ i, v t x i * ν x i) = 0) ∧
  (∀ t ∈ I,
    IntegrableOn (φ t) Ω ∧ IntegrableOn (S t) Ω ∧
    IntegrableOn (energyDensity Ψ ε φ t) Ω ∧
    IntegrableOn (dissipationDensity m φ μ t) Ω ∧
    IntegrableOn (fun x => μ t x * S t x) Ω ∧
    IntegrableOn (fun x => φ t x * ∑ i, v t x i * grad (μ t) x i) Ω)

private lemma time_derivative {d : ℕ} {φ : ℝ → (Fin d → ℝ) → ℝ}
    {t : ℝ} {x : Fin d → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x)) :
    HasDerivAt (fun s => φ s x)
      (fderiv ℝ (Function.uncurry φ) (t, x) (1, 0)) t := by
  simpa [Function.comp_def] using
    (hφ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma local_integral_derivative {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {I : Set ℝ} {φ : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ}
    (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω) (hI : IsOpen I)
    (hφ : ∀ s ∈ I, ∀ x ∈ closure Ω,
      ContDiffAt ℝ 1 (Function.uncurry φ) (s, x))
    (hint : IntegrableOn (φ t) Ω) (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ x in Ω, φ s x)
      (∫ x in Ω, deriv (fun s => φ s x) t) t := by
  obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.1 hI t ht
  let δ := a / 2
  have hδ : 0 < δ := half_pos ha
  have hsub : Icc (t - δ) (t + δ) ⊆ I := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> dsimp [δ] at * <;> linarith [hs.1, hs.2]
  let K := Icc (t - δ) (t + δ) ×ˢ closure Ω
  let φt := fun s x => fderiv ℝ (Function.uncurry φ) (s, x) (1, 0)
  have htm : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hcompact : IsCompact (closure Ω) := hbounded.isCompact_closure
  have hfinite : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2
      (lt_of_le_of_lt (measure_mono subset_closure) hcompact.measure_lt_top).ne
  have hc : ContinuousOn (Function.uncurry φ) K := fun z hz =>
    (hφ z.1 (hsub hz.1) z.2 hz.2).continuousAt.continuousWithinAt
  have hct : ContinuousOn (Function.uncurry φt) K := fun z hz =>
    ((hφ z.1 (hsub hz.1) z.2 hz.2).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const |>.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hcompact).exists_bound_of_continuousOn hct
  have hc_slice (s : ℝ) (hs : s ∈ Icc (t - δ) (t + δ)) :
      ContinuousOn (φ s) (closure Ω) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hs, hx⟩
  have hct_slice : ContinuousOn (φt t) (closure Ω) :=
    hct.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨htm, hx⟩
  have hnhds : Icc (t - δ) (t + δ) ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict Ω) (F' := φt) (bound := fun _ => C) hnhds
    (Filter.eventually_of_mem hnhds fun s hs =>
      ((hc_slice s hs).mono subset_closure).aestronglyMeasurable hΩ.measurableSet)
    hint ((hct_slice.mono subset_closure).aestronglyMeasurable hΩ.measurableSet)
    ((ae_restrict_iff' hΩ.measurableSet).2
      (Filter.Eventually.of_forall fun x hx s hs => hC (s, x) ⟨hs, subset_closure hx⟩))
    (integrable_const C)
    ((ae_restrict_iff' hΩ.measurableSet).2
      (Filter.Eventually.of_forall fun x hx s hs =>
        time_derivative (hφ s (hsub hs) x (subset_closure hx))))).2
  have heq : (∫ x in Ω, φt t x) = ∫ x in Ω, deriv (fun s => φ s x) t :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx =>
      (time_derivative (hφ t ht x (subset_closure hx))).deriv.symm
  rwa [heq] at hderiv

private lemma dissipation_nonnegative {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {m : ℝ → ℝ} {φ μ : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ}
    (hΩ : MeasurableSet Ω)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ m r)
    (hφ : ∀ x ∈ Ω, φ t x ∈ Icc 0 1) :
    0 ≤ ∫ x in Ω, dissipationDensity m φ μ t x := by
  apply integral_nonneg_of_ae
  exact (ae_restrict_iff' hΩ).2 (Filter.Eventually.of_forall fun x hx =>
    mul_nonneg (hm _ (hφ x hx)) (Finset.sum_nonneg fun i _ => sq_nonneg _))

private lemma spatial_gradient_regular {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (grad f) x := by
  apply contDiffAt_pi.2
  intro i
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private lemma mass_balance {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {ν : (Fin d → ℝ) → Fin d → ℝ} {I : Set ℝ} {Ψ m : ℝ → ℝ} {ε t : ℝ}
    {φ μ S : ℝ → (Fin d → ℝ) → ℝ} {v : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    (hΩ : SmoothDomain Ω ν) (hdiv : NoFluxDivergenceTheorem Ω ν)
    (hI : IsOpen I) (hm : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 m r)
    (hsol : IsNoFluxSolutionOn Ω ν I Ψ m ε φ μ S v) (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ x in Ω, φ s x) (∫ x in Ω, S t x) t := by
  let φt := fun x => deriv (fun s => φ s x) t
  have htime : HasDerivAt (fun s => ∫ x in Ω, φ s x) (∫ x in Ω, φt x) t :=
    local_integral_derivative hΩ.1 hΩ.2.1 hI
      (fun s hs x hx => (hsol.1 s hs x hx).1.of_le (by norm_num))
      (hsol.2.2.2.2.2 t ht).1 ht
  have hc_time : ContinuousOn φt (closure Ω) := by
    intro x hx
    have hc := ((hsol.1 t ht x hx).1.continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const (y := (1, (0 : Fin d → ℝ))))
    have hc' : ContinuousAt
        (fun y => fderiv ℝ (Function.uncurry φ) (t, y) (1, 0)) x :=
      hc.comp (continuousAt_const.prodMk continuousAt_id)
    apply hc'.continuousWithinAt.congr
    · intro y hy
      exact (time_derivative ((hsol.1 t ht y hy).1.of_le (by norm_num))).deriv
    · exact (time_derivative ((hsol.1 t ht x hx).1.of_le (by norm_num))).deriv
  have hφt_int : IntegrableOn φt Ω :=
    (hc_time.integrableOn_compact hΩ.2.1.isCompact_closure).mono_set subset_closure
  have hflux_reg : ∀ x ∈ closure Ω,
      ContDiffAt ℝ 1 (conservativeFlux m φ μ v t) x := by
    intro x hx
    have hφ := (hsol.1 t ht x hx).1.comp x (contDiffAt_const.prodMk contDiffAt_id)
    have hμ := (hsol.1 t ht x hx).2.1.comp x (contDiffAt_const.prodMk contDiffAt_id)
    have hv := (hsol.1 t ht x hx).2.2.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact ((hφ.of_le (by norm_num)).smul hv).sub
      ((hm _ (hsol.2.1 t ht x hx)).comp x (hφ.of_le (by norm_num)) |>.smul
        (spatial_gradient_regular hμ))
  have hpde : EqOn (fun x => S t x - φt x)
      (divergence (conservativeFlux m φ μ v t)) Ω := by
    intro x hx
    have h := hsol.2.2.1 t ht x hx
    dsimp [φt]
    linarith
  have hflux_int : IntegrableOn (divergence (conservativeFlux m φ μ v t)) Ω :=
    ((hsol.2.2.2.2.2 t ht).2.1.sub hφt_int).congr_fun hpde hΩ.1.measurableSet
  have hnormal : ∀ x ∈ frontier Ω, ∑ i, conservativeFlux m φ μ v t x i * ν x i = 0 := by
    intro x hx
    obtain ⟨_, hμ, hv⟩ := hsol.2.2.2.2.1 t ht x hx
    simp only [conservativeFlux, diffusiveFlux, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hμ, hv, mul_zero, sub_zero]
  have hzero := hdiv _ hflux_reg hflux_int hnormal
  have heq : (∫ x in Ω, φt x) = ∫ x in Ω, S t x := by
    calc
      (∫ x in Ω, φt x) = ∫ x in Ω, S t x - divergence (conservativeFlux m φ μ v t) x :=
        setIntegral_congr_fun hΩ.1.measurableSet fun x hx => by
          have h := hpde hx
          linarith
      _ = (∫ x in Ω, S t x) - ∫ x in Ω, divergence (conservativeFlux m φ μ v t) x :=
        integral_sub (hsol.2.2.2.2.2 t ht).2.1 hflux_int
      _ = ∫ x in Ω, S t x := by rw [hzero, sub_zero]
  rwa [heq] at htime

private lemma unit_domain_volume :
    volume ({x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}) = 1 := by
  have heq : {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} =
      univ.pi (fun _ : Fin 1 => Ioo (0 : ℝ) 1) := by
    ext x
    simp [mem_pi, Fin.forall_fin_one]
  rw [heq, volume_pi, Measure.pi_pi]
  norm_num

private lemma potential_derivative (r : ℝ) :
    HasDerivAt (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / 4)
      (r * (1 - r) * (1 - 2 * r) / 2) r := by
  convert (((hasDerivAt_id r).pow 2).mul
    (((hasDerivAt_const r 1).sub (hasDerivAt_id r)).pow 2)).div_const 4 using 1
  · ext y
    rfl
  · dsimp
    ring

private lemma potential_deriv :
    deriv (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / 4) =
      fun r => r * (1 - r) * (1 - 2 * r) / 2 := by
  funext r
  exact (potential_derivative r).deriv

private lemma explicit_solution
    (ν : (Fin 1 → ℝ) → Fin 1 → ℝ) :
    IsNoFluxSolutionOn {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} ν (Ioo 0 1)
      (fun r => r ^ 2 * (1 - r) ^ 2 / 4) (fun _ => 1) 1
      (fun t _ => (1 + t) / 4)
      (fun t _ => deriv (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / 4) ((1 + t) / 4))
      (fun _ _ => 1 / 4) 0 := by
  have hfinite : IsFiniteMeasure
      (volume.restrict {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}) :=
    isFiniteMeasure_restrict.2 (by rw [unit_domain_volume]; norm_num)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (1 + t) / 4) (1 / 4) t := by
    simpa using ((hasDerivAt_id t).const_add 1).div_const 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    refine ⟨?_, ?_, contDiffAt_const⟩
    · change ContDiffAt ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) => (1 + p.1) / 4) (t, x)
      fun_prop
    · change ContDiffAt ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) =>
          deriv (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / 4) ((1 + p.1) / 4)) (t, x)
      rw [potential_deriv]
      fun_prop
  · intro t ht x hx
    constructor <;> dsimp <;> linarith [ht.1, ht.2]
  · intro t ht x hx
    simp [conservativeFlux, diffusiveFlux, grad,
      MathlibExt.Probability.FokkerPlanck.pderiv, divergence, (hd t).deriv]
  · intro t ht x hx
    simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, divergence]
  · intro t ht x hx
    simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv]
  · intro t ht
    refine ⟨integrable_const _, integrable_const _, ?_, ?_, integrable_const _, ?_⟩
    · change IntegrableOn (fun x : Fin 1 → ℝ =>
        ((1 + t) / 4) ^ 2 * (1 - (1 + t) / 4) ^ 2 / 4 +
          1 ^ 2 / 2 * ∑ i, (grad (fun _ : Fin 1 → ℝ => (1 + t) / 4) x i) ^ 2)
        {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      simpa only [IntegrableOn, grad, MathlibExt.Probability.FokkerPlanck.pderiv,
        fderiv_const_apply,
        zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
        mul_zero, add_zero] using
        (integrable_const (((1 + t) / 4) ^ 2 * (1 - (1 + t) / 4) ^ 2 / 4) :
          IntegrableOn _ {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1})
    · change IntegrableOn (fun x : Fin 1 → ℝ =>
        1 * ∑ i, (grad (fun _ : Fin 1 → ℝ =>
          deriv (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / 4) ((1 + t) / 4)) x i) ^ 2)
        {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv]
    · simp

private lemma explicit_energy :
    HasDerivAt
      (energy {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
        (fun r => r ^ 2 * (1 - r) ^ 2 / 4) 1 (fun t _ => (1 + t) / 4))
      (15 / 2048) (1 / 2) := by
  have hvol : volume.real {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} = 1 := by
    rw [Measure.real, unit_domain_volume]
    norm_num
  have heq : energy {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      (fun r => r ^ 2 * (1 - r) ^ 2 / 4) 1 (fun t _ => (1 + t) / 4) =
      fun t => ((1 + t) / 4) ^ 2 * (1 - (1 + t) / 4) ^ 2 / 4 := by
    funext t
    suffices h : volume.real {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} *
        (((1 + t) / 4) ^ 2 * (1 - (1 + t) / 4) ^ 2 / 4) =
        ((1 + t) / 4) ^ 2 * (1 - (1 + t) / 4) ^ 2 / 4 by
      simpa [energy, energyDensity, grad, MathlibExt.Probability.FokkerPlanck.pderiv,
        integral_const] using h
    rw [hvol, one_mul]
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ => (1 + t) / 4) (1 / 4) (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_add 1).div_const 4
  convert (potential_derivative ((1 + (1 / 2 : ℝ)) / 4)).comp (1 / 2) hd using 1
  · rfl
  · norm_num

private lemma unit_domain_frontier :
    frontier {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} =
      {x | x 0 = 0 ∨ x 0 = 1} := by
  have h := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).preimage_frontier (Ioo (0 : ℝ) 1)
  rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1)] at h
  change (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)) ⁻¹' {0, 1} =
    frontier {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} at h
  rw [← h]
  ext x
  simp

private lemma unit_domain_smooth :
    SmoothDomain {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      (fun x _ => if x 0 = 0 then -1 else 1) := by
  refine ⟨isOpen_Ioo.preimage (continuous_apply 0), ?_, ?_, ?_, ?_⟩
  · have hb : Bornology.IsBounded (univ.pi (fun _ : Fin 1 => Icc (0 : ℝ) 1)) :=
      (isCompact_univ_pi (fun _ : Fin 1 => isCompact_Icc)).isBounded
    apply hb.subset
    intro x hx
    simp only [mem_pi, mem_univ, forall_const]
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi] using ⟨hx.1.le, hx.2.le⟩
  · change IsConnected ((Homeomorph.piUnique (fun _ : Fin 1 => ℝ)) ⁻¹' Ioo (0 : ℝ) 1)
    exact (Homeomorph.isConnected_preimage _).2 (isConnected_Ioo (by norm_num))
  · rw [unit_domain_frontier]
    have heq : {x : Fin 1 → ℝ | x 0 = 0 ∨ x 0 = 1} =
        {(fun _ => (0 : ℝ)), (fun _ => (1 : ℝ))} := by
      ext x
      simp [funext_iff, Fin.forall_fin_one]
    rw [heq]
    exact ((finite_singleton (fun _ : Fin 1 => (1 : ℝ))).insert
      (fun _ => (0 : ℝ))).measure_zero volume
  · intro x hx
    rw [unit_domain_frontier] at hx
    rcases hx with hx | hx
    · refine ⟨{y : Fin 1 → ℝ | y 0 < 1}, (fun y => -y 0),
        isOpen_Iio.preimage (continuous_apply 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 < 1
        rw [hx]
        norm_num
      · exact (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).neg.contDiffOn
      · simp [hx]
      · intro y hy
        change (0 < y 0 ∧ y 0 < 1) ↔ -y 0 < 0
        constructor
        · intro h
          linarith [h.1]
        · intro h
          exact ⟨by linarith, hy⟩
      · have hg : grad (fun y : Fin 1 → ℝ => -y 0) x = fun _ => -1 := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, hi,
            fderiv_fun_neg, fderiv_apply (𝕜 := ℝ) (Φ := fun y : Fin 1 → ℝ => y)
              (x := x) differentiableAt_id (0 : Fin 1)]
        rw [hg]
        intro h
        have := congrFun h 0
        norm_num at this
      · have hg : grad (fun y : Fin 1 → ℝ => -y 0) x = fun _ => -1 := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, hi,
            fderiv_fun_neg, fderiv_apply (𝕜 := ℝ) (Φ := fun y : Fin 1 → ℝ => y)
              (x := x) differentiableAt_id (0 : Fin 1)]
        rw [hg]
        ext i
        simp [hx]
    · refine ⟨{y : Fin 1 → ℝ | 0 < y 0}, (fun y => y 0 - 1),
        isOpen_Ioi.preimage (continuous_apply 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change 0 < x 0
        rw [hx]
        norm_num
      · exact ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).sub contDiff_const).contDiffOn
      · simp [hx]
      · intro y hy
        change (0 < y 0 ∧ y 0 < 1) ↔ y 0 - 1 < 0
        constructor
        · intro h
          linarith [h.2]
        · intro h
          exact ⟨hy, by linarith⟩
      · have hg : grad (fun y : Fin 1 → ℝ => y 0 - 1) x = fun _ => 1 := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, hi,
            fderiv_fun_sub (𝕜 := ℝ) (f := fun y : Fin 1 → ℝ => y 0)
              (g := fun _ => (1 : ℝ)) (differentiableAt_apply 0 x) (differentiableAt_const (1 : ℝ)),
            fderiv_apply (𝕜 := ℝ) (Φ := fun y : Fin 1 → ℝ => y)
              (x := x) differentiableAt_id (0 : Fin 1)]
        rw [hg]
        intro h
        have := congrFun h 0
        norm_num at this
      · have hg : grad (fun y : Fin 1 → ℝ => y 0 - 1) x = fun _ => 1 := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, hi,
            fderiv_fun_sub (𝕜 := ℝ) (f := fun y : Fin 1 → ℝ => y 0)
              (g := fun _ => (1 : ℝ)) (differentiableAt_apply 0 x) (differentiableAt_const (1 : ℝ)),
            fderiv_apply (𝕜 := ℝ) (Φ := fun y : Fin 1 → ℝ => y)
              (x := x) differentiableAt_id (0 : Fin 1)]
        rw [hg]
        ext i
        simp [hx]

private lemma unit_domain_closure :
    closure {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} =
      {x | x 0 ∈ Icc (0 : ℝ) 1} := by
  have h := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).preimage_closure (Ioo (0 : ℝ) 1)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at h
  change {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} =
    closure {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} at h
  exact h.symm

private lemma unit_domain_divergence :
    NoFluxDivergenceTheorem {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      (fun x _ => if x 0 = 0 then -1 else 1) := by
  intro F hF _hint hnormal
  have hclose (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      (fun _ : Fin 1 => r) ∈ closure {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} := by
    rwa [unit_domain_closure]
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => F (fun _ : Fin 1 => r) 0)
        (divergence F (fun _ : Fin 1 => r)) r := by
    have hc := (contDiffAt_pi.1 (hF _ (hclose r hr))) (0 : Fin 1)
    have hline : HasDerivAt (fun r : ℝ => fun _ : Fin 1 => r) (Pi.single 0 1) r := by
      convert hasDerivAt_single (0 : Fin 1) r using 1
      ext s i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
    simpa only [divergence, MathlibExt.Probability.FokkerPlanck.pderiv,
      Fin.sum_univ_one, Function.comp_def] using
      (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hline
  have hcont : ContinuousOn (fun r => divergence F (fun _ : Fin 1 => r)) (Icc (0 : ℝ) 1) := by
    intro r hr
    have hc := (contDiffAt_pi.1 (hF _ (hclose r hr))) (0 : Fin 1)
    have hcl := (hc.continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const (y := (Pi.single (0 : Fin 1) (1 : ℝ))))
    simpa only [divergence, MathlibExt.Probability.FokkerPlanck.pderiv,
      Fin.sum_univ_one, Function.comp_def, id_eq] using
      (hcl.comp ((continuous_pi (fun _ : Fin 1 => continuous_id)).continuousAt))
        |>.continuousWithinAt
  have hi : IntervalIntegrable (fun r => divergence F (fun _ : Fin 1 => r)) volume 0 1 :=
    (hcont.mono (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hd r (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr)) hi
  have hleft : F (fun _ : Fin 1 => (0 : ℝ)) 0 = 0 := by
    have h := hnormal (fun _ => 0) (by rw [unit_domain_frontier]; exact Or.inl rfl)
    simpa using h
  have hright : F (fun _ : Fin 1 => (1 : ℝ)) 0 = 0 := by
    have h := hnormal (fun _ => 1) (by rw [unit_domain_frontier]; exact Or.inr rfl)
    simpa using h
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hpres : MeasurePreserving e.symm volume volume :=
    MeasurePreserving.symm e (volume_preserving_piUnique (fun _ : Fin 1 => ℝ))
  have he (r : ℝ) : e.symm r = fun _ => r := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hchange := hpres.setIntegral_preimage_emb e.symm.measurableEmbedding
    (divergence F) {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
  have heq : (∫ r in Ioo (0 : ℝ) 1, divergence F (fun _ : Fin 1 => r)) =
      ∫ x in {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}, divergence F x := by
    simpa only [he, preimage_ofPred_eq, Ioo, mem_ofPred_eq] using hchange
  rw [← heq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), hftc, hleft, hright]
  simp

private lemma joint_gradient_regular {d : ℕ} {φ : ℝ → (Fin d → ℝ) → ℝ}
    {t : ℝ} {x : Fin d → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x)) :
    ContDiffAt ℝ 1 (fun p : ℝ × (Fin d → ℝ) => grad (φ p.1) p.2) (t, x) := by
  have hf : ContDiffAt ℝ 2
      (fun p : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) => φ p.1.1 p.2) ((t, x), x) :=
    hφ.comp ((t, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hg := hf.fderiv (f := fun p : ℝ × (Fin d → ℝ) => φ p.1)
    (x₀ := (t, x)) (g := fun p : ℝ × (Fin d → ℝ) => p.2) contDiffAt_snd
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact contDiffAt_pi.2 fun i => hg.clm_apply contDiffAt_const

private lemma spatial_time_regular {d : ℕ} {φ : ℝ → (Fin d → ℝ) → ℝ}
    {t : ℝ} {x : Fin d → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x)) :
    ContDiffAt ℝ 1 (fun y => deriv (fun s => φ s y) t) x := by
  have hreg := (continuousAt_const.prodMk continuousAt_id :
    ContinuousAt (fun y : Fin d → ℝ => (t, y)) x).eventually
      (hφ.eventually (by norm_num))
  have hf := (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := (1, (0 : Fin d → ℝ))))
  refine (hf.comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq ?_
  exact hreg.mono fun y hy => (time_derivative (hy.of_le (by norm_num))).deriv

private lemma spatial_gradient_eq_joint {d : ℕ} {φ : ℝ → (Fin d → ℝ) → ℝ}
    {t : ℝ} {x : Fin d → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x)) (i : Fin d) :
    grad (φ t) x i =
      fderiv ℝ (Function.uncurry φ) (t, x) (0, Pi.single i 1) := by
  have h := (hφ.differentiableAt (by norm_num)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ (φ t) x (Pi.single i 1) = _
  have heq : fderiv ℝ (φ t) x =
      fderiv ℝ (Function.uncurry φ) (t, x) ∘L
        (ContinuousLinearMap.prod (0 : (Fin d → ℝ) →L[ℝ] ℝ)
          (ContinuousLinearMap.id ℝ (Fin d → ℝ))) := by
    simpa only [Function.comp_def, Function.uncurry] using h.fderiv
  rw [heq]
  simp

private lemma mixed_gradient_derivative {d : ℕ} {φ : ℝ → (Fin d → ℝ) → ℝ}
    {t : ℝ} {x : Fin d → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x)) (i : Fin d) :
    HasDerivAt (fun s => grad (φ s) x i)
      (grad (fun y => deriv (fun s => φ s y) t) x i) t := by
  let e := (Pi.single i (1 : ℝ) : Fin d → ℝ)
  let u := Function.uncurry φ
  have hu : DifferentiableAt ℝ (fderiv ℝ u) (t, x) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd : HasDerivAt (fun s => fderiv ℝ u (s, x) (0, e))
      (fderiv ℝ (fderiv ℝ u) (t, x) (1, 0) (0, e)) t := by
    simpa [Function.comp_def] using
      (hu.hasFDerivAt.clm_apply (hasFDerivAt_const (0, e) (t, x))).comp_hasDerivAt
      t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hregt := (continuousAt_id.prodMk continuousAt_const :
    ContinuousAt (fun s : ℝ => (s, x)) t).eventually (hφ.eventually (by norm_num))
  have hd' := hd.congr_of_eventuallyEq (hregt.mono fun s hs =>
    spatial_gradient_eq_joint (hs.of_le (by norm_num)) i)
  have hregx := (continuousAt_const.prodMk continuousAt_id :
    ContinuousAt (fun y : Fin d → ℝ => (t, y)) x).eventually
      (hφ.eventually (by norm_num))
  have heq : (fun y => deriv (fun s => φ s y) t) =ᶠ[nhds x]
      (fun y => fderiv ℝ u (t, y) (1, 0)) :=
    hregx.mono fun y hy => (time_derivative (hy.of_le (by norm_num))).deriv
  have hs : HasFDerivAt (fun y => fderiv ℝ u (t, y) (1, 0))
      ((fderiv ℝ (fderiv ℝ u) (t, x)).flip (1, 0) ∘L
        (ContinuousLinearMap.prod (0 : (Fin d → ℝ) →L[ℝ] ℝ)
          (ContinuousLinearMap.id ℝ (Fin d → ℝ)))) x := by
    simpa [Function.comp_def] using
      (hu.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (t, x))).comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hval : grad (fun y => deriv (fun s => φ s y) t) x i =
      fderiv ℝ (fderiv ℝ u) (t, x) (0, e) (1, 0) := by
    change fderiv ℝ (fun y => deriv (fun s => φ s y) t) x e = _
    rw [heq.fderiv_eq, hs.fderiv]
    simp
  rw [hval, ← (hφ.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, e)]
  exact hd'

private lemma divergence_smul {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {F : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => f y • F y) x =
      (∑ i, grad f x i * F x i) + f x * divergence F x := by
  have heq (i : Fin d) :
      MathlibExt.Probability.FokkerPlanck.pderiv i (fun y => (f y • F y) i) x =
        grad f x i * F x i + f x *
          MathlibExt.Probability.FokkerPlanck.pderiv i (fun y => F y i) x := by
    simp only [MathlibExt.Probability.FokkerPlanck.pderiv, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_fun_mul hf ((differentiableAt_pi.1 hF) i)]
    simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, smul_eq_mul]
    ring
  simp only [divergence, heq, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma divergence_integrable {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → Fin d → ℝ}
    (hbounded : Bornology.IsBounded Ω)
    (hF : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 F x) : IntegrableOn (divergence F) Ω := by
  have hc : ContinuousOn (divergence F) (closure Ω) := by
    apply continuousOn_finsetSum
    intro i hi x hx
    exact (((contDiffAt_pi.1 (hF x hx)) i).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const |>.continuousWithinAt
  exact (hc.integrableOn_compact hbounded.isCompact_closure).mono_set subset_closure

private lemma density_regular {d : ℕ} {Ψ : ℝ → ℝ} {ε t : ℝ}
    {φ : ℝ → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x))
    (hΨ : ContDiffAt ℝ 2 Ψ (φ t x)) :
    ContDiffAt ℝ 1 (Function.uncurry (energyDensity Ψ ε φ)) (t, x) := by
  have hg := joint_gradient_regular hφ
  have hsq : ContDiffAt ℝ 1
      (fun p : ℝ × (Fin d → ℝ) => ∑ i, (grad (φ p.1) p.2 i) ^ 2) (t, x) :=
    ContDiffAt.sum fun i _ => ((contDiffAt_pi.1 hg) i).pow 2
  exact ((hΨ.of_le (by norm_num)).comp (t, x) (hφ.of_le (by norm_num))).add
    (contDiffAt_const.mul hsq)

private lemma density_derivative {d : ℕ} {Ψ : ℝ → ℝ} {ε t : ℝ}
    {φ : ℝ → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x))
    (hΨ : ContDiffAt ℝ 2 Ψ (φ t x)) :
    HasDerivAt (fun s => energyDensity Ψ ε φ s x)
      (deriv Ψ (φ t x) * deriv (fun s => φ s x) t +
        ε ^ 2 * ∑ i, grad (φ t) x i * grad (fun y => deriv (fun s => φ s y) t) x i) t := by
  have htime := (time_derivative (hφ.of_le (by norm_num))).differentiableAt.hasDerivAt
  have hpot := (hΨ.differentiableAt (by norm_num)).hasDerivAt.comp t htime
  have hsq := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (mixed_gradient_derivative hφ i).pow 2
  convert hpot.add (hsq.const_mul (ε ^ 2 / 2)) using 1
  · rfl
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have heq : (∑ i, 2 * grad (φ t) x i *
        grad (fun y => deriv (fun s => φ s y) t) x i) =
        2 * ∑ i, grad (φ t) x i * grad (fun y => deriv (fun s => φ s y) t) x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [heq]
    ring

private lemma energy_balance {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {ν : (Fin d → ℝ) → Fin d → ℝ} {I : Set ℝ} {Ψ m : ℝ → ℝ} {ε t : ℝ}
    {φ μ S : ℝ → (Fin d → ℝ) → ℝ} {v : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    (hΩ : SmoothDomain Ω ν) (hdiv : NoFluxDivergenceTheorem Ω ν)
    (hI : IsOpen I) (hΨ : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Ψ r)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 m r)
    (hsol : IsNoFluxSolutionOn Ω ν I Ψ m ε φ μ S v) (ht : t ∈ I) :
    HasDerivAt (energy Ω Ψ ε φ)
      (-(∫ x in Ω, dissipationDensity m φ μ t x) + (∫ x in Ω, μ t x * S t x) +
        (∫ x in Ω, φ t x * ∑ i, v t x i * grad (μ t) x i)) t := by
  let a := fun x => deriv (fun s => φ s x) t
  have hφ (x : Fin d → ℝ) (hx : x ∈ closure Ω) : ContDiffAt ℝ 2 (φ t) x :=
    (hsol.1 t ht x hx).1.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hμ (x : Fin d → ℝ) (hx : x ∈ closure Ω) : ContDiffAt ℝ 2 (μ t) x :=
    (hsol.1 t ht x hx).2.1.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have ha (x : Fin d → ℝ) (hx : x ∈ closure Ω) : ContDiffAt ℝ 1 a x :=
    spatial_time_regular (hsol.1 t ht x hx).1
  have hcμa : ContinuousOn (fun x => μ t x * a x) (closure Ω) := fun x hx =>
    ((hμ x hx).continuousAt.mul (ha x hx).continuousAt).continuousWithinAt
  have hμa_int : IntegrableOn (fun x => μ t x * a x) Ω :=
    (hcμa.integrableOn_compact hΩ.2.1.isCompact_closure).mono_set subset_closure
  let F₁ := fun x => a x • grad (φ t) x
  have hF₁ (x : Fin d → ℝ) (hx : x ∈ closure Ω) : ContDiffAt ℝ 1 F₁ x :=
    (ha x hx).smul (spatial_gradient_regular (hφ x hx))
  have hF₁_int := divergence_integrable hΩ.2.1 hF₁
  have hF₁_normal : ∀ x ∈ frontier Ω, ∑ i, F₁ x i * ν x i = 0 := by
    intro x hx
    dsimp [F₁]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [(hsol.2.2.2.2.1 t ht x hx).1, mul_zero]
  have hF₁_zero := hdiv F₁ hF₁ hF₁_int hF₁_normal
  have henergy : HasDerivAt (energy Ω Ψ ε φ) (∫ x in Ω, μ t x * a x) t := by
    have hd := local_integral_derivative hΩ.1 hΩ.2.1 hI
      (fun s hs x hx => density_regular (hsol.1 s hs x hx).1
        (hΨ _ (hsol.2.1 s hs x hx))) (hsol.2.2.2.2.2 t ht).2.2.1 ht
    have heq : (∫ x in Ω, deriv (fun s => energyDensity Ψ ε φ s x) t) =
        ∫ x in Ω, μ t x * a x := by
      calc
        (∫ x in Ω, deriv (fun s => energyDensity Ψ ε φ s x) t) =
            ∫ x in Ω, μ t x * a x + ε ^ 2 * divergence F₁ x := by
          apply setIntegral_congr_fun hΩ.1.measurableSet
          intro x hx
          change deriv (fun s => energyDensity Ψ ε φ s x) t =
            μ t x * a x + ε ^ 2 * divergence F₁ x
          rw [(density_derivative (ε := ε) (hsol.1 t ht x (subset_closure hx)).1
            (hΨ _ (hsol.2.1 t ht x (subset_closure hx)))).deriv]
          have hparts := divergence_smul
            ((ha x (subset_closure hx)).differentiableAt (by norm_num))
            ((spatial_gradient_regular (hφ x (subset_closure hx))).differentiableAt
              (by norm_num))
          have hchem := hsol.2.2.2.1 t ht x hx
          have hcomm : (∑ i, grad (φ t) x i * grad a x i) =
              ∑ i, grad a x i * grad (φ t) x i := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          change deriv Ψ (φ t x) * a x + ε ^ 2 * ∑ i, grad (φ t) x i * grad a x i = _
          rw [hcomm]
          change divergence F₁ x = _ at hparts
          rw [hparts, hchem]
          ring
        _ = (∫ x in Ω, μ t x * a x) + ε ^ 2 * ∫ x in Ω, divergence F₁ x := by
          rw [integral_add hμa_int (hF₁_int.const_mul _), integral_const_mul]
        _ = ∫ x in Ω, μ t x * a x := by rw [hF₁_zero, mul_zero, add_zero]
    rwa [heq] at hd
  have hF : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 (conservativeFlux m φ μ v t) x := by
    intro x hx
    have hv := (hsol.1 t ht x hx).2.2.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact (((hφ x hx).of_le (by norm_num)).smul hv).sub
      ((hm _ (hsol.2.1 t ht x hx)).comp x ((hφ x hx).of_le (by norm_num)) |>.smul
        (spatial_gradient_regular (hμ x hx)))
  have hF_normal : ∀ x ∈ frontier Ω,
      ∑ i, conservativeFlux m φ μ v t x i * ν x i = 0 := by
    intro x hx
    obtain ⟨_, hdiff, hv⟩ := hsol.2.2.2.2.1 t ht x hx
    simp only [conservativeFlux, diffusiveFlux, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hdiff, hv, mul_zero, sub_zero]
  let F₂ := fun x => μ t x • conservativeFlux m φ μ v t x
  have hF₂ (x : Fin d → ℝ) (hx : x ∈ closure Ω) : ContDiffAt ℝ 1 F₂ x :=
    ((hμ x hx).of_le (by norm_num)).smul (hF x hx)
  have hF₂_int := divergence_integrable hΩ.2.1 hF₂
  have hF₂_normal : ∀ x ∈ frontier Ω, ∑ i, F₂ x i * ν x i = 0 := by
    intro x hx
    dsimp [F₂]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [hF_normal x hx, mul_zero]
  have hF₂_zero := hdiv F₂ hF₂ hF₂_int hF₂_normal
  have heq : (∫ x in Ω, μ t x * a x) =
      -(∫ x in Ω, dissipationDensity m φ μ t x) + (∫ x in Ω, μ t x * S t x) +
        (∫ x in Ω, φ t x * ∑ i, v t x i * grad (μ t) x i) := by
    calc
      (∫ x in Ω, μ t x * a x) = ∫ x in Ω,
          -dissipationDensity m φ μ t x + μ t x * S t x +
            φ t x * ∑ i, v t x i * grad (μ t) x i - divergence F₂ x := by
        apply setIntegral_congr_fun hΩ.1.measurableSet
        intro x hx
        have hpde := hsol.2.2.1 t ht x hx
        have hparts := divergence_smul
          ((hμ x (subset_closure hx)).differentiableAt (by norm_num))
          ((hF x (subset_closure hx)).differentiableAt (by norm_num))
        have hflux : (∑ i, grad (μ t) x i * conservativeFlux m φ μ v t x i) =
            φ t x * ∑ i, v t x i * grad (μ t) x i - dissipationDensity m φ μ t x := by
          simp only [conservativeFlux, diffusiveFlux, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, dissipationDensity, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        change divergence F₂ x = _ at hparts
        rw [hflux] at hparts
        change a x + divergence (conservativeFlux m φ μ v t) x = S t x at hpde
        change μ t x * a x = -dissipationDensity m φ μ t x + μ t x * S t x +
          φ t x * ∑ i, v t x i * grad (μ t) x i - divergence F₂ x
        rw [hparts, ← hpde]
        ring
      _ = -(∫ x in Ω, dissipationDensity m φ μ t x) + (∫ x in Ω, μ t x * S t x) +
          (∫ x in Ω, φ t x * ∑ i, v t x i * grad (μ t) x i) := by
        have hint := hsol.2.2.2.2.2 t ht
        have hsub := integral_sub
          ((hint.2.2.2.1.neg.add hint.2.2.2.2.1).add hint.2.2.2.2.2) hF₂_int
        have hadd := integral_add
          (hint.2.2.2.1.neg.add hint.2.2.2.2.1) hint.2.2.2.2.2
        have hadd' := integral_add hint.2.2.2.1.neg hint.2.2.2.2.1
        simp only [Pi.add_apply, Pi.neg_apply] at hsub hadd hadd'
        rw [hsub, hadd, hadd', integral_neg, hF₂_zero, sub_zero]
  rwa [heq] at henergy

/-- Mass and energy balances for the classical no-flux Cahn–Hilliard tumor-growth model.
The potential has wells at zero and one, mobility may vanish, and solutions are smooth
near the spatial closure only at times in `(0,T)`. Smooth-boundary nullity is explicit,
so closure integrals in the continuum-balance prerequisite agree with domain integrals.
As in that prerequisite, the domain's divergence theorem is supplied explicitly;
its zero-normal-flux form also supplies integration by parts for products.

The unforced specialization conserves mass and dissipates energy. With source and
impermeable advection, mass changes by the source integral, while both source work and
advection work enter the energy balance. A spatially constant polynomial-potential
example with zero velocity has positive energy derivative `15/2048` at `t = 1/2`. No existence
or uniqueness claim is made.

Sources: M. Fritz, "Tumor evolution models of phase-field type with nonlocal effects and
angiogenesis", Bull. Math. Biol. 85 (2023), 44, Section 2.1, Equations 2.1–2.2,
https://doi.org/10.1007/s11538-023-01151-6; J. W. Cahn and J. E. Hilliard, "Free energy of a
nonuniform system. I. Interfacial free energy", J. Chem. Phys. 28 (1958), 258–267,
https://doi.org/10.1063/1.1744102. -/
public theorem mass_energy_balances
    (d : ℕ) (hd : 0 < d) (Ω : Set (Fin d → ℝ))
    (ν : (Fin d → ℝ) → Fin d → ℝ) (hΩ : SmoothDomain Ω ν)
    (hdiv : NoFluxDivergenceTheorem Ω ν) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)
    (Ψ m : ℝ → ℝ)
    (hΨ : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Ψ r)
    (hwells : IsMinOn Ψ univ 0 ∧ IsMinOn Ψ univ 1)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 m r ∧ 0 ≤ m r) :
    (∀ (φ μ S : ℝ → (Fin d → ℝ) → ℝ)
        (v : ℝ → (Fin d → ℝ) → Fin d → ℝ),
      IsNoFluxSolutionOn Ω ν (Ioo 0 T) Ψ m ε φ μ S v →
      ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun τ => ∫ x in Ω, φ τ x) (∫ x in Ω, S t x) t ∧
        HasDerivAt (energy Ω Ψ ε φ)
          (-(∫ x in Ω, dissipationDensity m φ μ t x) +
            (∫ x in Ω, μ t x * S t x) +
            (∫ x in Ω, φ t x * ∑ i, v t x i * grad (μ t) x i)) t ∧
        ((v = 0 ∧ S = 0) →
          HasDerivAt (fun τ => ∫ x in Ω, φ τ x) 0 t ∧
          HasDerivAt (energy Ω Ψ ε φ) (-(∫ x in Ω, dissipationDensity m φ μ t x)) t ∧
          deriv (energy Ω Ψ ε φ) t ≤ 0)) ∧
    (let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
     let ν₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => if x 0 = 0 then -1 else 1
     let Ψ₁ : ℝ → ℝ := fun r => r ^ 2 * (1 - r) ^ 2 / 4
     let φ₁ : ℝ → (Fin 1 → ℝ) → ℝ := fun t _ => (1 + t) / 4
     let μ₁ : ℝ → (Fin 1 → ℝ) → ℝ := fun t x => deriv Ψ₁ (φ₁ t x)
     SmoothDomain Ω₁ ν₁ ∧ NoFluxDivergenceTheorem Ω₁ ν₁ ∧
       IsNoFluxSolutionOn Ω₁ ν₁ (Ioo 0 1) Ψ₁ (fun _ => 1) 1 φ₁ μ₁
         (fun _ _ => 1 / 4) 0 ∧
       HasDerivAt (energy Ω₁ Ψ₁ 1 φ₁) (15 / 2048) (1 / 2) ∧
       0 < deriv (energy Ω₁ Ψ₁ 1 φ₁) (1 / 2))
    := by
  have _ := hd
  have _ := hT
  have _ := hε
  have _ := hwells
  constructor
  · intro φ μ S v hsol t ht
    have hmass := mass_balance hΩ hdiv isOpen_Ioo
      (fun r hr => (hm r hr).1) hsol ht
    have henergy := energy_balance hΩ hdiv isOpen_Ioo hΨ
      (fun r hr => (hm r hr).1) hsol ht
    refine ⟨hmass, henergy, ?_⟩
    rintro ⟨rfl, rfl⟩
    have hdiss : 0 ≤ ∫ x in Ω, dissipationDensity m φ μ t x :=
      dissipation_nonnegative hΩ.1.measurableSet (fun r hr => (hm r hr).2)
        (fun x hx => hsol.2.1 t ht x (subset_closure hx))
    have he : HasDerivAt (energy Ω Ψ ε φ) (-(∫ x in Ω, dissipationDensity m φ μ t x)) t := by
      simpa using henergy
    refine ⟨?_, he, ?_⟩
    · simpa using hmass
    · rw [he.deriv]
      exact neg_nonpos.mpr hdiss
  · refine ⟨unit_domain_smooth, unit_domain_divergence, explicit_solution _, explicit_energy, ?_⟩
    rw [explicit_energy.deriv]
    norm_num

end WantedExt.Biology.CahnHilliardTumorGrowthWanted
