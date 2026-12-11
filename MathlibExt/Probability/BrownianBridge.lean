/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import MathlibExt.Probability.RegularConditionalDistribution
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import MathlibExt.Probability.Distributions.GaussianConditioning
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence



/-!
# Brownian bridges from arbitrary endpoints

`ProbabilityTheory.IsBrownianReal.exists_brownianBridge` constructs measurable continuous
bridge paths from a Brownian motion with measurable coordinates, everywhere continuous paths,
and pointwise zero initial value. For a positive horizon, their probability laws depend weakly
continuously on the endpoint and give the unique weakly continuous regular conditional law.

## Main results

* `ProbabilityTheory.IsBrownianReal.exists_brownianBridge`.

## Implementation notes

The private `ProbabilityTheory.residual_gaussian_independent` proves that the residual
process is Gaussian and independent of the terminal value. The private
`ProbabilityTheory.continuousMap_indepFun_of_eval` transfers independence to continuous
paths. Independent additive-noise conditioning identifies the kernel, products with Dirac
probability measures prove weak continuity, and the private `ProbabilityTheory.rcd_ae_eq`
combined with full support of the terminal Gaussian law proves pointwise uniqueness.

## References

* K. Siegrist, [The Brownian Bridge](https://www.randomservices.org/random/brown/Bridge.html),
  “Definition and Constructions” and “The General Brownian Bridge”.
* M. Giles, [Module 4: Monte Carlo path simulation](https://people.maths.ox.ac.uk/gilesm/mc/module_4/module_4_1.pdf),
  pp. 28–36.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

private lemma rcd_ae_eq
    {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    [MeasurableSpace.CountableOrCountablyGenerated A E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} {Y : Ω → A}
    {κ κ' : Kernel A E} (hκ : IsRegularConditionalDistribution κ X Y P)
    (hκ' : IsRegularConditionalDistribution κ' X Y P) : κ =ᵐ[P.map Y] κ' := by
  let := hκ.isMarkovKernel
  let := hκ'.isMarkovKernel
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
  have hreal : (fun y => (κ y).real t) =ᵐ[P.map Y] fun y => (κ' y).real t := by
    apply (ae_map_iff hκ.measurable_conditioning.aemeasurable
      (measurableSet_eq_fun (Kernel.measurable_coe κ ht).ennreal_toReal
        (Kernel.measurable_coe κ' ht).ennreal_toReal)).2
    exact (hκ.ae_eq_condExp ht).trans (hκ'.ae_eq_condExp ht).symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hreal] with y hy
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hy

open scoped Classical in
private lemma residual_gaussian_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (T : ℝ≥0) (hT : 0 < T) :
    let I := Set.Icc (0 : ℝ≥0) T
    let Z := fun (t : I) ω => W t ω - (t : ℝ≥0) / (T : ℝ) * W T ω
    IsGaussianProcess Z P ∧ IndepFun (fun ω t => Z t ω) (W T) P := by
  let := hW.isGaussianProcess.isProbabilityMeasure
  let I := Set.Icc (0 : ℝ≥0) T
  let Z := fun (t : I) ω => W t ω - ((t : ℝ≥0) : ℝ) / (T : ℝ) * W T ω
  have hG : IsGaussianProcess (Sum.elim Z (fun (_ : Unit) => W T)) P := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    intro s
    cases s with
    | inl t =>
      refine ⟨{(t : ℝ≥0), T},
        ContinuousLinearMap.proj ⟨t, by simp⟩ -
          (((t : ℝ≥0) : ℝ) / (T : ℝ)) • ContinuousLinearMap.proj ⟨T, by simp⟩, ?_⟩
      intro ω
      simp [Z]
    | inr u =>
      refine ⟨{T}, ContinuousLinearMap.proj ⟨T, by simp⟩, ?_⟩
      intro ω
      simp
  refine ⟨hG.comp_right Sum.inl, ?_⟩
  have hind := hG.indepFun_of_covariance_eq_zero
    (fun t => ((hmeas t).sub ((hmeas T).const_mul _)).aemeasurable)
    (fun _ => (hmeas T).aemeasurable) (fun t _ => ?_)
  · exact hind.comp measurable_id (measurable_pi_apply ())
  · have hm (t : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    rw [covariance_fun_sub_left (hm t) ((hm T).const_mul _) (hm T),
      covariance_const_mul_left, hW.covariance_eval, hW.covariance_eval,
      min_eq_left t.property.2, min_self]
    have hne : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (ne_of_gt hT)
    field_simp
    simp

private lemma continuousMap_indepFun_of_eval
    {Ω A S : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {P : Measure Ω} {Z : Ω → C(S, ℝ)} {Y : Ω → A}
    (h : IndepFun (fun ω s => Z ω s) Y P) : IndepFun Z Y P := by
  simpa only [IndepFun_iff_Indep, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
    MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def] using h

/-- **Brownian bridge from arbitrary endpoints.** For a real Brownian motion `W`, real
starting point `x` and horizon `T > 0`, the processes
`B y t = x + (t / T) * (y - x) + W t - (t / T) * W T` on `[0, T]` have continuous
paths, are Gaussian, start at `x`, and end at `y`. Their path laws form a weakly continuous
family in `y` and a regular conditional distribution of the path `x + W` given `x + W T`.
Every other weakly continuous probability-law family represented by a regular conditional
distribution for these same maps and measure equals this family at every endpoint. Thus it is
the unique weakly continuous version, including at conditioning values of probability zero.

We use measurable coordinates and an everywhere continuous representative with `W 0 = 0`
pointwise so that the path-valued random variables and exact endpoints are well defined.
Brownian motion is supplied by `exists_isBrownianReal`; continuous representatives are supplied
by `IsPreBrownianReal.exists_isBrownianReal_modification`.

Sources: K. Siegrist, [The Brownian Bridge](https://www.randomservices.org/random/brown/Bridge.html),
“Definition and Constructions” and “The General Brownian Bridge”, translated and scaled from
`[0, 1]`; M. Giles, [Module 4: Monte Carlo path simulation](https://people.maths.ox.ac.uk/gilesm/mc/module_4/module_4_1.pdf),
pp. 28–36. Siegrist gives the unit-interval construction; Giles is cited for simulation. These
references are not offered as proofs of weak continuity or uniqueness of the path-space
conditional law. -/
public theorem IsBrownianReal.exists_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) (hzero : ∀ ω, W 0 ω = 0)
    (x : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    let I := Set.Icc (0 : ℝ≥0) T
    ∃ X : Ω → C(I, ℝ), ∃ B : ℝ → Ω → C(I, ℝ),
      ∃ ν : ℝ → ProbabilityMeasure C(I, ℝ), ∃ κ : Kernel ℝ C(I, ℝ),
        Measurable X ∧
        (∀ ω t, X ω t = x + W t ω) ∧
        Continuous ν ∧
        IsRegularConditionalDistribution κ X (fun ω ↦ x + W T ω) P ∧
        (∀ y, κ y = (ν y : Measure C(I, ℝ))) ∧
        (∀ κ' : Kernel ℝ C(I, ℝ), ∀ ν' : ℝ → ProbabilityMeasure C(I, ℝ),
          IsRegularConditionalDistribution κ' X (fun ω ↦ x + W T ω) P →
          Continuous ν' → (∀ y, κ' y = (ν' y : Measure C(I, ℝ))) → ν' = ν) ∧
        ∀ y : ℝ, Measurable (B y) ∧
          (ν y : Measure C(I, ℝ)) = P.map (B y) ∧
          IsGaussianProcess (fun t ω ↦ B y ω t) P ∧
          (∀ ω, B y ω ⟨0, ⟨le_rfl, zero_le⟩⟩ = x ∧
            B y ω ⟨T, ⟨zero_le, le_rfl⟩⟩ = y) ∧
          ∀ ω t, B y ω t =
            x + ((t : ℝ≥0) : ℝ) / (T : ℝ) * (y - x) + W t ω -
              ((t : ℝ≥0) : ℝ) / (T : ℝ) * W T ω
    := by
  let := hW.isGaussianProcess.isProbabilityMeasure
  let I := Set.Icc (0 : ℝ≥0) T
  let a : C(I, ℝ) := ⟨fun t => ((t : ℝ≥0) : ℝ) / (T : ℝ), by fun_prop⟩
  let f : ℝ → C(I, ℝ) := fun y => ContinuousMap.const I x + (y - x) • a
  have hf : Continuous f := by fun_prop
  let Z : Ω → C(I, ℝ) := fun ω =>
    ⟨fun t => W t ω, (hcont ω).comp continuous_subtype_val⟩ - W T ω • a
  have hZ : Measurable Z := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    exact (hmeas t).sub ((hmeas T).mul_const (a t))
  let Y : Ω → ℝ := fun ω => x + W T ω
  have hY : Measurable Y := (hmeas T).const_add x
  let X : Ω → C(I, ℝ) := fun ω => f (Y ω) + Z ω
  have hX : Measurable X := (hf.measurable.comp hY).add hZ
  have hXeq (ω : Ω) (t : I) : X ω t = x + W t ω := by
    simp only [X, f, Y, Z, ContinuousMap.add_apply, ContinuousMap.const_apply,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
    ring
  let B : ℝ → Ω → C(I, ℝ) := fun y ω => f y + Z ω
  let ρ : ProbabilityMeasure C(I, ℝ) := ⟨P.map Z, inferInstance⟩
  let ν : ℝ → ProbabilityMeasure C(I, ℝ) := fun y =>
    ((diracProba (f y)).prod ρ).map (fun p => p.1 + p.2)
  have hν : Continuous ν := (ProbabilityMeasure.continuous_map (by fun_prop)).comp
    (ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp hf).prodMk continuous_const))
  let κ := MetaMathlibExt.noiseKernel f hf.measurable (P.map Z)
  have hκν (y : ℝ) : κ y = (ν y : Measure C(I, ℝ)) := by
    rw [MetaMathlibExt.noiseKernel_apply]
    change (P.map Z).map (f y + ·) =
      ((Measure.dirac (f y)).prod (P.map Z)).map (fun p => p.1 + p.2)
    rw [Measure.dirac_prod, Measure.map_map
      (g := fun p : C(I, ℝ) × C(I, ℝ) => p.1 + p.2)
      (f := Prod.mk (f y)) (by fun_prop) (by fun_prop)]
    rfl
  obtain ⟨hZg, hZi⟩ := residual_gaussian_independent hW hmeas T hT
  have hZg' : IsGaussianProcess (fun t ω => Z ω t) P := by
    simpa only [Z, a, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.coe_mk, smul_eq_mul, mul_comm] using hZg
  have hZi' : IndepFun Z (W T) P := by
    apply continuousMap_indepFun_of_eval
    simpa only [Z, a, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.coe_mk, smul_eq_mul, mul_comm] using hZi
  have hind : IndepFun Y Z P := hZi'.symm.comp (measurable_const.add measurable_id) measurable_id
  have hcd : condDistrib X Y P =ᵐ[P.map Y] κ :=
    MetaMathlibExt.condDistrib_add_of_indepFun hY hZ hind hf.measurable
  have hrcd : IsRegularConditionalDistribution κ X Y P := by
    refine ⟨hY, hX, inferInstance, ?_⟩
    intro s hs
    have hω := ae_of_ae_map hY.aemeasurable hcd
    have heq : (fun ω => (κ (Y ω)).real s) =ᵐ[P]
        fun ω => (condDistrib X Y P (Y ω)).real s :=
      hω.mono fun ω h => congrArg (fun μ : Measure C(I, ℝ) => μ.real s) h.symm
    exact heq.trans (condDistrib_ae_eq_condExp hY hX hs)
  have hunique : ∀ (κ' : Kernel ℝ C(I, ℝ)) (ν' : ℝ → ProbabilityMeasure C(I, ℝ)),
      IsRegularConditionalDistribution κ' X Y P → Continuous ν' →
      (∀ y, κ' y = (ν' y : Measure C(I, ℝ))) → ν' = ν := by
    intro κ' ν' hκ' hν' heq
    have hlaw : P.map Y = gaussianReal x T := by
      rw [show Y = (fun z : ℝ => x + z) ∘ W T from rfl,
        ← Measure.map_map (by fun_prop) (hmeas T), (hW.hasLaw_eval T).map_eq,
        gaussianReal_map_const_add]
      simp
    let : (P.map Y).IsOpenPosMeasure := by
      rw [hlaw]
      exact (gaussianReal_absolutelyContinuous' x (ne_of_gt hT)).isOpenPosMeasure
    apply Measure.eq_of_ae_eq (μ := P.map Y) _ hν' hν
    filter_upwards [rcd_ae_eq hκ' hrcd] with y hy
    apply ProbabilityMeasure.toMeasure_injective
    rw [← heq y, ← hκν y]
    exact hy
  refine ⟨X, B, ν, κ, hX, hXeq, hν, hrcd, hκν, hunique, ?_⟩
  intro y
  have hBm : Measurable (B y) := measurable_const.add hZ
  refine ⟨hBm, ?_, ?_, ?_, ?_⟩
  · rw [← hκν y, MetaMathlibExt.noiseKernel_apply, Measure.map_map (by fun_prop) hZ]
    rfl
  · refine ⟨fun J => ?_⟩
    let c : J → ℝ := fun t => f y t
    have hg := hZg'.hasGaussianLaw J
    let := hg.isGaussian_map
    have hmap : P.map (fun ω => J.restrict (fun t => B y ω t)) =
        (P.map (fun ω => J.restrict (fun t => Z ω t))).map (fun z => c + z) := by
      change P.map (fun ω (t : J) => B y ω t) =
        (P.map (fun ω (t : J) => Z ω t)).map (fun z => c + z)
      rw [Measure.map_map (g := fun z : J → ℝ => c + z)
        (f := fun ω (t : J) => Z ω t) (by fun_prop)
        (Measurable.of_eval fun t => (ContinuousMap.measurable_eval (t : I)).comp hZ)]
      rfl
    refine ⟨(Measurable.of_eval fun t : J =>
      (ContinuousMap.measurable_eval (t : I)).comp hBm).aemeasurable, ?_⟩
    rw [hmap]
    infer_instance
  · intro ω
    have hne : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (ne_of_gt hT)
    constructor
    · change x + (y - x) * (0 / (T : ℝ)) +
        (W 0 ω - W T ω * (0 / (T : ℝ))) = x
      simp [hzero]
    · change x + (y - x) * ((T : ℝ) / (T : ℝ)) +
        (W T ω - W T ω * ((T : ℝ) / (T : ℝ))) = y
      simp [hne]
  · intro ω t
    simp only [B, f, Z, ContinuousMap.add_apply,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
    change x + (y - x) * (((t : ℝ≥0) : ℝ) / (T : ℝ)) +
      (W t ω - W T ω * (((t : ℝ≥0) : ℝ) / (T : ℝ))) = _
    ring


end ProbabilityTheory
