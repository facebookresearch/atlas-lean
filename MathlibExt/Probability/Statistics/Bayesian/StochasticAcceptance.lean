/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Exact noisy approximate Bayesian computation

At a fixed observation, the measurement density is a weight on parameter–simulation pairs.
An independent uniform draw implements acceptance by that weight divided by an envelope.
Marginalizing the accepted pairs integrates the measurement density against the simulator;
conditioning cancels the envelope without requiring a density for the simulator itself.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace MeasureTheory.Measure

/-- For any measure `μ` on a measurable space and measurable threshold `a` valued in `[0,1]`,
restrict the product of `μ` and the uniform probability on `[0,1]` to draws `(x,u)` with
`u ≤ a x`. Its first marginal has density `a` with respect to `μ`, including at `a = 0` or `1`.

Sources: Derived here from the uniform acceptance step in Schälte and Hasenauer (2020),
§2.3.3, <https://doi.org/10.1093/bioinformatics/btaa397>. -/
theorem fst_restrict_uniform_threshold {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {a : X → I} (ha : Measurable a) :
    ((μ.prod volume).restrict {p : X × I | p.2 ≤ a p.1}).fst =
      μ.withDensity (fun x ↦ ENNReal.ofReal (a x : ℝ)) := by
  have hA : MeasurableSet {p : X × I | p.2 ≤ a p.1} :=
    measurableSet_le measurable_snd (ha.comp measurable_fst)
  ext s hs
  rw [fst_apply hs, restrict_apply (measurable_fst hs), prod_apply ((measurable_fst hs).inter hA),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · have h : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ {p : X × I | p.2 ≤ a p.1}) = Iic (a x) := by
      ext u
      simp [hx]
    rw [h, unitInterval.volume_Iic, indicator_of_mem hx]
  · have h : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ {p : X × I | p.2 ≤ a p.1}) = ∅ := by
      ext u
      simp [hx]
    rw [h, measure_empty, indicator_of_notMem hx]

/-- Given an s-finite measure `μ`, an s-finite kernel `κ` on measurable spaces, and a jointly
measurable extended nonnegative weight `w`, the first marginal of their weighted joint law
has density `θ ↦ ∫ w(θ,y) κ(θ,dy)` relative to `μ`. No normalization is needed.

Sources: Derived here by marginalization, as in Schälte and Hasenauer (2020), §2.2 and
Theorem 1, <https://doi.org/10.1093/bioinformatics/btaa397>. -/
theorem fst_withDensity_compProd {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Θ) [SFinite μ] (κ : Kernel Θ Y) [IsSFiniteKernel κ]
    {w : Θ × Y → ℝ≥0∞} (hw : Measurable w) :
    ((μ ⊗ₘ κ).withDensity w).fst = μ.withDensity (fun θ ↦ ∫⁻ y, w (θ, y) ∂κ θ) := by
  ext s hs
  rw [fst_apply hs, withDensity_apply _ (measurable_fst hs), ← prod_univ,
    setLIntegral_compProd hw hs MeasurableSet.univ, withDensity_apply _ hs]
  simp

end MeasureTheory.Measure

namespace ProbabilityTheory

private lemma fst_smul_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (r : ℝ≥0∞) (μ : Measure (X × Y)) : (r • μ).fst = r • μ.fst :=
  Measure.map_smul r measurable_fst.aemeasurable

/-- **Exact noisy ABC.** Let `μ` be a prior probability measure and `κ` a Markov simulator on
measurable parameter and output spaces. At the fixed observed data, let `L (θ,y)` be the
jointly measurable nonnegative measurement likelihood, bounded everywhere by a finite constant
`c > 0`. Suppose the evidence `Z = ∫ q(θ) μ(dθ)` is positive, where
`q(θ) = ∫ L(θ,y) κ(θ,dy)`. Draw `(θ,y)` from the prior and simulator, and independently draw
`u` uniformly on `[0,1]`. Conditional on `u ≤ L(θ,y)/c`, the parameter law is a probability
measure and equals the noisy-model posterior `Z⁻¹ q(θ) μ(dθ)`.

Sources: Y. Schälte and J. Hasenauer, *Efficient exact inference for dynamical systems with
noisy measurements using sequential approximate Bayesian computation*, Bioinformatics 36 (2020),
§§2.2–2.4, Theorem 1, <https://doi.org/10.1093/bioinformatics/btaa397>. -/
theorem exact_noisy_abc {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (κ : Kernel Θ Y) [IsMarkovKernel κ]
    (L : Θ × Y → ℝ≥0) (hL : Measurable L) {c : ℝ≥0} (hc : 0 < c)
    (hbound : ∀ x, L x ≤ c) (hZ : 0 < ∫⁻ θ, ∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂κ θ ∂μ) :
    let q := fun θ ↦ ∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂κ θ
    let P := (μ ⊗ₘ κ).prod (volume : Measure I)
    let A := {z : (Θ × Y) × I | (z.2 : ℝ) ≤ (L z.1 : ℝ) / c}
    IsProbabilityMeasure (P[|A]).fst.fst ∧
      (P[|A]).fst.fst = (∫⁻ θ, q θ ∂μ)⁻¹ • μ.withDensity q := by
  intro q P A
  let a (x : Θ × Y) : I := ⟨(L x / c : ℝ≥0), (L x / c).coe_nonneg,
    by exact_mod_cast (div_le_one hc).2 (hbound x)⟩
  have ha : Measurable a := by dsimp [a]; fun_prop
  let r := (c : ℝ≥0∞)⁻¹
  have hr₀ : r ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top
  have hrfin : r ≠ ∞ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hc.ne')
  have hw : (fun x ↦ ENNReal.ofReal (a x : ℝ)) = r • (fun x ↦ (L x : ℝ≥0∞)) := by
    funext x
    change ENNReal.ofReal ((L x / c : ℝ≥0) : ℝ) = r * (L x : ℝ≥0∞)
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_div hc.ne', ENNReal.div_eq_inv_mul]
  have hpair : (P.restrict A).fst = (μ ⊗ₘ κ).withDensity (fun x ↦ ENNReal.ofReal (a x : ℝ)) :=
    Measure.fst_restrict_uniform_threshold _ ha
  have hL' : Measurable (fun x ↦ (L x : ℝ≥0∞)) := by fun_prop
  have hparam : (P.restrict A).fst.fst = r • μ.withDensity q := by
    rw [hpair, hw, withDensity_smul r hL', fst_smul_measure,
      Measure.fst_withDensity_compProd μ κ hL']
  have hmass : P A = r * ∫⁻ θ, q θ ∂μ := by
    calc
      P A = (P.restrict A).fst.fst univ := by
        simp only [Measure.fst_univ, Measure.restrict_apply_univ]
      _ = _ := by
        rw [hparam, Measure.smul_apply, smul_eq_mul, withDensity_apply _ .univ,
          Measure.restrict_univ]
  have hpos : P A ≠ 0 := by
    rw [hmass]
    exact mul_ne_zero hr₀ hZ.ne'
  letI : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hpos
  refine ⟨inferInstance, ?_⟩
  rw [cond, fst_smul_measure, fst_smul_measure, hparam, smul_smul, hmass,
    ENNReal.mul_inv (Or.inl hr₀) (Or.inl hrfin), mul_comm r⁻¹ _,
    ENNReal.inv_mul_cancel_right hr₀ hrfin]

end ProbabilityTheory
