/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.HoeffdingBounded

/-!
# Simultaneous concentration of likelihood contrasts on a finite family

Sources: W. Hoeffding, *Probability inequalities for sums of bounded random variables*, JASA 58
(1963), Theorem 2, with a union bound; Dinh and Ho (2021), doi:10.3934/math.2021513, Lemma 3.4.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

/-- A finite list of candidate models has a simultaneous Hoeffding bound for normalized
empirical log-likelihood contrasts. Each mean is under the true product law; loci need not be
identically distributed.
Hypotheses: finitely many candidates `F`, `k` independent locus outcomes with probability laws
`μᵢ`, and real weights with measurable log contrasts in `[-B,B]`. For positive densities these
contrasts are log likelihood ratios; the formula uses the total real logarithm.
The tolerance `t` is nonnegative; a zero denominator in the tail bound uses real division by zero.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, Lemma 3.4 (finite-net concentration step);
W. Hoeffding (1963), *Probability inequalities for sums of bounded random variables*, Theorem 2. -/
theorem finite_likelihood_concentration {k : ℕ} {Θ : Type*} (F : Finset Θ) {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] (μ : (i : Fin k) → Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (p₀ : (i : Fin k) → Y i → ℝ)
    (p : Θ → (i : Fin k) → Y i → ℝ) {B t : ℝ} (ht : 0 ≤ t)
    (hmeas : ∀ T ∈ F, ∀ i, Measurable fun y => Real.log (p₀ i y) - Real.log (p T i y))
    (hb : ∀ T ∈ F, ∀ i y, |Real.log (p₀ i y) - Real.log (p T i y)| ≤ B) :
    let P := Measure.pi μ
    let Z := fun T (i : Fin k) (x : (j : Fin k) → Y j) => Real.log (p₀ i (x i)) -
      Real.log (p T i (x i))
    P.real {x | ∃ T ∈ F, t ≤ |(1 / k : ℝ) * ∑ i, Z T i x -
      (1 / k : ℝ) * ∑ i, ∫ z, Z T i z ∂P|} ≤
        F.card * (2 * Real.exp (-2 * k * t^2 / (B - -B)^2)) := by
  classical
  intro P Z
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let bad (T : Θ) := {x | t ≤ |(1 / k : ℝ) * ∑ i, Z T i x -
    (1 / k : ℝ) * ∑ i, ∫ z, Z T i z ∂P|}
  have hind (T : Θ) (hT : T ∈ F) : ProbabilityTheory.iIndepFun (Z T) P :=
    ProbabilityTheory.iIndepFun_pi (μ := μ) (fun i => (hmeas T hT i).aemeasurable)
  have hZ (T : Θ) (hT : T ∈ F) : P.real (bad T) ≤
      2 * Real.exp (-2 * k * t^2 / (B - -B)^2) := by
    apply MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le (hind T hT)
      (fun i => ((hmeas T hT i).comp (measurable_pi_apply i)).aemeasurable) _ ht
    exact fun i => ae_of_all _ fun x => abs_le.mp (hb T hT i (x i))
  calc
    _ ≤ P.real (⋃ T ∈ F, bad T) := measureReal_mono (by intro x hx; simpa [bad] using hx)
    _ ≤ ∑ T ∈ F, P.real (bad T) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := (Finset.sum_le_sum hZ).trans_eq (by simp)

end ProbabilityTheory
