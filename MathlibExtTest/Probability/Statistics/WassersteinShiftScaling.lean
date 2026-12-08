/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WassersteinShiftScaling

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.Probability.Statistics.MallowsMetric

namespace MathlibExtTest.Probability.Statistics.WassersteinShiftScaling

/-- The Dirac probability measure at a real number. -/
noncomputable abbrev δ (x : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩

/-- The bound for laws is attained by Dirac masses: for `ρ = δ_r`, `ν = δ_a` and `μ = δ_b` both
sides equal `|γ| |a - b|`, so the factor `|γ|` cannot be lowered, for any real `γ`. -/
example {p : ℝ} (hp : 1 ≤ p) (γ r a b : ℝ) :
    wasserstein p (conv (δ r) ((δ a).map (γ * ·))) (conv (δ r) ((δ b).map (γ * ·))) =
      ENNReal.ofReal |γ| * wasserstein p (δ a) (δ b) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmap : ∀ x, (δ x).map (γ * ·) = δ (γ * x) := fun x ↦
    Subtype.ext (Measure.map_dirac' (measurable_const_mul γ) x)
  have hconv : ∀ x y, conv (δ x) (δ y) = δ (x + y) := fun x y ↦
    Subtype.ext (Measure.dirac_conv_dirac x y)
  rw [hmap, hmap, hconv, hconv, wasserstein_dirac hp0, wasserstein_dirac hp0]
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_mul (abs_nonneg γ), ← abs_mul]
  congr 2
  ring

/-- The hypotheses of the random-variable form can all be met, for any laws `ρ, ν, μ`: under
the product law `ρ ⊗ (ν ⊗ μ)` on `ℝ × ℝ × ℝ`, the first coordinate `R ∼ ρ` is independent of
`U ∼ ν`, the second, and of `V ∼ μ`, the third. -/
example (γ : ℝ) (ρ ν μ : ProbabilityMeasure ℝ) :
    wasserstein 2 ((ρ.prod (ν.prod μ)).map (fun ω ↦ ω.1 + γ * ω.2.1))
        ((ρ.prod (ν.prod μ)).map (fun ω ↦ ω.1 + γ * ω.2.2)) ≤
      ENNReal.ofReal |γ| * wasserstein 2 ν μ := by
  set P : ProbabilityMeasure (ℝ × ℝ × ℝ) := ρ.prod (ν.prod μ) with hP
  have hind : IndepFun Prod.fst Prod.snd (P : Measure (ℝ × ℝ × ℝ)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [hP]
  have hfst : P.map Prod.fst = ρ := ProbabilityMeasure.map_fst_prod ρ (ν.prod μ)
  have hsnd : P.map Prod.snd = ν.prod μ := ProbabilityMeasure.map_snd_prod ρ (ν.prod μ)
  have hlaw : ∀ {f : ℝ × ℝ → ℝ}, Measurable f →
      P.map (f ∘ Prod.snd) = (ν.prod μ).map f := fun {f} hf ↦ by
    rw [← hsnd]
    exact Subtype.ext (Measure.map_map hf measurable_snd).symm
  exact (wasserstein_indep_shift_scaling_le one_le_two γ ρ ν μ).2 P measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable
    (hind.comp measurable_id measurable_fst) (hind.comp measurable_id measurable_snd) hfst
    ((hlaw measurable_fst).trans (ProbabilityMeasure.map_fst_prod ν μ))
    ((hlaw measurable_snd).trans (ProbabilityMeasure.map_snd_prod ν μ))

end MathlibExtTest.Probability.Statistics.WassersteinShiftScaling
