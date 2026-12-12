/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Dirichlet

/-!
# The binary Dirichlet law and exchange of the two beta parameters
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- Reflecting a real variable about `1/2` exchanges the two beta density parameters, including
at and outside the endpoints, where both densities vanish. The identity also holds for the
totalized formulas at arbitrary real parameters.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, proof of Proposition 5.10; density calculation. -/
theorem betaPDF_one_sub (a b x : ℝ) : betaPDF a b (1 - x) = betaPDF b a x := by
  have h : (0 < 1 - x ∧ 1 - x < 1) ↔ (0 < x ∧ x < 1) := by
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  have hB : beta a b = beta b a := by simp only [beta, mul_comm (Real.Gamma a), add_comm a]
  simp only [betaPDF, betaPDFReal, h, sub_sub_cancel, hB]
  split
  · congr 1
    ring
  · rfl

/-- Reflection `x ↦ 1-x` pushes the beta measure with parameters `a,b` to that with parameters
`b,a`. This measure identity holds for all real parameters; for positive parameters it is an
identity of probability laws.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, proof of Proposition 5.10; derived here. -/
theorem map_one_sub_betaMeasure (a b : ℝ) :
    (betaMeasure a b).map (fun x ↦ 1 - x) = betaMeasure b a := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hm : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have hd (u v : ℝ) : Measurable (betaPDF u v) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal u v)
  rw [lintegral_map hF hm, betaMeasure, betaMeasure,
    lintegral_withDensity_eq_lintegral_mul volume (hd a b) (g := fun x ↦ F (1 - x)) (hF.comp hm),
    lintegral_withDensity_eq_lintegral_mul volume (hd b a) hF]
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).lintegral_comp
    ((hd b a).mul hF)
  simpa only [Pi.mul_apply, betaPDF_one_sub] using h

/-- For positive `a,b`, the two-coordinate Dirichlet law with ordered parameters `(a,b)` is
the image of `Beta(a,b)` by `x ↦ (x,1-x)`; the implicit coordinate is the second, not the first.
Sources: Johnson, Kotz and Balakrishnan, *Continuous Multivariate Distributions*, vol. 1,
2nd ed., ch. 49 (Dirichlet density); two-coordinate reduction derived here. -/
theorem dirichletMeasure_fin_two_eq_map_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dirichletMeasure ![a, b] = (betaMeasure a b).map (fun x : ℝ ↦ ![x, 1 - x]) := by
  have he := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hmap : Measurable (fun x : ℝ ↦ ![x, 1 - x]) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hD (x : ℝ) : dirichletDensity ![a, b] (fun _ : Fin 1 ↦ x) /
      ENNReal.ofReal (multiBeta ![a, b]) = betaPDF a b x := by
    have hm : multiBeta ![a, b] = beta a b := by
      simp [multiBeta, beta, Fin.prod_univ_two, Fin.sum_univ_two]
    rw [hm]
    by_cases hx : 0 < x ∧ x < 1
    · simp [dirichletDensity, betaPDF, betaPDFReal, hx, ← ENNReal.ofReal_div_of_pos (beta_pos ha hb),
        div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    · simp [dirichletDensity, betaPDF, betaPDFReal, hx]
  have hC (x : ℝ) : simplexCompletion (fun _ : Fin 1 ↦ x) = ![x, 1 - x] := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change Fin.snoc (α := fun _ : Fin 2 ↦ ℝ) (fun _ : Fin 1 ↦ x)
        (1 - ∑ _ : Fin 1, x) (Fin.last 1) = 1 - x
      simp only [Fin.snoc_last, Fin.sum_univ_one]
    · fin_cases j
      rfl
  apply Measure.ext_of_lintegral
  intro F hF
  rw [dirichletMeasure, lintegral_map hF (measurable_simplexCompletion 1),
    lintegral_withDensity_eq_lintegral_mul volume ((measurable_dirichletDensity ![a,b]).div_const _)
      (g := fun x ↦ F (simplexCompletion x)) (hF.comp (measurable_simplexCompletion 1)),
    lintegral_map hF hmap, betaMeasure, lintegral_withDensity_eq_lintegral_mul volume
      (f := betaPDF a b) (ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b))
      (g := fun x ↦ F ![x, 1 - x]) (hF.comp hmap)]
  let G := fun x : Fin 1 → ℝ ↦ dirichletDensity ![a, b] x / ENNReal.ofReal (multiBeta ![a, b]) *
    F (simplexCompletion x)
  change (∫⁻ x, G x) = _
  refine (MeasurePreserving.lintegral_map_equiv G _ he).trans ?_
  apply lintegral_congr
  intro x
  change _ * F (simplexCompletion (fun _ : Fin 1 ↦ x)) = betaPDF a b x * F ![x, 1 - x]
  rw [← hD x, hC x]

end ProbabilityTheory
