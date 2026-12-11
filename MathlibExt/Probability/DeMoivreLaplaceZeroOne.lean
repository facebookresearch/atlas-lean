/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Probability.DeMoivreLaplace

/-!
# De Moivre–Laplace for `0`/`1` variables given by their probability of `0`

The De Moivre–Laplace limit theorem `ProbabilityTheory.deMoivreLaplace_tendstoInDistribution`
stated for independent measurable variables taking only the values `0` and `1`, each equal to `0`
with the same probability `q`, `0 < q < 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace ProbabilityTheory

/-- **De Moivre–Laplace for `0`/`1` variables with a common probability of `0`.** Let
$X_0, X_1, \dots$ be independent measurable real random variables on a probability space
$(\Omega, P)$, each taking only the values $0$ and $1$, with $P(X_i = 0) = q$ for all $i$ and
some $0 < q < 1$. Then the standardized partial sums
$(X_0 + \dots + X_{n-1} - n(1 - q))/\sqrt{nq(1-q)}$ converge in distribution to the standard
normal law. -/
theorem deMoivreLaplace_tendstoInDistribution_of_prob_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hind : iIndepFun X P) {q : ℝ} (hq : ∀ i, P.real {ω | X i ω = 0} = q)
    (hq0 : 0 < q) (hq1 : q < 1) :
    TendstoInDistribution (fun n ω => deMoivreLaplaceStandardized X (1 - q) n ω)
      atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  have hE : ∀ i, X i = (X i ⁻¹' {1}).indicator 1 := fun i => by
    funext ω
    rcases h01 i ω with h | h <;> simp [h]
  have hp : ∀ i, P.real (X i ⁻¹' {1}) = 1 - q := fun i => by
    have hcompl : X i ⁻¹' {1} = {ω | X i ω = 0}ᶜ := by
      ext ω
      rcases h01 i ω with h | h <;> simp [h]
    have hm : MeasurableSet {ω | X i ω = 0} := hX i (measurableSet_singleton 0)
    rw [hcompl, probReal_compl_eq_one_sub hm, hq i]
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 1 - q := fun i => by
    rw [hE i, integral_indicator_one (hX i (measurableSet_singleton 1)), hp i]
  have hmap : ∀ i, P.map (X i) = P.map (X 0) := fun i => by
    have hi := (hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := P)
      (hX i (measurableSet_singleton 1)).nullMeasurableSet).map_eq
    have h0 := (hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := P)
      (hX 0 (measurableSet_singleton 1)).nullMeasurableSet).map_eq
    rw [← hE i] at hi
    rw [← hE 0] at h0
    rw [hi, h0]
    simp only [hp]
  exact deMoivreLaplace_tendstoInDistribution X (sub_pos.mpr hq1) (by linarith)
    (fun i => Eventually.of_forall (h01 i)) hmean hind
    (fun i => ⟨(hX i).aemeasurable, (hX 0).aemeasurable, hmap i⟩)

end ProbabilityTheory
