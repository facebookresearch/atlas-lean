/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.SKBrownianControlValue

/-!
# Tests for the zero-temperature SK Brownian control value
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.SKBrownianControlValueWanted
open scoped NNReal

namespace MathlibExtTest.Probability.SKBrownianControlValue

/-- The functional is `Φ 0 0 - (1/2) ∫₀¹ s γ(s) ds` for the supplied control value `Φ`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hBmeas : ∀ u, Measurable (B u)) (γ : ℝ → ℝ)
    (hγ : IsOrderParameter γ) :
    (skBrownianControlValue P B hB hBmeas γ hγ).1.2.1 =
      (skBrownianControlValue P B hB hBmeas γ hγ).1.1 0 0 -
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, s * γ s) :=
  (skBrownianControlValue P B hB hBmeas γ hγ).2.2.1

/-- The first state derivative is the derivative of the control value in the state. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hBmeas : ∀ u, Measurable (B u)) (γ : ℝ → ℝ)
    (hγ : IsOrderParameter γ) (x : ℝ) :
    (skBrownianControlValue P B hB hBmeas γ hγ).1.2.2.1 0 x =
      deriv ((skBrownianControlValue P B hB hBmeas γ hγ).1.1 0) x :=
  (skBrownianControlValue P B hB hBmeas γ hγ).2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ x

/-- The zero control is admissible: it is constant, hence progressive, and bounded by one. -/
example {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (hBmeas : ∀ u, Measurable (B u)) :
    IsAdmissibleControl B t hBmeas (fun _ _ => 0) :=
  ⟨fun _ => measurable_const, fun _ _ => by simp⟩

end MathlibExtTest.Probability.SKBrownianControlValue
