/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OrnsteinUhlenbeckFirstPassage

/-!
# Tests for the mean first-passage time of the Ornstein–Uhlenbeck process

The measurable modification used by the verification theorem, for the deterministic path
`t ↦ t`, and the verification theorem read off for one level: the first passage time is finite
almost surely. The Siegert formula (`DomainsTest.Biology.Neuroscience.SiegertFormula`) applies
the theorem to a concrete process.
-/

@[expose] public section

open MeasureTheory Real Set ProbabilityTheory ProbabilityTheory.OrnsteinUhlenbeck
open scoped NNReal

namespace MathlibExtTest.Probability.OrnsteinUhlenbeckFirstPassage

/-- The modification lemma for the deterministic path `t ↦ t`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    ∃ X' : ℝ≥0 → Ω → ℝ, (∀ t, StronglyMeasurable (X' t)) ∧
      (∀ ω, Continuous fun t => X' t ω) ∧ ∀ᵐ ω ∂P, ∀ t, X' t ω = (t : ℝ) :=
  exists_measurable_modification (X := fun t _ => (t : ℝ)) (fun _ => aemeasurable_const)
    fun _ => NNReal.continuous_coe

/-- The first conclusion of the verification theorem: the passage time is finite almost
surely. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckFromZero θ σ X P) (hσ : σ ≠ 0)
    (hcont : ∀ ω, Continuous fun t => X t ω) {x₀ y : ℝ} (hxy : x₀ < y)
    {F F' F'' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF''c : Continuous F'') {C K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x ≤ y, |F x| ≤ C * exp (K * |x|)) (hb' : ∀ x ≤ y, |F' x| ≤ C * exp (K * |x|))
    (hb'' : ∀ x ≤ y, |F'' x| ≤ C * exp (K * |x|))
    (hgen : ∀ x ≤ y, ouGen θ σ F' F'' x = -1) (hFy : F y = 0) (hF0 : ∀ x ≤ y, 0 ≤ F x) :
    ∀ᵐ ω ∂P, hittingAfter (fun (t : ℝ≥0) ω => x₀ * exp (-θ * t) + X t ω) (Ici y) 0 ω ≠ ⊤ :=
  (hX.integral_hittingAfter hσ hcont hxy hF hF' hF''c hK hb hb' hb'' hgen hFy hF0).1

end MathlibExtTest.Probability.OrnsteinUhlenbeckFirstPassage
