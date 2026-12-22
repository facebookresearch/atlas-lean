/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AngularLogarithmTaylor
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Tests for the angular logarithm expansion

The private helper `MathlibExtTest.Combinatorics.AngularLogarithmTaylor.exponential_auxiliaryA`
identifies the exponential's first auxiliary function. At radius one, both Hayman auxiliary
coefficients equal one.
The corollary `MathlibExtTest.Combinatorics.AngularLogarithmTaylor.exponential_remainder`
checks the cubic remainder on a disc of radius two.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge
University Press (2009), §VIII.5.1, equations (46)–(48), p. 564,
https://ac.cs.princeton.edu/home/AC.pdf.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.AngularLogarithmTaylor

open scoped Topology

private lemma exponential_auxiliaryA : MetaMathlibExt.haymanAuxiliaryA Complex.exp =
    fun r : ℝ => r := by
  funext r
  simp [MetaMathlibExt.haymanAuxiliaryA, Complex.deriv_exp, Complex.exp_ne_zero]

example : MetaMathlibExt.haymanAuxiliaryA Complex.exp 1 = 1 ∧
    MetaMathlibExt.haymanAuxiliaryB Complex.exp 1 = 1 := by
  simp [exponential_auxiliaryA, MetaMathlibExt.haymanAuxiliaryB]

/-- `MathlibExtTest.Combinatorics.AngularLogarithmTaylor.exponential_remainder` specializes
the expansion to the exponential at radius one, with nonzero linear and quadratic terms. -/
theorem exponential_remainder :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun θ : ℝ =>
        Complex.log (Complex.exp (Complex.exp (Complex.I * (θ : ℂ)))) -
          (1 + Complex.I * (θ : ℂ) - ((θ ^ 2 / 2 : ℝ) : ℂ)))
      (fun θ : ℝ => θ ^ 3) := by
  have hG : AnalyticOn ℂ Complex.exp (Metric.ball (0 : ℂ) 2) :=
    fun _ _ => analyticAt_cexp.analyticWithinAt
  have hpos : ∀ᶠ x : ℝ in 𝓝 1,
      0 < (Complex.exp (x : ℂ)).re ∧ (Complex.exp (x : ℂ)).im = 0 := by
    exact Filter.Eventually.of_forall fun x => by
      rw [← Complex.ofReal_exp]
      exact ⟨Real.exp_pos x, rfl⟩
  have h := MetaMathlibExt.hayman_angular_logarithm_taylor Complex.exp 2 1 hG
    zero_lt_one (by norm_num) hpos
  have hlog : Complex.log (Complex.exp (1 : ℂ)) = 1 :=
    Complex.log_exp (by simpa using neg_lt_zero.mpr Real.pi_pos)
      (by simpa using Real.pi_pos.le)
  simpa [exponential_auxiliaryA, MetaMathlibExt.haymanAuxiliaryB, hlog] using h

end MathlibExtTest.Combinatorics.AngularLogarithmTaylor
