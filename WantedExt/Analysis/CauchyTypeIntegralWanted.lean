/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

public section

namespace WantedExt.Analysis.CauchyTypeIntegralWanted

noncomputable def contourParametrization {x y : ℂ} (η : Path x y) (a b t : ℝ) : ℂ :=
  η.extend ((t - a) / (b - a))

theorem contourParametrization_mem_range {x y : ℂ} (η : Path x y) (a b t : ℝ) :
    contourParametrization η a b t ∈ Set.range η :=
  η.extend_range.subset (Set.mem_range_self _)

theorem contourParametrization_image {x y : ℂ} (η : Path x y) (a b : ℝ)
    (hab : a < b) :
    contourParametrization η a b '' Set.Icc a b = Set.range η := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, _, rfl⟩
    exact contourParametrization_mem_range η a b t
  · rintro _ ⟨t, rfl⟩
    refine ⟨a + (b - a) * (t : ℝ), ⟨?_, ?_⟩, ?_⟩
    · nlinarith [t.property.1]
    · nlinarith [t.property.2]
    · unfold contourParametrization
      rw [show a + (b - a) * (t : ℝ) - a = (b - a) * (t : ℝ) by ring,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_gt hab))]
      exact η.extend_apply t.property

/-- The unnormalized Cauchy-type integral of a continuous density `g : K → ℂ` along an
oriented, regular, piecewise `C¹` contour is the function `G : ℂ ∖ K → ℂ` defined by
`G(z) = ∑_{k=0}^{n-1} ∫_{p k}^{p (k+1)} g(γ(t)) γ'_k(t)/(γ(t)-z) dt`, where
`γ'_k(t)` is the derivative of `γ` within `[p k, p (k+1)]`.
Here `a < b`, `η : [0,1] → ℂ` is a continuous path from `x` to `y`, and
`γ(t) = η((t-a)/(b-a))`, so `K = η([0,1]) = γ([a,b])`. A finite subdivision
`a = p 0 < ⋯ < p n = b` specifies the smooth pieces. On each closed piece `γ` is `C¹`
and its one-sided derivative is nonzero,
including at the endpoints. The parameter integral is taken over these pieces in increasing
order, using the derivative within each piece. No simplicity or closedness is required,
and no factor `1/(2πi)` is included.

Sources: George Cain, *Complex Analysis*,
[chapter 6](https://cain.math.gatech.edu/winter99/ch6.pdf#page=4), §6.2, printed p. 6.4;
[chapter 4](https://cain.math.gatech.edu/winter99/ch4.pdf#page=3), §§4.1–4.2,
pp. 4.2–4.3 and 4.5–4.6. -/
def_wanted cauchyTypeIntegral {x y : ℂ} (η : Path x y)
    (a b : ℝ) (hab : a < b) (n : ℕ) (p : ℕ → ℝ)
    (hp : ∀ k < n, p k < p (k + 1)) (hp0 : p 0 = a) (hpn : p n = b)
    (hpieces : ∀ k < n, ContDiffOn ℝ 1 (contourParametrization η a b)
      (Set.Icc (p k) (p (k + 1))))
    (hregular : ∀ k < n, ∀ t ∈ Set.Icc (p k) (p (k + 1)),
      derivWithin (contourParametrization η a b) (Set.Icc (p k) (p (k + 1))) t ≠ 0)
    (g : Set.range η → ℂ) (hg : Continuous g) :
    {G : {z : ℂ // z ∉ Set.range η} → ℂ // ∀ z,
      G z = ∑ k ∈ Finset.range n, ∫ t in p k..p (k + 1),
        g ⟨contourParametrization η a b t, contourParametrization_mem_range η a b t⟩ *
          derivWithin (contourParametrization η a b) (Set.Icc (p k) (p (k + 1))) t /
            (contourParametrization η a b t - z)}

end WantedExt.Analysis.CauchyTypeIntegralWanted
