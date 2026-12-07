/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.ResolventTransform

open MeasureTheory

namespace WantedExt.Probability.StieltjesTransform

/-- The Stieltjes transform of a probability measure `μ` on `ℝ` is
`m_μ(z) = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ` on the open upper half-plane
`{z : ℂ | 0 < z.im}`, where it is holomorphic. We reuse Mathlib's
`resolventTransform`; integrability records that the defining integral converges.

Sources: G. W. Anderson, A. Guionnet and O. Zeitouni,
*An Introduction to Random Matrices* (2010), Chapter 2, §2.4,
https://doi.org/10.1017/CBO9780511801334;
Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*,
2nd ed. (2010), Appendix B, https://link.springer.com/book/10.1007/978-1-4419-0661-8. -/
public theorem_wanted stieltjesTransform (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ (z : ℂ), 0 < z.im →
      Integrable (fun x : ℝ => ((x : ℂ) - z)⁻¹) μ ∧
        resolventTransform μ z = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ) ∧
    DifferentiableOn ℂ (resolventTransform μ) {z : ℂ | 0 < z.im}

end WantedExt.Probability.StieltjesTransform
