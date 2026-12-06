/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.Analysis.LaplaceTransform.ExponentialBound

@[expose] public section

namespace MathlibExt.Analysis.LaplaceConvolutionWanted

open MeasureTheory Set

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

@[instance_reducible, local instance]
private noncomputable def matrixContinuousENorm {m n : Type*}
    [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℂ) :=
  inferInstanceAs (ContinuousENorm (m → n → ℂ))

/-- Finite matrix-vector multiplication, with the elementwise supremum norm on matrices. -/
public noncomputable def matrixMulVec {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℂ →L[ℂ] (n → ℂ) →L[ℂ] (m → ℂ) :=
  ((LinearMap.toContinuousLinearMap :
    ((n → ℂ) →ₗ[ℂ] (m → ℂ)) ≃ₗ[ℂ] ((n → ℂ) →L[ℂ] (m → ℂ))).toLinearMap.comp
      (Matrix.mulVecBilin ℂ ℂ)).toContinuousLinearMap

/-- **Laplace transform of a causal convolution.** For locally Bochner-integrable causal signals
in complex Banach spaces with a common almost everywhere bound `M * exp (a * t)` on `[0, ∞)`,
where `M ≥ 0`, both input transforms and the convolution transform converge when `a < s.re`.
The convolution under a continuous complex bilinear map `B` transforms to
`B (laplace h s) (laplace x s)`. Here `posConvolution` is the integral of
`B (h τ) (x (t - τ))` over `0..t` for `t > 0`, and zero for `t ≤ 0`, agreeing with the
zero-length integral at zero. Taking `B` to be complex scalar multiplication gives the
scalar-kernel statement; finite matrix-vector multiplication gives the matrix refinement
with the kernel transform acting on the vector transform in that order. Matrices carry the
elementwise supremum norm, so the growth bound is equivalent to the same bound on every entry;
finite vectors carry their usual supremum norm.

Source: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*,
Cambridge University Press, free version v1.1 (2014), §4.4.6, Definition 4.12 and Table 4.2,
pp. 379–380, https://fourierandwavelets.org/FSP_v1.1_2014.pdf.
The bilateral scalar convolution rule is stated here in its one-sided causal bilinear form. -/
public theorem_wanted hasLaplace_posConvolution
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (B : E →L[ℂ] F →L[ℂ] G) {h : ℝ → E} {x : ℝ → F}
    (hh : LocallyIntegrable h volume) (hx : LocallyIntegrable x volume)
    (hh0 : ∀ t < 0, h t = 0) (hx0 : ∀ t < 0, x t = 0)
    {a M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂volume.restrict (Ici 0),
      ‖h t‖ ≤ M * Real.exp (a * t) ∧ ‖x t‖ ≤ M * Real.exp (a * t))
    {s : ℂ} (hs : a < s.re) :
    LaplaceConvergent h s ∧ LaplaceConvergent x s ∧
      HasLaplace (posConvolution h x (B.bilinearRestrictScalars ℝ)) s
        (B (laplace h s) (laplace x s))

end MathlibExt.Analysis.LaplaceConvolutionWanted
