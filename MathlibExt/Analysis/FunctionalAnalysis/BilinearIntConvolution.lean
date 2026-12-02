/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bounded-input bounded-output stability for bilinear discrete convolution

For a continuous bilinear map, an absolutely summable integer-indexed kernel and a bounded
input, the norms of the convolution terms are summable at every output index without
assuming completeness. When the map has a complete codomain, the series converges there and
its sums define a bounded linear operator on the input. The kernel is the first argument
of the bilinear map. This generalizes the scalar sufficiency bound in Vetterli, Kovačević
and Goyal, *Foundations of Signal Processing*, §3.3, Theorem 3.8.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis

open scoped BoundedContinuousFunction

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

private theorem bilinearIntConvolution_term_bound (M : E →L[𝕜] F →L[𝕜] G) (h : ℤ → E)
    (x : ℤ →ᵇ F) (n k : ℤ) :
    ‖M (h k) (x (n - k))‖ ≤ ‖M‖ * ‖h k‖ * ‖x‖ :=
  (M.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) (mul_nonneg M.opNorm_nonneg (norm_nonneg _)))

/-- For a continuous bilinear map, the norms of the convolution terms at every output index
are summable when the kernel is absolutely summable and the input is bounded. The kernel
value at `k` is the first argument of the bilinear map, and the input value at `n - k` is the
second. -/
theorem summable_norm_bilinearIntConvolution_term (M : E →L[𝕜] F →L[𝕜] G) (h : ℤ → E)
    (hh : Summable fun k => ‖h k‖) (x : ℤ →ᵇ F) (n : ℤ) :
    Summable fun k => ‖M (h k) (x (n - k))‖ :=
  ((hh.mul_left ‖M‖).mul_right ‖x‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    (bilinearIntConvolution_term_bound M h x n)

/-- For an absolutely summable kernel, the norm of each convolution sample is bounded by
the bilinear operator norm times the sum of kernel norms times the input sup norm. The sum
is Lean's `tsum`; with a complete codomain, `summable_norm_bilinearIntConvolution_term`
ensures that the series converges. -/
theorem norm_bilinearIntConvolution_sample_le (M : E →L[𝕜] F →L[𝕜] G) (h : ℤ → E)
    (hh : Summable fun k => ‖h k‖) (x : ℤ →ᵇ F) (n : ℤ) :
    ‖∑' k, M (h k) (x (n - k))‖ ≤ ‖M‖ * (∑' k, ‖h k‖) * ‖x‖ :=
  tsum_of_norm_bounded ((hh.hasSum.mul_left ‖M‖).mul_right ‖x‖)
    (bilinearIntConvolution_term_bound M h x n)

private theorem bilinearIntConvolution_bound_nonneg (M : E →L[𝕜] F →L[𝕜] G) (h : ℤ → E) :
    0 ≤ ‖M‖ * (∑' k, ‖h k‖) :=
  mul_nonneg M.opNorm_nonneg (tsum_nonneg fun _ => norm_nonneg _)

variable [CompleteSpace G]

/-- The continuous linear operator sending a bounded input `x` to the sequence
`n ↦ ∑' k, M (h k) (x (n - k))`, for an absolutely summable kernel `h` and a continuous
bilinear map `M`. The codomain of `M` is complete, and the kernel is its first argument. -/
noncomputable def bilinearIntConvolution (M : E →L[𝕜] F →L[𝕜] G) (h : ℤ → E)
    (hh : Summable fun k => ‖h k‖) : (ℤ →ᵇ F) →L[𝕜] (ℤ →ᵇ G) := by
  let y (x : ℤ →ᵇ F) : ℤ →ᵇ G := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => ∑' k, M (h k) (x (n - k))) (‖M‖ * (∑' k, ‖h k‖) * ‖x‖)
    (norm_bilinearIntConvolution_sample_le M h hh x)
  let L : (ℤ →ᵇ F) →ₗ[𝕜] (ℤ →ᵇ G) :=
    { toFun := y
      map_add' := fun x z => by
        ext n
        change (∑' k, M (h k) (x (n - k) + z (n - k))) =
          (∑' k, M (h k) (x (n - k))) + ∑' k, M (h k) (z (n - k))
        simp only [map_add]
        exact (summable_norm_bilinearIntConvolution_term M h hh x n).of_norm.tsum_add
          (summable_norm_bilinearIntConvolution_term M h hh z n).of_norm
      map_smul' := fun c x => by
        ext n
        change (∑' k, M (h k) (c • x (n - k))) = c • ∑' k, M (h k) (x (n - k))
        simp only [map_smul]
        exact (summable_norm_bilinearIntConvolution_term M h hh x n).of_norm.tsum_const_smul c }
  exact L.mkContinuous (‖M‖ * (∑' k, ‖h k‖)) fun x =>
    (BoundedContinuousFunction.norm_le
      (mul_nonneg (mul_nonneg M.opNorm_nonneg (tsum_nonneg fun _ => norm_nonneg _))
        (norm_nonneg x))).2 (norm_bilinearIntConvolution_sample_le M h hh x)

/-- The pointwise value of the bounded-input convolution operator is its convolution series. -/
theorem bilinearIntConvolution_apply (M : E →L[𝕜] F →L[𝕜] G) (h : ℤ → E)
    (hh : Summable fun k => ‖h k‖) (x : ℤ →ᵇ F) (n : ℤ) :
    bilinearIntConvolution M h hh x n = ∑' k, M (h k) (x (n - k)) :=
  rfl

/-- **BIBO stability for bilinear discrete convolution.** For a continuous bilinear map `M`
with complete codomain and an absolutely summable integer-indexed kernel `h`, the operator
on bounded sequences has norm at most `‖M‖ * ∑' k, ‖h k‖`. In particular every output sample
is bounded in norm by this constant times the input sup norm. This is a sufficiency result,
not the converse. See Vetterli, Kovačević and Goyal, §3.3, Theorem 3.8, for the scalar case. -/
theorem norm_bilinearIntConvolution_le (M : E →L[𝕜] F →L[𝕜] G) (h : ℤ → E)
    (hh : Summable fun k => ‖h k‖) :
    ‖bilinearIntConvolution M h hh‖ ≤ ‖M‖ * (∑' k, ‖h k‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (bilinearIntConvolution_bound_nonneg M h)
  intro x
  exact (BoundedContinuousFunction.norm_le
    (mul_nonneg (bilinearIntConvolution_bound_nonneg M h) (norm_nonneg x))).2 fun n => by
      rw [bilinearIntConvolution_apply]
      exact norm_bilinearIntConvolution_sample_le M h hh x n

end MathlibExt.Analysis.FunctionalAnalysis
