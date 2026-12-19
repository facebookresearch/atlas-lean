/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local error of Lie and Strang splitting in an induced operator norm

For fixed linear operators `A` and `B` on a finite-dimensional real normed space, with the
induced operator norm, the Lie step `exp (h • A) * exp (h • B)` differs from
`exp (h • (A + B))` by `(h ^ 2 / 2) • (A * B - B * A)` up to a term of norm `O(|h| ^ 3)`,
and the Strang step `exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A)` differs from it by
`O(|h| ^ 3)`. Real `d × d` matrices with the operator norm induced by a norm on `ℝ^d` are the
case of `ℝ^d` with that norm. The bounds specialize `local_errors`, whose constant is uniform
over generators with `‖A‖ + ‖B‖ ≤ M`.

Source: D. Lanser and J. G. Verwer, *Analysis of operator splitting for advection–diffusion–reaction
problems from air pollution modelling*, J. Comput. Appl. Math. 111 (1999), 201–216, §2, the Strang
splitting scheme (3) and the Baker–Campbell–Hausdorff formula (10), from which the leading
local-error terms follow formally, <https://ir.cwi.nl/pub/1206/1206D.pdf>. The bounds with
explicit constants are derived here.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError

open NormedSpace

/-- **Local error of Lie and Strang splitting.** Let `E` be a finite-dimensional real normed
space, for example `ℝ^d` with any norm, and let `A` and `B` be continuous linear operators on `E`,
with the induced operator norm (for `ℝ^d`, real `d × d` matrices). Then there are `C > 0` and
`h₀ > 0` such that for every real `h` with `|h| ≤ h₀`,
`‖exp (h • A) * exp (h • B) - exp (h • (A + B)) - (h ^ 2 / 2) • (A * B - B * A)‖ ≤ C * |h| ^ 3`
and
`‖exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A) - exp (h • (A + B))‖ ≤ C * |h| ^ 3`.
The space `E` may be zero, and `h` may be negative.

Source: D. Lanser and J. G. Verwer, *Analysis of operator splitting for advection–diffusion–reaction
problems from air pollution modelling*, J. Comput. Appl. Math. 111 (1999), 201–216, §2, the Strang
splitting scheme (3) and the Baker–Campbell–Hausdorff formula (10), from which the leading
local-error terms follow formally, <https://ir.cwi.nl/pub/1206/1206D.pdf>. The bounds are derived
here. -/
theorem operatorNorm_local_errors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A B : E →L[ℝ] E) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, |h| ≤ h₀ →
      ‖exp (h • A) * exp (h • B) - exp (h • (A + B)) - (h ^ 2 / 2) • (A * B - B * A)‖ ≤
          C * |h| ^ 3 ∧
        ‖exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A) - exp (h • (A + B))‖ ≤
          C * |h| ^ 3 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, 1, one_pos, one_pos, fun h _ => ?_⟩
    have hz (X : E →L[ℝ] E) : ‖X‖ = 0 :=
      le_antisymm (X.opNorm_le_bound le_rfl fun x => by
        rw [Subsingleton.elim (X x) 0, norm_zero, zero_mul]) (norm_nonneg X)
    rw [hz, hz]
    exact ⟨by positivity, by positivity⟩
  · obtain ⟨C, hC, hloc⟩ := local_errors (𝔸 := E →L[ℝ] E) (‖A‖ + ‖B‖) (by positivity)
    refine ⟨C, 1, hC, one_pos, fun h hh => ?_⟩
    obtain ⟨h₁, h₂⟩ := hloc A B h le_rfl hh
    have hc : (h ^ 2 / 2) • (A * B - B * A) = h ^ 2 • lieCoefficient A B := by
      rw [lieCoefficient, smul_smul]
      congr 1
      ring
    rw [hc]
    exact ⟨h₁, h₂⟩

end MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError

end
