/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.Multilinear
public import Mathlib.Basic.Real.Basic

/-!
# Almost multilinear matroids

A finite matroid is almost multilinear over a fixed field if scaled ranks of subspace
arrangements over that field can approximate its rank function uniformly on its ground set.
The approximation uses one arrangement and one positive integer scale for all subsets at once.

## References

* L. Kühne and G. Yashfe, *On entropic and almost multilinear representability of matroids*,
  [arXiv:2206.03465v3](https://arxiv.org/abs/2206.03465v3), Problem 1.3 and Definition 2.4.
-/

namespace Matroid

universe u v

/-- A finite matroid is almost multilinear over `K` if, to any positive accuracy, all its ranks
are approximated by the dimensions of sums of subspaces over `K` divided by a common positive
integer. On the finite ground set the pointwise strict inequalities below are equivalent to a
strict bound on the maximum error over all subsets. -/
@[expose] public def IsAlmostMultilinearOver (K : Type u) [Field K] {α : Type v} (M : Matroid α)
    [M.Finite] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : Module.Finite K V)
    (c : ℕ) (_ : 0 < c) (W : M.E → Submodule K V), ∀ S : Set M.E,
      |((M.eRk (Subtype.val '' S)).toNat : ℝ) -
        (Module.finrank K (⨆ e : S, W e.1 : Submodule K V) : ℝ) / c| < ε

/-- Every exact multilinear representation witnesses almost multilinearity over the same field:
its scaled dimension function has zero error on every ground-set subset. -/
public theorem IsMultilinearOver.isAlmostMultilinearOver {K : Type u} [Field K] {α : Type v}
    {M : Matroid α} [M.Finite] (h : IsMultilinearOver K M) : IsAlmostMultilinearOver K M := by
  obtain ⟨R⟩ := h
  intro ε hε
  refine ⟨R.V, inferInstance, inferInstance, inferInstance, R.scale, R.scale_pos, R.space, ?_⟩
  intro S
  have hc : (R.scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.scale_pos.ne'
  simpa only [R.finrank_eq, Nat.cast_mul, mul_div_cancel_left₀ _ hc, sub_self, abs_zero] using hε

end Matroid
