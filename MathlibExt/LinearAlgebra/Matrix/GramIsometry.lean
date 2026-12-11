/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Gram matrices classify families up to isometry of their algebraic spans

The Gram matrix determines the inner products of all linear combinations of a family. In
particular, it determines which combinations vanish, without any independence hypothesis.

## Main results

* `Matrix.gram_eq_iff_exists_linearIsometryEquiv_span`: two labeled families have equal Gram
  matrices exactly when an isometry of their spans matches the labels.
-/

public section

open Submodule

namespace Matrix

/-- **Equal Gram matrices characterize linear isometry of the spans.** Let $(u_i)$ and $(v_i)$
be families with the same labels in two real or two complex inner product spaces. Their
Gram matrices are equal if and only if a linear isometric isomorphism between their algebraic
spans takes $u_i$ to $v_i$ for every $i$. Neither family need be linearly independent.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6A, Exercise 7, p. 192](https://linear.axler.net/LADR4e.pdf#page=206), for the norm identity
under swapping two vectors with real coefficients. The classification of arbitrarily indexed
families by their full real or complex Gram matrices is derived here. -/
theorem gram_eq_iff_exists_linearIsometryEquiv_span {𝕜 ι E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (u : ι → E) (v : ι → F) : gram 𝕜 u = gram 𝕜 v ↔
      ∃ e : span 𝕜 (Set.range u) ≃ₗᵢ[𝕜] span 𝕜 (Set.range v),
        ∀ i, (e ⟨u i, subset_span (Set.mem_range_self i)⟩ : F) = v i := by
  classical
  let a (i : ι) : span 𝕜 (Set.range u) := ⟨u i, subset_span (Set.mem_range_self i)⟩
  let b (i : ι) : span 𝕜 (Set.range v) := ⟨v i, subset_span (Set.mem_range_self i)⟩
  constructor
  · intro h
    let f := Finsupp.linearCombination 𝕜 a
    let g := Finsupp.linearCombination 𝕜 b
    have hf : Function.Surjective f := (span_range_eq_top_iff_surjective_finsuppLinearCombination
      𝕜 (v := a)).mp ((span_range_subtype_eq_top_iff _ (fun i ↦ (a i).property)).mpr rfl)
    have hg : Function.Surjective g := (span_range_eq_top_iff_surjective_finsuppLinearCombination
      𝕜 (v := b)).mp ((span_range_subtype_eq_top_iff _ (fun i ↦ (b i).property)).mpr rfl)
    have hpair (c d : ι →₀ 𝕜) : inner 𝕜 (f c) (f d) = inner 𝕜 (g c) (g d) := by
      have hab (i j : ι) : inner 𝕜 (a i) (a j) = inner 𝕜 (b i) (b j) := congrFun (congrFun h i) j
      simp only [f, g, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hab]
    have hker : f.ker = g.ker := by
      ext c
      simpa only [LinearMap.mem_ker, inner_self_eq_zero] using
        (congrArg (· = 0) (hpair c c)).to_iff
    let e := (f.quotKerEquivOfSurjective hf).symm ≪≫ₗ
      (quotEquivOfEq _ _ hker) ≪≫ₗ g.quotKerEquivOfSurjective hg
    have he (c) : e (f c) = g c := by simp [e]
    have hiso (x y) : inner 𝕜 (e x) (e y) = inner 𝕜 x y := by
      obtain ⟨c, rfl⟩ := hf x
      obtain ⟨d, rfl⟩ := hf y
      simpa only [he] using (hpair c d).symm
    refine ⟨e.isometryOfInner hiso, fun i ↦ ?_⟩
    have hi : e (a i) = b i := by simpa [f, g] using he (Finsupp.single i 1)
    exact congrArg Subtype.val hi
  · rintro ⟨e, he⟩
    ext i j
    have hi (k) : e (a k) = b k := Subtype.ext (he k)
    exact (by simpa only [hi] using (e.inner_map_map (a i) (a j)).symm :
      inner 𝕜 (a i) (a j) = inner 𝕜 (b i) (b j))

end Matrix
