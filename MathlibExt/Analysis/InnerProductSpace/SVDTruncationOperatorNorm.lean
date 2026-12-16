/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import MathlibExt.Analysis.InnerProductSpace.EckartYoung
import Mathlib.Order.Interval.Finset.Fin

/-!
# Attainment of the best low-rank approximation in operator norm

Truncating a specified singular value decomposition after its first $k$ positive terms gives
a map of rank exactly $k$. Its distance from the original map in operator norm is the first
omitted singular value.
-/

@[expose] public section

namespace LinearMap

open InnerProductSpace Module
open MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted

/-- **Attainment by truncating a singular value decomposition.** Let $T:E\to F$ be a linear map
between finite-dimensional real or complex inner product spaces. Suppose its positive singular
values in nonincreasing order are $s_0,\ldots,s_{m-1}$, and orthonormal families
$(e_i)$ and $(f_i)$ give the expansion $Tx=\sum_i s_i\langle e_i,x\rangle f_i$, with the inner
product linear in its second argument. For $0\leq k<m$, retain just the terms with $i<k$ to
obtain $S$. Then $S$ has rank $k$ and $\|T-S\|=s_k$ in operator norm.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §7F, 7.92, p. 284
(https://linear.axler.net/LADR4e.pdf), for the truncation with $1\leq k<m$ on nonzero
finite-dimensional spaces. The case $k=0$ is derived here. -/
theorem finrank_range_and_opNorm_sub_svd_truncation {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {m : ℕ} {e : Fin m → E} {f : Fin m → F} (T : E →ₗ[𝕜] F)
    (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f) (hs : ∀ i : Fin m, 0 < T.singularValues i)
    (hT : ∀ x, T x = ∑ i : Fin m, ((T.singularValues i : 𝕜) * inner 𝕜 (e i) x) • f i)
    (k : Fin m) :
    let S : E →ₗ[𝕜] F := ∑ i ∈ Finset.Iio k,
      (T.singularValues i : 𝕜) • (rankOne 𝕜 (f i) (e i)).toLinearMap
    finrank 𝕜 S.range = k.val ∧ ‖(T - S).toContinuousLinearMap‖ = T.singularValues k := by
  classical
  intro S
  let I := Finset.Iio k
  let c (x : E) (i : Fin m) := (T.singularValues i : 𝕜) * inner 𝕜 (e i) x
  have hS (x : E) : S x = ∑ i ∈ I, c x i • f i := by
    simp [S, I, c, LinearMap.sum_apply, smul_smul]
  have hrange : S.range = Submodule.span 𝕜 (Set.range fun i : I ↦ f i) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [hS]
      exact Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hi : (T.singularValues i.val : 𝕜) ≠ 0 := by exact_mod_cast (hs i).ne'
      apply (S.range.smul_mem_iff hi).mp
      refine ⟨e i, ?_⟩
      rw [hS]
      simp [c, orthonormal_iff_ite.mp he, Finset.sum_ite_eq', i.property]
  have hr : finrank 𝕜 S.range = k.val := by
    have hind : LinearIndependent 𝕜 (fun i : I ↦ f i) :=
      hf.linearIndependent.comp (fun i : I ↦ (i : Fin m)) Subtype.val_injective
    rw [hrange, finrank_span_eq_card hind, Fintype.card_coe, Fin.card_Iio]
  refine ⟨hr, le_antisymm ?_ ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (T.singularValues_nonneg k)
    intro x
    have htail : (T - S) x = ∑ i ∈ Iᶜ, c x i • f i := by
      rw [LinearMap.sub_apply, hS, hT, ← Finset.sum_add_sum_compl I (fun i ↦ c x i • f i),
        add_sub_cancel_left]
    have hpyth : ‖(T - S) x‖ ^ 2 = ∑ i ∈ Iᶜ, ‖c x i‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), htail, hf.inner_sum]
      simp [RCLike.conj_mul]
    apply le_of_sq_le_sq _ (mul_nonneg (T.singularValues_nonneg k) (norm_nonneg x))
    change ‖(T - S) x‖ ^ 2 ≤ _
    rw [hpyth, mul_pow]
    calc
      _ ≤ ∑ i ∈ Iᶜ, T.singularValues k ^ 2 * ‖inner 𝕜 (e i) x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hki : k ≤ i := by simpa [I] using hi
        simp only [c, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (T.singularValues_nonneg _),
          mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg _)
          (T.singularValues_antitone (show k.val ≤ i.val from hki)) 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact he.sum_inner_products_le x
  · rw [← eckartYoung_best_rank_approx_operator_norm T k.val]
    exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨S, hr.le, rfl⟩

end LinearMap
