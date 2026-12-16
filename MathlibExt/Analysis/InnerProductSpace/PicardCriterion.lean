/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Picard's criterion for exact data

The normalized singular coefficients of exact data are the Fourier coefficients of any
preimage in the right singular system. Their synthesis therefore projects that preimage
onto the orthogonal complement of the kernel.

## References

* [C. Clason, *Regularization of Inverse Problems* (§3.1, Definition 3.2, Lemma 3.4,
  Theorem 3.5 and Corollary 3.8; §3.2, Theorem 3.10, (3.13)–(3.14),
  pp. 23–24)][clason2021regularization].
* [B. Jin, *Computational Inverse Problems* (Lecture 2, slides 5–7)][jin2024computational2].
-/

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

section

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- View the orthonormal family as a Hilbert basis of its closed span, not of the ambient space.
private theorem hasSum_closedSpan_projection {v : ι → E} (hv : Orthonormal ℝ v)
    {K : Submodule ℝ E} [CompleteSpace K]
    (hK : (Submodule.span ℝ (Set.range v)).topologicalClosure = K) (x : E) :
    HasSum (fun i => inner ℝ x (v i) • v i) (K.starProjection x) := by
  let w := Set.codRestrict v K fun i => hK ▸
    (Submodule.span ℝ (Set.range v)).le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)
  have hmap : (Submodule.span ℝ (Set.range w)).map K.subtype = Submodule.span ℝ (Set.range v) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hd : ⊤ ≤ (Submodule.span ℝ (Set.range w)).topologicalClosure := by
    intro z _
    apply closure_subtype.mpr
    change (z : E) ∈ ((Submodule.span ℝ (Set.range w)).map K.subtype).topologicalClosure
    rw [hmap, hK]
    exact z.property
  let B := HilbertBasis.mk (hv.codRestrict K _) hd
  have hB (i : ι) : (B i : E) = v i := by simp [B, HilbertBasis.coe_mk, Set.codRestrict]
  simpa only [map_smul, Submodule.subtypeL_apply, Submodule.starProjection_apply, hB,
    real_inner_comm x] using (B.hasSum_orthogonalProjectionOnto x).mapL K.subtypeL

-- Two solutions differ by a kernel vector, so Pythagoras is strict unless they coincide.
private theorem norm_lt_of_mem_orthogonal_ker {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : E →L[ℝ] F) {x z : E} (hz : z ∈ A.kerᗮ)
    (heq : A x = A z) (hne : x ≠ z) : ‖z‖ < ‖x‖ := by
  have hk : x - z ∈ A.ker := LinearMap.sub_mem_ker_iff.mpr heq
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - z) z
    (Submodule.inner_right_of_mem_orthogonal hk hz)
  rw [sub_add_cancel] at h
  rw [mul_self_lt_mul_self_iff (norm_nonneg z) (norm_nonneg x), h]
  exact lt_add_of_pos_left _ (mul_self_pos.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

end

-- In an infinite initial segment, every sufficiently late numbered mode violates the bound.
private theorem eventually_small_singular_modes {I : Set ℕ} (hI : IsLowerSet I)
    (hinf : I.Infinite) {s : I → ℝ} (hs : ∀ i, 0 < s i) (hmono : Antitone s)
    (hlim : Tendsto s cofinite (𝓝 0)) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ i : I, (i : ℕ) = n ∧ C * s i < 1 := by
  have := hinf.to_subtype
  have ht : Tendsto (fun i => max C 0 * s i) cofinite (𝓝 0) := by
    simpa using hlim.const_mul (max C 0)
  obtain ⟨j, hj⟩ := (ht.eventually_lt_const zero_lt_one).exists
  filter_upwards [eventually_ge_atTop (j : ℕ)] with n hn
  obtain ⟨l, hl, hnl⟩ := Set.infinite_iff_exists_gt.mp hinf n
  let i : I := ⟨n, hI hnl.le hl⟩
  exact ⟨i, rfl, (mul_le_mul (le_max_left C 0) (hmono (show j ≤ i from hn))
    (hs i).le (le_max_right C 0)).trans_lt hj⟩

-- Truncation works for any finite set of singular modes, including the empty set.
private theorem exists_finite_mode_inverse {ι E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A : E →L[ℝ] G) {s : ι → ℝ} {u : ι → G} {v : ι → E} (hs : ∀ i, 0 < s i)
    (hv : ∀ i, v i ∈ A.kerᗮ) (hAv : ∀ i, A (v i) = s i • u i) (F : Finset ι) (y : G) :
    ∃ R : G →L[ℝ] E, (∀ z, R z = ∑ i ∈ F, (inner ℝ z (u i) / s i) • v i) ∧
      let p := ∑ i ∈ F, inner ℝ y (u i) • u i
      A (R y) = p ∧ ∀ x, A x = p → x ≠ R y → ‖R y‖ < ‖x‖ := by
  let R : G →L[ℝ] E := ∑ i ∈ F, (innerSL ℝ (u i)).smulRight ((s i)⁻¹ • v i)
  have hR (z : G) : R z = ∑ i ∈ F, (inner ℝ z (u i) / s i) • v i := by
    simp only [R, sum_apply, smulRight_apply, innerSL_apply_apply, smul_smul, div_eq_mul_inv,
      real_inner_comm z]
  refine ⟨R, hR, ?_⟩
  intro p
  have himage : A (R y) = p := by
    simp only [p, hR, map_sum, map_smul, hAv, smul_smul, div_mul_cancel₀ _ (hs _).ne']
  refine ⟨himage, fun x hx => norm_lt_of_mem_orthogonal_ker A ?_ (hx.trans himage.symm)⟩
  rw [hR]
  exact A.kerᗮ.sum_mem fun i _ => A.kerᗮ.smul_mem _ (hv i)

public section

/-- **Picard criterion for a compact operator.** Let $A:H_1\to H_2$ be compact and linear
between real Hilbert spaces, with singular system $(s_i,u_i,v_i)$ indexed by an initial
segment $I$ of the natural numbers (possibly empty or infinite). The positive singular values
are nonincreasing and tend to zero in the infinite case. The left and right vectors form
orthonormal bases of $\overline{\operatorname{ran} A}$ and $(\ker A)^\perp$, respectively,
with $Av_i=s_i u_i$ and $A^*u_i=s_i v_i$. Write $P$ for the orthogonal projection onto
$\overline{\operatorname{ran} A}$ and $b_i(y)=\langle y,u_i\rangle/s_i$.

For $y\in H_2$, the equation $Ax=y$ is solvable exactly when $Py=y$ and
$\sum_{i\in I}|b_i(y)|^2<\infty$. In that case $x^\dagger=\sum_{i\in I}b_i(y)v_i$
converges in norm, and the solution set is $x^\dagger+\ker A$. The vector $x^\dagger$ lies
in $(\ker A)^\perp$ and uniquely minimizes the norm among all solutions. Perturbing $y$ by
$\delta u_i$, for $\delta>0$, perturbs this minimizer by $(\delta/s_i)v_i$. If the range
is infinite-dimensional, the map taking exact data to their minimum-norm solutions is unbounded.

For each $k\ge 1$, retaining only the first $k$ terms (all available terms if there are fewer)
gives a bounded linear map of the data. It gives the unique minimum-norm solution for the data
orthogonally projected onto the span of the retained left singular vectors.

Source: C. Clason, [*Regularization of Inverse Problems*](https://arxiv.org/abs/2001.00617v2),
8 February 2021, §3.1, Definition 3.2, Lemma 3.4, Theorem 3.5 and Corollary 3.8; §3.2,
Theorem 3.10, (3.13)–(3.14) and the subsequent discussion of noise (pp. 23–24).

Source: B. Jin, [*Computational Inverse Problems*, Lecture 2](https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect2.pdf),
autumn 2024, slide 5 (solvability and the solution set), slides 6–7 (truncation). -/
theorem picard_criterion
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (hA : IsCompactOperator A) (I : Set ℕ) (hI : IsLowerSet I)
    (s : I → ℝ) (u : I → H₂) (v : I → H₁) (hs : ∀ i, 0 < s i) (hmono : Antitone s)
    (hlim : Tendsto s cofinite (𝓝 0)) (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hleft : (Submodule.span ℝ (Set.range u)).topologicalClosure = A.range.topologicalClosure)
    (hright : (Submodule.span ℝ (Set.range v)).topologicalClosure = A.kerᗮ)
    (hAv : ∀ i, A (v i) = s i • u i) (hAu : ∀ i, A.adjoint (u i) = s i • v i) (y : H₂) :
    let b (z : H₂) (i : I) := inner ℝ z (u i) / s i
    let m (z : H₂) := ∑' i, b z i • v i
    letI := Submodule.topologicalClosure.completeSpace A.range
    ((∃ x, A x = y) ↔ y = A.range.topologicalClosure.starProjection y ∧
      Summable (fun i => (b y i) ^ 2)) ∧
    ((∃ x, A x = y) → HasSum (fun i => b y i • v i) (m y) ∧ m y ∈ A.kerᗮ ∧
      (∀ x, A x = y ↔ ∃ x₀ ∈ A.ker, x = m y + x₀) ∧
      (∀ x, A x = y → x ≠ m y → ‖m y‖ < ‖x‖) ∧
      ∀ i (δ : ℝ), 0 < δ → m (y + δ • u i) = m y + (δ / s i) • v i) ∧
    (¬ FiniteDimensional ℝ A.range → ∀ C : ℝ, ∃ z ∈ A.range, C * ‖z‖ < ‖m z‖) ∧
    (∀ k : ℕ, 0 < k →
      let F := (Finset.range k).preimage (fun i : I => (i : ℕ)) Subtype.val_injective.injOn
      ∃ R : H₂ →L[ℝ] H₁, (∀ z, R z = ∑ i ∈ F, b z i • v i) ∧
        let p := ∑ i ∈ F, inner ℝ y (u i) • u i
        A (R y) = p ∧ ∀ x, A x = p → x ≠ R y → ‖R y‖ < ‖x‖) := by
  classical
  intro b m
  have hb (x : H₁) (i : I) : b (A x) i = inner ℝ x (v i) := by
    simp only [b, ← A.adjoint_inner_right, hAu, real_inner_smul_right,
      mul_div_cancel_left₀ _ (hs i).ne']
  have hseries (x : H₁) : HasSum (fun i => b (A x) i • v i) (A.kerᗮ.starProjection x) := by
    simpa only [hb] using hasSum_closedSpan_projection hv hright x
  have hm (x : H₁) : m (A x) = A.kerᗮ.starProjection x := (hseries x).tsum_eq
  have hmem (i : I) : v i ∈ A.kerᗮ := hright ▸
    (Submodule.span ℝ (Set.range v)).le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)
  have hforward (x : H₁) : A x = A.range.topologicalClosure.starProjection (A x) ∧
      Summable (fun i => (b (A x) i) ^ 2) := by
    have hx : A x ∈ A.range.topologicalClosure := A.range.le_topologicalClosure ⟨x, rfl⟩
    refine ⟨(Submodule.starProjection_eq_self_iff.mpr hx).symm, ?_⟩
    simpa only [hb, real_inner_comm x, Real.norm_eq_abs, sq_abs] using hv.inner_products_summable x
  have hback (z : H₂) (hz : z = A.range.topologicalClosure.starProjection z)
      (hsq : Summable (fun i => (b z i) ^ 2)) : A (m z) = z := by
    have hsum : Summable (fun i => b z i • v i) :=
      (hv.orthogonalFamily.summable_iff_norm_sq_summable (b z)).2 (by simpa using hsq)
    have hmap := hsum.hasSum.map A (hA.continuous (f := A.toLinearMap))
    refine (HasSum.unique ?_ (hasSum_closedSpan_projection hu hleft z)).trans hz.symm
    apply hmap.congr_fun
    intro i
    simp [b, hAv, smul_smul, (hs i).ne']
  refine ⟨⟨?_, fun ⟨hp, hsq⟩ => ⟨m y, hback y hp hsq⟩⟩, ?_, ?_,
    fun _ _ => exists_finite_mode_inverse A hs hmem hAv _ y⟩
  · rintro ⟨x, rfl⟩
    exact hforward x
  · rintro ⟨x, rfl⟩
    have hsol := hback (A x) (hforward x).1 (hforward x).2
    have hmker : m (A x) ∈ A.kerᗮ := hm x ▸ A.kerᗮ.starProjection_apply_mem x
    refine ⟨(hseries x).summable.hasSum, hmker, ?_, ?_, ?_⟩
    · intro w
      constructor
      · intro hw
        exact ⟨w - m (A x), LinearMap.sub_mem_ker_iff.mpr (hw.trans hsol.symm), by abel⟩
      · rintro ⟨d, hd, rfl⟩
        rw [map_add, hsol, show A d = 0 from hd, add_zero]
    · exact fun w hw => norm_lt_of_mem_orthogonal_ker A hmker (hw.trans hsol.symm)
    · intro i δ _
      have he : A (x + (δ / s i) • v i) = A x + δ • u i := by
        simp [hAv, smul_smul, (hs i).ne']
      rw [← he, hm, hm, map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr (hmem i)]
  · intro hdim C
    have hinf : I.Infinite := by
      intro hfin
      have := hfin.to_subtype
      have := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
      apply hdim <| Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ (Set.range u)) ?_
      rw [← (Submodule.span ℝ (Set.range u)).topologicalClosure_eq_self, hleft]
      exact A.range.le_topologicalClosure
    obtain ⟨_, i, _, hi⟩ := (eventually_small_singular_modes hI hinf hs hmono hlim C).exists
    refine ⟨A (v i), ⟨v i, rfl⟩, ?_⟩
    rw [hm, Submodule.starProjection_eq_self_iff.mpr (hmem i), hAv]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (hs i), hu.1, hv.1, mul_one] using hi

end

end ContinuousLinearMap
