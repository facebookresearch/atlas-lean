/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.InnerProductSpace.CompactSelfAdjointMaximumPrinciple


/-!
# Singular value expansion of a compact operator

A compact operator between real Hilbert spaces admits a finite or infinite singular system.

Sources: C. Clason, *Regularization of Inverse Problems*, arXiv:2001.00617v2,
https://arxiv.org/abs/2001.00617v2, §2.3, Theorem 2.5, and §3.2, Theorem 3.9 and its proof
(pp. 21–23); B. Jin, *Computational Inverse Problems*, autumn 2024, Lecture 2, slide 4,
https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect2.pdf.
-/

namespace MathlibExt.Analysis.InnerProductSpace.CompactOperatorSingularValueExpansion

open Filter Topology

private theorem eigenvalue_pos
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) {x : H₁} {r : ℝ} (hx : ‖x‖ = 1) (hr : r ≠ 0)
    (he : (A.adjoint ∘L A) x = r • x) : 0 < r := by
  have hn := A.apply_norm_sq_eq_inner_adjoint_left x
  simp only [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow,
    mul_one, RCLike.re_to_real] at hn
  exact lt_of_le_of_ne (hn ▸ sq_nonneg ‖A x‖) (Ne.symm hr)

private theorem system_of_eigenvectors
    {H₁ H₂ ι : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (s : ι → ℝ) (v : ι → H₁)
    (hs : ∀ i, 0 < s i) (hv : Orthonormal ℝ v)
    (he : ∀ i, (A.adjoint ∘L A) (v i) = s i ^ 2 • v i)
    (hz : ∀ x : H₁, (∀ i, inner ℝ x (v i) = 0) → (A.adjoint ∘L A) x = 0) :
    let u := fun i => (s i)⁻¹ • A (v i)
    Orthonormal ℝ u ∧
    (∀ x : H₁, HasSum (fun i => (s i * inner ℝ x (v i)) • u i) (A x)) ∧
    (∀ i, A (v i) = s i • u i) ∧
    (∀ i, A.adjoint (u i) = s i • v i) ∧
    (Submodule.span ℝ (Set.range v)).topologicalClosure = (LinearMap.ker A.toLinearMap)ᗮ ∧
    (Submodule.span ℝ (Set.range u)).topologicalClosure =
      (LinearMap.range A.toLinearMap).topologicalClosure := by
  classical
  dsimp only
  let u := fun i => (s i)⁻¹ • A (v i)
  have hne : ∀ i, s i ≠ 0 := fun i => ne_of_gt (hs i)
  have hAv : ∀ i, A (v i) = s i • u i := by
    intro i
    simp [u, smul_smul, hne]
  have hAu : ∀ i, A.adjoint (u i) = s i • v i := by
    intro i
    change A.adjoint ((s i)⁻¹ • A (v i)) = _
    rw [map_smul]
    change (s i)⁻¹ • (A.adjoint ∘L A) (v i) = _
    rw [he, smul_smul]
    congr 1
    field_simp
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : inner ℝ (A (v i)) (A (v j)) =
        s i ^ 2 * inner ℝ (v i) (v j) := by
      rw [← A.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, he,
        real_inner_smul_left]
    simp only [u, real_inner_smul_left, real_inner_smul_right, hij,
      orthonormal_iff_ite.mp hv i j]
    split_ifs with h
    · subst j
      field_simp [hne i]
    · ring
  let S := Submodule.span ℝ (Set.range v)
  have horth : Sᗮ = LinearMap.ker A.toLinearMap := by
    apply le_antisymm
    · intro x hx
      have hxv : ∀ i, inner ℝ x (v i) = 0 := fun i =>
        (Submodule.mem_orthogonal' S x).mp hx (v i) (Submodule.subset_span ⟨i, rfl⟩)
      have hxT : x ∈ (A.adjoint ∘L A).ker := hz x hxv
      rwa [A.ker_adjoint_comp_self] at hxT
    · intro x hx
      have hxA : A x = 0 := hx
      have hvx : ∀ i, inner ℝ (v i) x = 0 := by
        intro i
        have h : s i ^ 2 * inner ℝ (v i) x = 0 := by
          rw [← real_inner_smul_left, ← he, ContinuousLinearMap.comp_apply,
            A.adjoint_inner_left, hxA, inner_zero_right]
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hne i))
      have hle : S ≤ (innerSL ℝ x).ker := by
        apply Submodule.span_le.mpr
        rintro y ⟨i, rfl⟩
        change inner ℝ x (v i) = 0
        exact (real_inner_comm x (v i)).symm.trans (hvx i)
      apply (Submodule.mem_orthogonal' S x).mpr
      intro y hy
      exact hle hy
  have hspan : S.topologicalClosure = (LinearMap.ker A.toLinearMap)ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth]
  let V := S.topologicalClosure
  let w : ι → V := fun i => ⟨v i, S.le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp hv
  have hwbot : (Submodule.span ℝ (Set.range w))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hxv : ∀ i, inner ℝ (v i) (x : H₁) = 0 := fun i =>
      (Submodule.mem_orthogonal _ _).mp hx (w i) (Submodule.subset_span ⟨i, rfl⟩)
    have hxS : (x : H₁) ∈ Sᗮ := by
      have hle : S ≤ (innerSL ℝ (x : H₁)).ker := by
        apply Submodule.span_le.mpr
        rintro y ⟨i, rfl⟩
        change inner ℝ (x : H₁) (v i) = 0
        exact (real_inner_comm (x : H₁) (v i)).symm.trans (hxv i)
      exact (Submodule.mem_orthogonal' _ _).mpr fun y hy => hle hy
    have hxV : (x : H₁) ∈ Vᗮ := by rwa [Submodule.orthogonal_closure]
    have hzero : (x : H₁) = 0 := inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp hxV x x.property)
    exact Subtype.ext hzero
  let b := HilbertBasis.mkOfOrthogonalEqBot hw hwbot
  have hsum : ∀ x : H₁, HasSum (fun i => (s i * inner ℝ x (v i)) • u i) (A x) := by
    intro x
    let P := V.starProjection x
    have hzP : A (x - P) = 0 := by
      have hm : x - P ∈ (LinearMap.ker A.toLinearMap) := by
        have hm := V.sub_starProjection_mem_orthogonal x
        rwa [Submodule.orthogonal_closure, horth] at hm
      exact hm
    have hAP : A P = A x := by
      rw [map_sub, sub_eq_zero] at hzP
      exact hzP.symm
    have hb := (b.hasSum_orthogonalProjectionOnto x).mapL (A.comp V.subtypeL)
    have hterm : ∀ i, (A.comp V.subtypeL) (inner ℝ (b i : H₁) x • b i) =
        (s i * inner ℝ x (v i)) • u i := by
      intro i
      simp only [b, HilbertBasis.coe_mkOfOrthogonalEqBot, w,
        ContinuousLinearMap.comp_apply, map_smul, Submodule.subtypeL_apply, hAv,
        smul_smul, real_inner_comm]
      congr 1
      ring
    change HasSum _ (A P) at hb
    simpa only [hterm, hAP] using hb
  have hleft : (Submodule.span ℝ (Set.range u)).topologicalClosure =
      (LinearMap.range A.toLinearMap).topologicalClosure := by
    apply le_antisymm
    · apply Submodule.topologicalClosure_mono
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      exact ⟨(s i)⁻¹ • v i, by simp [u]⟩
    · refine Submodule.topologicalClosure_minimal _ ?_
        (Submodule.isClosed_topologicalClosure _)
      rintro y ⟨x, rfl⟩
      apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hsum x)
      apply Filter.Eventually.of_forall
      intro t
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨hu, hsum, hAv, hAu, hspan, hleft⟩

/-- **Singular value expansion of a compact operator.** A compact bounded linear operator
between real Hilbert spaces has a finite or countably infinite singular system with
orthonormal right and left vectors and positive, nonincreasing singular values. In the
infinite case the singular values tend to zero. For every vector, the singular expansion
converges to its image. The singular vectors satisfy both adjoint identities, their closed
spans are the orthogonal complement of the kernel and the closure of the range, and the
right vectors are eigenvectors of `A.adjoint ∘L A` with eigenvalues `s i ^ 2`. The left
vectors are obtained as `s i` inverse times `A (v i)`.

The finite alternative uses `Fin N`, including `Fin 0` for rank zero, and states that the
range has dimension `N`. The infinite alternative uses `ℕ` and states that the range is
infinite-dimensional; this does not assert countable algebraic dimension. Index `i` here
corresponds to index `i + 1` in the source's one-based enumeration.

Sources: C. Clason, *Regularization of Inverse Problems*, arXiv:2001.00617v2,
https://arxiv.org/abs/2001.00617v2, §2.3, Theorem 2.5, and §3.2, Theorem 3.9 and its proof
(pp. 21–23); B. Jin, *Computational Inverse Problems*, autumn 2024, Lecture 2, slide 4,
https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect2.pdf. -/
public theorem exists_singular_value_expansion
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (hA : IsCompactOperator (A : H₁ → H₂)) :
    (∃ (N : ℕ) (s : Fin N → ℝ) (v : Fin N → H₁) (u : Fin N → H₂),
      FiniteDimensional ℝ (LinearMap.range A.toLinearMap) ∧
      Module.finrank ℝ (LinearMap.range A.toLinearMap) = N ∧
      Orthonormal ℝ v ∧ Orthonormal ℝ u ∧
      (∀ i, 0 < s i) ∧ Antitone s ∧
      (∀ x : H₁, HasSum (fun i => (s i * inner ℝ x (v i)) • u i) (A x)) ∧
      (∀ i, A (v i) = s i • u i) ∧
      (∀ i, A.adjoint (u i) = s i • v i) ∧
      (Submodule.span ℝ (Set.range v)).topologicalClosure =
        (LinearMap.ker A.toLinearMap)ᗮ ∧
      (Submodule.span ℝ (Set.range u)).topologicalClosure =
        (LinearMap.range A.toLinearMap).topologicalClosure ∧
      (∀ i, (A.adjoint ∘L A) (v i) = s i ^ 2 • v i) ∧
      ∀ i, u i = (s i)⁻¹ • A (v i)) ∨
    (∃ (s : ℕ → ℝ) (v : ℕ → H₁) (u : ℕ → H₂),
      ¬ FiniteDimensional ℝ (LinearMap.range A.toLinearMap) ∧
      Orthonormal ℝ v ∧ Orthonormal ℝ u ∧
      (∀ i, 0 < s i) ∧ Antitone s ∧
      Tendsto s atTop (𝓝 0) ∧
      (∀ x : H₁, HasSum (fun i => (s i * inner ℝ x (v i)) • u i) (A x)) ∧
      (∀ i, A (v i) = s i • u i) ∧
      (∀ i, A.adjoint (u i) = s i • v i) ∧
      (Submodule.span ℝ (Set.range v)).topologicalClosure =
        (LinearMap.ker A.toLinearMap)ᗮ ∧
      (Submodule.span ℝ (Set.range u)).topologicalClosure =
        (LinearMap.range A.toLinearMap).topologicalClosure ∧
      (∀ i, (A.adjoint ∘L A) (v i) = s i ^ 2 • v i) ∧
      ∀ i, u i = (s i)⁻¹ • A (v i))
    := by
  have hT := A.isPositive_adjoint_comp_self.isSelfAdjoint
  have hc := hA.clm_comp A.adjoint
  rcases CompactSelfAdjointMaximumPrinciple.exists_nonzero_eigenvalue_enumeration hT hc with
    ⟨N, r, v, hr, he, hv, ha, _, hz⟩ | ⟨r, v, hr, he, hv, ha, ht, _, hz⟩
  · have hp : ∀ i, 0 < r i := fun i => eigenvalue_pos A (hv.norm_eq_one i) (hr i) (he i)
    let s := fun i => Real.sqrt (r i)
    have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hp i)
    have he' : ∀ i, (A.adjoint ∘L A) (v i) = s i ^ 2 • v i := by
      intro i
      simpa [s, Real.sq_sqrt (le_of_lt (hp i))] using he i
    have ha' : Antitone s := by
      intro i j hij
      apply Real.sqrt_le_sqrt
      simpa only [abs_of_pos (hp i), abs_of_pos (hp j)] using ha hij
    let u := fun i => (s i)⁻¹ • A (v i)
    obtain ⟨hu, hsum, hAv, hAu, hright, hleft⟩ := system_of_eigenvectors A s v hs hv he' hz
    let U := Submodule.span ℝ (Set.range u)
    have hUfin : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
    have hUclosed : U.topologicalClosure = U :=
      U.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
    have hUrange : U ≤ LinearMap.range A.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      exact ⟨(s i)⁻¹ • v i, by simp [u]⟩
    have hrange : LinearMap.range A.toLinearMap = U := by
      apply le_antisymm _ hUrange
      have hcU : (LinearMap.range A.toLinearMap).topologicalClosure = U :=
        hleft.symm.trans hUclosed
      exact (Submodule.le_topologicalClosure _).trans hcU.le
    have hfin : FiniteDimensional ℝ (LinearMap.range A.toLinearMap) := by
      rw [hrange]
      exact hUfin
    have hdim : Module.finrank ℝ (LinearMap.range A.toLinearMap) = N := by
      rw [hrange]
      exact (finrank_span_eq_card hu.linearIndependent).trans (Fintype.card_fin N)
    exact Or.inl ⟨N, s, v, u, hfin, hdim, hv, hu, hs, ha', hsum, hAv, hAu,
      hright, hleft, he', fun _ => rfl⟩
  · have hp : ∀ i, 0 < r i := fun i => eigenvalue_pos A (hv.norm_eq_one i) (hr i) (he i)
    let s := fun i => Real.sqrt (r i)
    have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hp i)
    have he' : ∀ i, (A.adjoint ∘L A) (v i) = s i ^ 2 • v i := by
      intro i
      simpa [s, Real.sq_sqrt (le_of_lt (hp i))] using he i
    have ha' : Antitone s := by
      intro i j hij
      apply Real.sqrt_le_sqrt
      simpa only [abs_of_pos (hp i), abs_of_pos (hp j)] using ha hij
    have ht' : Tendsto s atTop (𝓝 0) := by
      have hrabs : (fun i => |r i|) = r := funext fun i => abs_of_pos (hp i)
      rw [hrabs] at ht
      simpa only [Real.sqrt_zero] using ht.sqrt
    let u := fun i => (s i)⁻¹ • A (v i)
    obtain ⟨hu, hsum, hAv, hAu, hright, hleft⟩ := system_of_eigenvectors A s v hs hv he' hz
    have huf : ∀ i, u i ∈ LinearMap.range A.toLinearMap := fun i =>
      ⟨(s i)⁻¹ • v i, by simp [u]⟩
    have hinf : ¬ FiniteDimensional ℝ (LinearMap.range A.toLinearMap) := by
      intro hfin
      let w : ℕ → LinearMap.range A.toLinearMap := fun i => ⟨u i, huf i⟩
      have hw : LinearIndependent ℝ w :=
        hu.linearIndependent.of_comp (LinearMap.range A.toLinearMap).subtype
      have hfinite : Finite ℕ := hw.finite
      exact not_finite ℕ
    exact Or.inr ⟨s, v, u, hinf, hv, hu, hs, ha', ht', hsum, hAv, hAu,
      hright, hleft, he', fun _ => rfl⟩


end MathlibExt.Analysis.InnerProductSpace.CompactOperatorSingularValueExpansion
