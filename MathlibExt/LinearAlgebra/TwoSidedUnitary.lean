/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Two-sided unitary equivalence and ordered singular values -/

open Module
open scoped InnerProductSpace

namespace LinearMap

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E]

/-- Match the output vectors by extending the isometry on the actual range, without assuming
that either map is injective. -/
private theorem exists_left_isometry_of_inner_eq (T P : End K E)
    (hi : ∀ x y, ⟪P x, P y⟫_K = ⟪T x, T y⟫_K) : ∃ U : E ≃ₗᵢ[K] E, T = U.toLinearMap ∘ₗ P := by
  have hk : ker P.rangeRestrict ≤ ker T := by
    intro x hx
    have hp : P x = 0 := congrArg Subtype.val (mem_ker.mp hx)
    exact mem_ker.mpr <| (inner_self_eq_zero (𝕜 := K)).mp (by rw [← hi, hp, inner_zero_left])
  let f := P.rangeRestrict.liftOfSurjective P.surjective_rangeRestrict ⟨T, hk⟩
  have hf (x : E) : f (P.rangeRestrict x) = T x :=
    equivOfSurjective_apply P.surjective_rangeRestrict hk
  let L : P.range →ₗᵢ[K] E := f.isometryOfInner (by
    intro u v
    obtain ⟨x, rfl⟩ := P.surjective_rangeRestrict u
    obtain ⟨y, rfl⟩ := P.surjective_rangeRestrict v
    rw [hf, hf]; exact (hi x y).symm)
  refine ⟨L.extend.toLinearIsometryEquiv rfl, ?_⟩
  ext x
  exact (hf x).symm.trans (L.extend_apply (P.rangeRestrict x)).symm

/-- **Singular values classify operators up to two-sided unitary equivalence.**
Let $T$ and $S$ be endomorphisms of a finite-dimensional real or complex inner product space.
Their singular values agree in descending order with multiplicity if and only if there exist
unitary operators $U,V$ such that $T=USV$. The two unitary factors are independent.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7E, Exercise 13, p. 279](https://linear.axler.net/LADR4e.pdf#page=293), for nonzero spaces
under the [chapter assumptions, p. 227](https://linear.axler.net/LADR4e.pdf#page=241).
The extension to the zero-dimensional space is derived here. -/
public theorem singularValues_eq_iff_exists_unitary_comp (T S : End K E) :
    T.singularValues = S.singularValues ↔ ∃ U V : E ≃ₗᵢ[K] E,
      T = U.toLinearMap ∘ₗ S ∘ₗ V.toLinearMap := by
  classical
  let n := finrank K E
  let hT := T.isSymmetric_adjoint_comp_self
  let hS := S.isSymmetric_adjoint_comp_self
  constructor
  · intro h
    let t := hT.eigenvectorBasis (n := n) rfl
    let s := hS.eigenvectorBasis (n := n) rfl
    let V := t.equiv s (Equiv.refl _)
    have hv (i : Fin n) : V (t i) = s i := t.equiv_apply_basis s (Equiv.refl _) i
    have inter : V.toLinearMap ∘ₗ (adjoint T ∘ₗ T) = (adjoint S ∘ₗ S) ∘ₗ V.toLinearMap := by
      apply t.toBasis.ext; intro i
      change V ((adjoint T ∘ₗ T) (t i)) = (adjoint S ∘ₗ S) (V (t i))
      rw [hv, hT.apply_eigenvectorBasis, hS.apply_eigenvectorBasis, map_smul,
        ← T.sq_singularValues_fin, ← S.sq_singularValues_fin, h]
      exact congrArg _ (hv i)
    obtain ⟨U, hU⟩ := exists_left_isometry_of_inner_eq T (S ∘ₗ V.toLinearMap) (by
      intro x y
      change ⟪S (V x), S (V y)⟫_K = ⟪T x, T y⟫_K
      rw [← adjoint_inner_right, ← adjoint_inner_right T]
      change ⟪V x, ((adjoint S ∘ₗ S) ∘ₗ V.toLinearMap) y⟫_K = _
      rw [← inter]; exact V.inner_map_map x _)
    exact ⟨U, V, hU⟩
  · rintro ⟨U, V, h⟩
    -- The left factor cancels in the Gram operator; the right factor acts by conjugation.
    -- The characteristic polynomial therefore preserves multiplicities, not just the spectrum.
    have hg : adjoint T ∘ₗ T = V.symm.toLinearEquiv.conj (adjoint S ∘ₗ S) := by
      ext x; apply ext_inner_left K; intro y
      change ⟪y, adjoint T (T x)⟫_K = ⟪y, V.symm (adjoint S (S (V x)))⟫_K
      rw [adjoint_inner_right, ← V.inner_map_eq_flip, adjoint_inner_right, h]
      exact U.inner_map_map _ _
    have hev := (hT.eigenvalues_eq_eigenvalues_iff (n := n) rfl hS rfl).mpr
      (congrArg LinearMap.charpoly hg |>.trans (LinearEquiv.charpoly_conj ..))
    ext i
    by_cases hi : i < n
    · rw [T.singularValues_of_lt (n := n) rfl hi, S.singularValues_of_lt (n := n) rfl hi]
      exact congrArg Real.sqrt (congrFun hev ⟨i, hi⟩)
    · rw [T.singularValues_of_finrank_le (Nat.le_of_not_gt hi),
        S.singularValues_of_finrank_le (Nat.le_of_not_gt hi)]

end LinearMap
