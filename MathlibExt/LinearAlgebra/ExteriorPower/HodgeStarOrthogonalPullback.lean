/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import MathlibExt.LinearAlgebra.ExteriorPower.HodgeStarEuclidean

/-! # The determinant sign in orthogonal pullback of the Hodge star -/

@[expose] public section

open Module exteriorPower
open scoped InnerProductSpace RealInnerProductSpace ContDiff

namespace MathlibExt.LinearAlgebra.HodgeStarEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- The Gram determinant on simple wedges gives invariance of the induced inner product.
private theorem inner_map_iso (A : E ≃ₗᵢ[ℝ] E) (k : ℕ) (u v : ⋀[ℝ]^k E) :
    ⟪map k A.toLinearMap u, map k A.toLinearMap v⟫_ℝ = ⟪u, v⟫_ℝ := by
  let f := map k A.toLinearMap
  have h : (innerₗ (⋀[ℝ]^k E)).compl₁₂ f f = innerₗ (⋀[ℝ]^k E) := by
    let b := (stdOrthonormalBasis ℝ E).toBasis
    apply (b.exteriorPower k).ext fun i => (b.exteriorPower k).ext fun j => ?_
    have ha (x y : E) : ⟪A.toLinearMap x, A.toLinearMap y⟫_ℝ = ⟪x, y⟫_ℝ := A.inner_map_map x y
    simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, exteriorPower.basis_apply,
      ιMulti_family, f, map_apply_ιMulti, inner_ιMulti_ιMulti, Function.comp_apply, ha]
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

private theorem volume_map {d : ℕ} (hd : d = finrank ℝ E) (w : ⋀[ℝ]^d E →ₗ[ℝ] ℝ)
    (f : E →ₗ[ℝ] E) (u : ⋀[ℝ]^d E) : w (map d f u) = f.det * w u := by
  let b := finBasisOfFinrankEq ℝ E hd.symm
  have h : w ∘ₗ map d f = f.det • w := by
    apply exteriorPower.linearMap_ext
    ext v
    change w (map d f (ιMulti ℝ d v)) = f.det * w (ιMulti ℝ d v)
    rw [map_apply_ιMulti]
    let g := w.compAlternatingMap (ιMulti ℝ d)
    change g (f ∘ v) = f.det * g v
    rw [g.eq_smul_basis_det b]
    simp only [smul_apply, smul_eq_mul, Basis.det_comp]
    ring
  exact LinearMap.congr_fun h u

private theorem wedgePairing_map_iso {k l : ℕ} (hkl : k + l = finrank ℝ E)
    (vol : ⋀[ℝ]^(finrank ℝ E) E ≃ₗ[ℝ] ℝ) (A : E ≃ₗᵢ[ℝ] E) (u : ⋀[ℝ]^k E) (v : ⋀[ℝ]^l E) :
    wedgePairing vol hkl (map k A.toLinearMap u) (map l A.toLinearMap v) =
      A.toLinearMap.det * wedgePairing vol hkl u v := by
  let f := A.toLinearMap
  have h : wedge ℝ E k l (map k f u) (map l f v) = map (k + l) f (wedge ℝ E k l u v) := by
    apply Subtype.ext
    simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, coe_map, map_mul]
  let w : ⋀[ℝ]^(k + l) E →ₗ[ℝ] ℝ := hkl ▸ vol.toLinearMap
  change w (wedge ℝ E k l (map k f u) (map l f v)) = f.det * w (wedge ℝ E k l u v)
  rw [h, volume_map hkl]

private theorem star_map {k l : ℕ} (hkl : k + l = finrank ℝ E)
    (vol : ⋀[ℝ]^(finrank ℝ E) E ≃ₗ[ℝ] ℝ) (A : E ≃ₗᵢ[ℝ] E) (u : ⋀[ℝ]^k E) :
    let S := hodgeStar (innerₗ E) bijective_innerₗ vol hkl
    S (map k A.toLinearMap u) = A.toLinearMap.det • map l A.toLinearMap (S u) := by
  intro S
  apply ext_inner_right ℝ
  intro y
  obtain ⟨v, rfl⟩ := exteriorPower.map_surjective (n := l) (f := A.toLinearMap) A.surjective y
  rw [real_inner_smul_left, inner_map_iso]
  simp only [S, ← exteriorPower_innerₗ_apply, hodgeStar_spec, wedgePairing_map_iso]

-- Turn a metric representative into an alternating covector, evaluated on a simple wedge.
private noncomputable def forms (k : ℕ) : ⋀[ℝ]^k E ≃ₗ[ℝ] (E [⋀^Fin k]→ₗ[ℝ] ℝ) :=
  (LinearEquiv.ofBijective (innerₗ _) bijective_innerₗ).trans alternatingMapLinearEquiv.symm

private theorem forms_comp (A : E ≃ₗᵢ[ℝ] E) (k : ℕ) (u : ⋀[ℝ]^k E) :
    ((forms k) (map k A.toLinearMap u)).compLinearMap A.toLinearMap = forms k u := by
  ext v
  change ⟪map k A.toLinearMap u, ιMulti ℝ k (A.toLinearMap ∘ v)⟫_ℝ = ⟪u, ιMulti ℝ k v⟫_ℝ
  rw [← map_apply_ιMulti, inner_map_iso]

/-- **The Hodge star under orthogonal pullback.** Give $\mathbb R^n$ its standard Euclidean
metric and orientation. For an orthogonal linear map $A$, a smooth $k$-form $\alpha$, and
$0\le k\le n$, the pullback of $\star\alpha$ is $\det(A)$ times the Hodge star of the pullback
of $\alpha$. Both pullbacks evaluate the coefficient form at $Ax$ before pulling back its
covectors at $x$.

Source: posed as an exercise in R. Sjamaar, *Manifolds and Differential Forms*, revised 2017,
[Exercise 3.20, p. 47](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=53), in
unsigned form. Section 2.4 and Example 2.12 (p. 24) give the Hodge-star convention; Exercise
2.17(iii) (p. 29) poses the wedge–inner-product identity for constant forms. The
determinant-signed identity for all orthogonal maps, including reflections, is derived here. -/
theorem hodgeStar_orthogonal_pullback {n k : ℕ} (hk : k ≤ n)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (α : {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ //
      ContDiff ℝ ∞ f}) :
    let V := EuclideanSpace ℝ (Fin n)
    let J (j : ℕ) : ⋀[ℝ]^j V ≃ₗ[ℝ] (V [⋀^Fin j]→ₗ[ℝ] ℝ) :=
      (LinearEquiv.ofBijective (innerₗ _) bijective_innerₗ).trans alternatingMapLinearEquiv.symm
    let vol := volumeEquivOfBasis (EuclideanSpace.basisFun (Fin n) ℝ)
    let S := hodgeStar (innerₗ V) bijective_innerₗ vol
      (show k + (n - k) = finrank ℝ V by simp [V, Nat.add_sub_of_le hk])
    let starForm := (J k).symm.trans (S.trans (J (n - k)))
    ∀ x : V, (starForm (α.val (A x)).toAlternatingMap).compLinearMap A.toLinearMap =
      A.toLinearMap.det • starForm ((α.val (A x)).compContinuousLinearMap
        A.toContinuousLinearEquiv.toContinuousLinearMap).toAlternatingMap := by
  intro V J vol S starForm x
  let f := (α.val (A x)).toAlternatingMap
  let u := (forms k).symm (f.compLinearMap A.toLinearMap)
  have h : forms k (map k A.toLinearMap u) = f := by
    apply AlternatingMap.compLinearMap_injective A.toLinearMap A.surjective
    exact (forms_comp A k u).trans ((forms k).apply_symm_apply _)
  have h' : (forms k).symm f = map k A.toLinearMap u := (forms k).symm_apply_eq.mpr h.symm
  change (forms (n - k) (S ((forms k).symm f))).compLinearMap A.toLinearMap =
    A.toLinearMap.det • forms (n - k) (S u)
  rw [h', show S (map k A.toLinearMap u) = _ from star_map _ vol A u, map_smul]
  ext v
  exact congrArg (fun g : V [⋀^Fin (n - k)]→ₗ[ℝ] ℝ => A.toLinearMap.det * g v)
    (forms_comp A (n - k) (S u))

end MathlibExt.LinearAlgebra.HodgeStarEuclidean
