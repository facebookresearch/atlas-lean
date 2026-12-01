/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModel
public import MathlibExt.AlgebraicGeometry.FlatGenericFibreDense

/-!
# Morphisms between Weierstrass models are proper and surjective

Let `R` be a discrete valuation ring with fraction field `K` and `E` an elliptic curve over `K`.
A morphism `φ : M' ⟶ M` of abstract integral Weierstrass models of `E` over `R` has a proper and
surjective underlying morphism of schemes `𝒲' ⟶ 𝒲`. It is proper because `𝒲'` is proper and `𝒲`
is separated over `R`. Its image is closed by properness and contains the generic fibre of `𝒲`,
since `φ` is an isomorphism on generic fibres; the generic fibre is dense in `𝒲` because `𝒲` is
flat over `R` (`AlgebraicGeometry.dense_preimage_genericPoint_of_flat`), so the image is all of
`𝒲`.

## Main results

* `WeierstrassCurve.WeierstrassModel.isProper_hom`: the underlying morphism of a morphism of
  Weierstrass models is proper.
* `WeierstrassCurve.WeierstrassModel.surjective_hom`: the underlying morphism of a morphism of
  Weierstrass models is surjective.

## References

* B. Conrad, *Minimal models for elliptic curves* (21 November 2015), Example 2.5, p. 2.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace WeierstrassCurve.WeierstrassModel

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic]

/-- **A morphism of Weierstrass models is proper.** Let `R` be a discrete valuation ring with
fraction field `K` and `E` an elliptic curve over `K`. For a morphism `φ : M' ⟶ M` of abstract
integral Weierstrass models of `E` over `R`, the underlying morphism `𝒲' ⟶ 𝒲` is proper, since
`𝒲'` is proper and `𝒲` is separated over `R`.

Source: B. Conrad, *Minimal models for elliptic curves* (21 November 2015), Example 2.5, p. 2:
"the image of f is closed (by properness)". -/
theorem isProper_hom {M' M : E.WeierstrassModel R} (φ : M' ⟶ M) : IsProper (Hom.hom φ) := by
  have : IsProper (Hom.hom φ ≫ M.f) := by
    rw [Hom.hom_f]
    infer_instance
  exact IsProper.of_comp (Hom.hom φ) M.f

/-- **A morphism of Weierstrass models is surjective.** Let `R` be a discrete valuation ring
with fraction field `K` and `E` an elliptic curve over `K`. For a morphism `φ : M' ⟶ M` of
abstract integral Weierstrass models of `E` over `R`, the underlying morphism `𝒲' ⟶ 𝒲` is
surjective: its image is closed, by properness, and contains the generic fibre of `𝒲`, on which
`φ` is an isomorphism; the generic fibre is dense, by flatness.

Source: B. Conrad, *Minimal models for elliptic curves* (21 November 2015), Example 2.5, p. 2:
"the image of f is closed (by properness) and contains the generic fiber (since f_K is an
isomorphism), so f is surjective since R-flatness forces the K-fibers to be dense." -/
theorem surjective_hom {M' M : E.WeierstrassModel R} (φ : M' ⟶ M) : Surjective (Hom.hom φ) := by
  -- the image contains the generic fibre of `𝒲`
  have hsub : M.f ⁻¹' {genericPoint (Spec (CommRingCat.of R))} ⊆ Set.range (Hom.hom φ) := by
    intro y hy
    have hy' :
        y ∈ Set.range (pullback.fst M.f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) := by
      rw [Scheme.Pullback.range_fst, range_specMap_algebraMap_fractionRing K]
      exact hy
    obtain ⟨z, rfl⟩ := hy'
    have hmap : pullback.map M'.f (Spec.map (CommRingCat.ofHom (algebraMap R K))) M.f
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) (Hom.hom φ) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, Hom.hom_f]) (by rw [Category.comp_id, Category.id_comp]) =
        M'.i.hom ≫ M.i.inv := by
      rw [← cancel_mono M.i.hom, Category.assoc, Iso.inv_hom_id]
      exact (Hom.map_i_hom φ).trans (Category.comp_id _).symm
    have hfst : pullback.fst M'.f (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ Hom.hom φ =
        (M'.i.hom ≫ M.i.inv) ≫
          pullback.fst M.f (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
      rw [← hmap, pullback.lift_fst]
    refine ⟨pullback.fst M'.f (Spec.map (CommRingCat.ofHom (algebraMap R K)))
      ((M.i.hom ≫ M'.i.inv) z), ?_⟩
    rw [← Scheme.Hom.comp_apply, hfst, ← Scheme.Hom.comp_apply]
    simp
  -- the image is closed and contains a dense set
  have := isProper_hom φ
  refine ⟨Set.range_eq_univ.mp ?_⟩
  have hd := dense_preimage_genericPoint_of_flat M.f
  exact Set.eq_univ_of_univ_subset
    (hd.closure_eq ▸ closure_minimal hsub (Hom.hom φ).isClosedMap.isClosed_range)

attribute [instance] isProper_hom surjective_hom

end WeierstrassCurve.WeierstrassModel
