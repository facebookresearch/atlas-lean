/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModel
public import MathlibExt.AlgebraicGeometry.FlatGenericFibreDense
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Properties

/-!
# There is at most one morphism between Weierstrass models

Let `R` be a discrete valuation ring with fraction field `K` and `E` an elliptic curve over `K`.
Between two abstract integral Weierstrass models `M` and `M'` of `E` over `R` there is at most one
morphism. Two morphisms `φ ψ : M ⟶ M'` agree on the generic fibre of `M`, since both are
compatible with the identifications of the generic fibres with `E`. The generic fibre is dense in
the total space of `M`, since `M` is flat over `R`
(`AlgebraicGeometry.isSchemeTheoreticallyDominant_pullback_fst_fractionRing`); the total space of
`M` is reduced, since its local rings are domains; and the total space of `M'` is separated over
`R`, since it is proper. Hence `φ = ψ`.

## Main results

* `WeierstrassCurve.WeierstrassModel.subsingleton_hom`: any two morphisms between two Weierstrass
  models of `E` are equal. Together with `CategoryTheory.Iso.ext`, it follows that isomorphic
  Weierstrass models are uniquely isomorphic.

## References

* B. Conrad, *Minimal models for elliptic curves* (21 November 2015), Example 2.5, p. 2.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace WeierstrassCurve.WeierstrassModel

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic]

-- The total space of a Weierstrass model is reduced: its stalks are domains.
instance isReduced (M : E.WeierstrassModel R) : IsReduced M.𝒲 :=
  have : ∀ x : M.𝒲, _root_.IsReduced (M.𝒲.presheaf.stalk x) := fun x =>
    have := (M.normal x).1
    inferInstance
  isReduced_of_isReduced_stalk _

/-- **There is at most one morphism between Weierstrass models.** Let `R` be a discrete valuation
ring with fraction field `K` and `E` an elliptic curve over `K`. For abstract integral Weierstrass
models `M` and `M'` of `E` over `R`, any two morphisms `M ⟶ M'`, that is morphisms of schemes over
`R` respecting the identifications of the generic fibres with `E`, are equal. Together with
`CategoryTheory.Iso.ext`, it follows that isomorphic Weierstrass models are uniquely isomorphic.

Source: B. Conrad, *Minimal models for elliptic curves* (21 November 2015), Example 2.5, p. 2:
"Note also that R-flatness and R-separatedness ensure that there can be at most one map between
abstract Weierstrass models of E." -/
theorem subsingleton_hom (M M' : E.WeierstrassModel R) : Subsingleton (M ⟶ M') := by
  refine ⟨fun φ ψ => Hom.ext ?_⟩
  -- both morphisms induce `i'⁻¹ ∘ i` on the generic fibres
  have h : pullback.map M.f (Spec.map (CommRingCat.ofHom (algebraMap R K))) M'.f
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) (Hom.hom φ) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Hom.hom_f]) (by rw [Category.comp_id, Category.id_comp]) =
      pullback.map M.f (Spec.map (CommRingCat.ofHom (algebraMap R K))) M'.f
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) (Hom.hom ψ) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Hom.hom_f]) (by rw [Category.comp_id, Category.id_comp]) := by
    rw [← cancel_mono M'.i.hom, Hom.map_i_hom φ, Hom.map_i_hom ψ]
  -- the generic fibre is dense in the total space of `M`, as `M` is flat over `R`
  have := isSchemeTheoreticallyDominant_pullback_fst_fractionRing K M.f
  refine ext_of_isDominant_of_isSeparated M'.f (by rw [Hom.hom_f, Hom.hom_f])
    (pullback.fst M.f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ?_
  simpa using congrArg (· ≫ pullback.fst M'.f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) h

attribute [instance] subsingleton_hom

end WeierstrassCurve.WeierstrassModel
