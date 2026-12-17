/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierStabilizerGroupSquareNaturality

/-!
# **Coefficient transformations commute with the actual stabilizer group square**

The upper and lower coinduction maps in a commuting subgroup square are
natural under arbitrary coefficient morphisms. Their evaluation formulas
give the same coefficient interchange, and the resulting squares persist
in every ordinary cohomological degree.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G G' : Type u} [CommRing k] [Group G] [Group G']
variable {H K : Subgroup G} {H' K' : Subgroup G'}

/-- **The upper group-square coinduction map has actual coefficient interchange.**
If \(\psi;\theta=\alpha^*(\theta');\psi'\), the two maps obtained by
changing coefficients before or after the upper group-square map agree.

Source: derived here.
-/
theorem schreierCoinducedGroupSquareUpper_coefficient (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B C : Rep.{u} k H} {B' C' : Rep.{u} k H'}
    (ψ : res α B' ⟶ B) (ψ' : res α C' ⟶ C) (θ : B ⟶ C) (θ' : B' ⟶ C')
    (hψ : ψ ≫ θ = (resFunctor α).map θ' ≫ ψ') :
    schreierCoinducedGroupSquareUpper f α β hH hK ψ ≫
        (resFunctor K.subtype).map (coindMap H.subtype θ) =
      (resFunctor β).map ((resFunctor K'.subtype).map (coindMap H'.subtype θ')) ≫
        schreierCoinducedGroupSquareUpper f α β hH hK ψ' := by
  ext F x
  change θ.hom (((schreierCoinducedGroupSquareUpper f α β hH hK ψ).hom F).1 x) =
    ((schreierCoinducedGroupSquareUpper f α β hH hK ψ').hom
      ((coindMap H'.subtype θ').hom F)).1 x
  rw [schreierCoinducedGroupSquareUpper_apply, schreierCoinducedGroupSquareUpper_apply]
  change θ.hom (ψ.hom (F.1 (f x))) = ψ'.hom (θ'.hom (F.1 (f x)))
  exact congrArg (fun m => m.hom (F.1 (f x))) hψ

/-- **The lower stabilizer-coinduction map has the same coefficient interchange.**
The original coefficient square gives
\(\mathcal S_\psi;\operatorname{Coind}(\theta)
=\operatorname{Coind}(\theta')|_K;\mathcal S_{\psi'}\).

Source: derived here.
-/
theorem schreierCoinducedGroupSquareLower_coefficient (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B C : Rep.{u} k H} {B' C' : Rep.{u} k H'}
    (ψ : res α B' ⟶ B) (ψ' : res α C' ⟶ C) (θ : B ⟶ C) (θ' : B' ⟶ C')
    (hψ : ψ ≫ θ = (resFunctor α).map θ' ≫ ψ') (t : G) :
    schreierCoinducedGroupSquareLower f α β hH hK ψ t ≫
        coindMap (Subgroup.schreierStabilizer H K t).subtype
          ((resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map θ) =
      (resFunctor β).map
        (coindMap (Subgroup.schreierStabilizer H' K' (f t)).subtype
          ((resFunctor (Subgroup.schreierStabilizerConjHom H' K' (f t))).map θ')) ≫
        schreierCoinducedGroupSquareLower f α β hH hK ψ' t := by
  ext F x
  change θ.hom (((schreierCoinducedGroupSquareLower f α β hH hK ψ t).hom F).1 x) =
    ((schreierCoinducedGroupSquareLower f α β hH hK ψ' t).hom
      ((coindMap (Subgroup.schreierStabilizer H' K' (f t)).subtype
        ((resFunctor (Subgroup.schreierStabilizerConjHom H' K' (f t))).map θ')).hom F)).1 x
  rw [schreierCoinducedGroupSquareLower_apply, schreierCoinducedGroupSquareLower_apply]
  change θ.hom (ψ.hom (F.1 (β x))) = ψ'.hom (θ'.hom (F.1 (β x)))
  exact congrArg (fun m => m.hom (F.1 (β x))) hψ

/-- **The upper coefficient interchange persists in every cohomological degree.**
For \(n\ge0\), applying the original coefficient maps of \(H^n(K,-)\)
gives the same two routes as the actual upper representation square.

Source: derived here.
-/
theorem schreierCoinducedGroupSquareUpper_cohomology_coefficient (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B C : Rep.{u} k H} {B' C' : Rep.{u} k H'}
    (ψ : res α B' ⟶ B) (ψ' : res α C' ⟶ C) (θ : B ⟶ C) (θ' : B' ⟶ C')
    (hψ : ψ ≫ θ = (resFunctor α).map θ' ≫ ψ') (n : ℕ) :
    map (MonoidHom.id K) (schreierCoinducedGroupSquareUpper f α β hH hK ψ) n ≫
        map (MonoidHom.id K) ((resFunctor K.subtype).map (coindMap H.subtype θ)) n =
      map (MonoidHom.id K)
        ((resFunctor β).map ((resFunctor K'.subtype).map (coindMap H'.subtype θ'))) n ≫
        map (MonoidHom.id K) (schreierCoinducedGroupSquareUpper f α β hH hK ψ') n := by
  rw [← map_id_comp, ← map_id_comp, schreierCoinducedGroupSquareUpper_coefficient f α β hH hK ψ ψ' θ θ' hψ]

end groupCohomology
