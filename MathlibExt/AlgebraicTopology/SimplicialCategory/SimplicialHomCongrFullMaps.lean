/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.SimplicialUnitScalarFunctor
import Mathlib.CategoryTheory.Enriched.HomCongr

/-!
# Hom isomorphisms and degreewise conjugation

For a simplicially enriched category `C`, isomorphisms in its underlying ordinary category induce
isomorphisms of enriched Hom objects. In each degree, the induced map is conjugation by the
evaluated source and target isomorphisms. These maps preserve enriched identities and composition
and commute with simplex operators.
-/

noncomputable section
universe u v
open CategoryTheory MonoidalCategory

namespace SSet
variable (C : Type v) [EnrichedCategory SSet.{u} C]

/-- For a simplicially enriched category `C`, simplex operator `θ : q ⟶ r` and morphism `f` of its
underlying category, applying `θ` to the degree-`q` evaluation of `f` equals its degree-`r`
evaluation. -/
theorem unitScalarFunctor_operator {q r : SimplexCategoryᵒᵖ} (θ : q ⟶ r)
    {x y : ForgetEnrichment SSet.{u} C} (f : x ⟶ y) :
    (scalarOperator θ).map ((unitScalarFunctor C q).map f) = (unitScalarFunctor C r).map f :=
  (NatTrans.naturality_apply (ForgetEnrichment.homTo SSet.{u} f) θ PUnit.unit).symm

/-- For a simplicially enriched category `C`, underlying isomorphisms `α : x ≅ x′`, `β : y ≅ y′`,
degree `q` and Hom simplex `h` from `x` to `y`, the induced Hom isomorphism sends `h` to the
evaluated inverse of `α`, followed by `h`, followed by the evaluated forward map of `β`. -/
theorem homCongr_scalar (q : SimplexCategoryᵒᵖ)
    {x y x' y' : ForgetEnrichment SSet.{u} C} (α : x ≅ x') (β : y ≅ y')
    (h : (x ⟶[SSet.{u}] y).obj q) :
    (Iso.eHomCongr SSet.{u} α β).hom.app q h =
      (unitScalarFunctor C q).map α.inv ≫ h ≫ (unitScalarFunctor C q).map β.hom := by
  let Fq := unitScalarFunctor C q
  let f : Fq.obj x ⟶ Fq.obj y := h
  let a := Fq.mapIso α
  let b := Fq.mapIso β
  change (a.inv ≫ f) ≫ b.hom = a.inv ≫ f ≫ b.hom
  exact Category.assoc _ _ _

/-- For an underlying-category isomorphism `α : x ≅ x′` in a simplicially enriched category,
applying the same induced Hom isomorphism at both endpoints carries the enriched identity at
`x` to that at `x′`. -/
theorem homCongr_identity {x x' : ForgetEnrichment SSet.{u} C} (α : x ≅ x') :
    eId SSet.{u} x ≫ (Iso.eHomCongr SSet.{u} α α).hom = eId SSet.{u} x' := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  cases p
  change (Iso.eHomCongr SSet.{u} α α).hom.app q ((eId SSet.{u} x).app q PUnit.unit) =
    (eId SSet.{u} x').app q PUnit.unit
  rw [homCongr_scalar C]
  let a := (unitScalarFunctor C q).mapIso α
  change a.inv ≫ 𝟙 ((unitScalarFunctor C q).obj x) ≫ a.hom = 𝟙 ((unitScalarFunctor C q).obj x')
  exact (congrArg (fun h => a.inv ≫ h) (Category.id_comp a.hom)).trans a.inv_hom_id

/-- For underlying-category isomorphisms `α : x ≅ x′`, `β : y ≅ y′`, `γ : z ≅ z′`, composition
followed by Hom transport along `α,γ` equals transport of the two factors along `α,β` and
`β,γ`, followed by composition at `x′,y′,z′`. -/
theorem homCongr_composition {x y z x' y' z' : ForgetEnrichment SSet.{u} C}
    (α : x ≅ x') (β : y ≅ y') (γ : z ≅ z') :
    eComp SSet.{u} x y z ≫ (Iso.eHomCongr SSet.{u} α γ).hom =
      ((Iso.eHomCongr SSet.{u} α β).hom ⊗ₘ (Iso.eHomCongr SSet.{u} β γ).hom) ≫
        eComp SSet.{u} x' y' z' := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  change (Iso.eHomCongr SSet.{u} α γ).hom.app q ((eComp SSet.{u} x y z).app q p) =
    (eComp SSet.{u} x' y' z').app q
      ((Iso.eHomCongr SSet.{u} α β).hom.app q p.1, (Iso.eHomCongr SSet.{u} β γ).hom.app q p.2)
  rw [homCongr_scalar, homCongr_scalar, homCongr_scalar]
  let Fq := unitScalarFunctor C q
  let f : Fq.obj x ⟶ Fq.obj y := p.1
  let g : Fq.obj y ⟶ Fq.obj z := p.2
  let a := Fq.mapIso α
  let b := Fq.mapIso β
  let c := Fq.mapIso γ
  change a.inv ≫ (f ≫ g) ≫ c.hom = (a.inv ≫ f ≫ b.hom) ≫ (b.inv ≫ g ≫ c.hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end SSet
