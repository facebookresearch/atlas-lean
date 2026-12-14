/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.IntegerVerticalSignTwist
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exact target transport preserves the original integer sign phase

Let `K` be an arbitrary integer cochain row and `H` an additive functor.
Applying `H` to the differential `(-1)ᑫ d` gives the same signed differential
on `H(K)`. The identity-component comparison preserves the actual phase
`(-1)ᵖᑫ` of the original untwisting isomorphism.

If `H` preserves kernels and cokernels, the native preserved-homology
comparison gives the same square on cohomology in every integer degree.
This is the sign-untwisting square needed after translated-row restriction
and unop transport in the physical CE second-page computation. No product,
boundedness, page-comparison or convergence premise is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uD vD uE vE

namespace CochainComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : CochainComplex D ℤ) (H : D ⥤ E) [H.Additive]

local notation "HC" => H.mapHomologicalComplex (.up ℤ)

private theorem map_units_smul {X Y : D} (a : ℤˣ) (f : X ⟶ Y) :
    H.map (a • f) = a • H.map f := by
  change H.map (a.val • f) = a.val • H.map f
  simp only [Functor.map_zsmul]

/-- Target transport of the original signed row is the signed transported
row, with identity maps on every actual row object. -/
def mapVerticalIntegerSignTwistIso (q : ℤ) :
    HC.obj (K.verticalIntegerSignTwist q) ≅ (HC.obj K).verticalIntegerSignTwist q := by
  exact HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    (fun i j _ => by
      change (𝟙 _) ≫ (q.negOnePow • H.map (K.d i j)) =
        H.map (q.negOnePow • K.d i j) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, map_units_smul H])

/-- The signed-row comparison retains each original row object literally. -/
@[simp]
theorem mapVerticalIntegerSignTwistIso_hom_f (q p : ℤ) :
    (mapVerticalIntegerSignTwistIso K H q).hom.f p = 𝟙 (H.obj (K.X p)) := rfl

/-- Applying the target functor to the canonical original phase equals
the signed-row comparison followed by the same phase on the transported row. -/
@[reassoc]
theorem mapVerticalIntegerSignTwistIso_untwist (q : ℤ) :
    HC.map (K.verticalIntegerSignTwistIso q).hom =
      (mapVerticalIntegerSignTwistIso K H q).hom ≫
        ((HC.obj K).verticalIntegerSignTwistIso q).hom := by
  apply HomologicalComplex.hom_ext
  intro p
  change H.map ((p * q).negOnePow • 𝟙 (K.X p)) =
    (𝟙 _) ≫ ((p * q).negOnePow • 𝟙 _)
  rw [Category.id_comp, map_units_smul H, Functor.map_id]

/-- The same cochain phase equation preserves both maps of the actual isomorphism. -/
theorem mapVerticalIntegerSignTwistIso_untwistIso (q : ℤ) :
    HC.mapIso (K.verticalIntegerSignTwistIso q) =
      mapVerticalIntegerSignTwistIso K H q ≪≫ (HC.obj K).verticalIntegerSignTwistIso q := by
  apply Iso.ext
  simpa only [Functor.mapIso_hom, Iso.trans_hom] using
    mapVerticalIntegerSignTwistIso_untwist K H q

variable [H.PreservesHomology]

/-- Native kernel/cokernel preservation compares cohomology of the
same signed row before and after target transport. -/
def mapVerticalIntegerSignTwistHomologyIso (q p : ℤ) :
    H.obj ((K.verticalIntegerSignTwist q).homology p) ≅
      ((HC.obj K).verticalIntegerSignTwist q).homology p :=
  (((K.verticalIntegerSignTwist q).sc p).mapHomologyIso H).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℤ) p).mapIso
      (mapVerticalIntegerSignTwistIso K H q)

/-- The canonical untwisting cohomology map commutes with exact target
transport at every original integer row and cohomology degree. -/
@[reassoc]
theorem mapVerticalIntegerSignTwistHomologyIso_untwist (q p : ℤ) :
    (mapVerticalIntegerSignTwistHomologyIso K H q p).hom ≫
        ((HC.obj K).verticalIntegerSignTwistHomologyIso q p).hom =
      H.map (K.verticalIntegerSignTwistHomologyIso q p).hom ≫
        ((K.sc p).mapHomologyIso H).inv := by
  have hnat : H.map (homologyMap (K.verticalIntegerSignTwistIso q).hom p) ≫
      ((K.sc p).mapHomologyIso H).inv =
    (((K.verticalIntegerSignTwist q).sc p).mapHomologyIso H).inv ≫
      homologyMap (HC.map (K.verticalIntegerSignTwistIso q).hom) p := by
    simpa only [HomologicalComplex.homologyMap] using
      CategoryTheory.ShortComplex.mapHomologyIso_inv_naturality
        ((HomologicalComplex.shortComplexFunctor D (.up ℤ) p).map
          (K.verticalIntegerSignTwistIso q).hom) H
  simp only [mapVerticalIntegerSignTwistHomologyIso, verticalIntegerSignTwistHomologyIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← homologyMap_comp, ← mapVerticalIntegerSignTwistIso_untwist K H q]
  exact hnat.symm

/-- The preserved phase square is an equality of the actual cohomology
isomorphisms, so its inverse equation is retained as well. -/
theorem mapVerticalIntegerSignTwistHomologyIso_untwistIso (q p : ℤ) :
    mapVerticalIntegerSignTwistHomologyIso K H q p ≪≫
        (HC.obj K).verticalIntegerSignTwistHomologyIso q p =
      H.mapIso (K.verticalIntegerSignTwistHomologyIso q p) ≪≫
        ((K.sc p).mapHomologyIso H).symm := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom] using
    mapVerticalIntegerSignTwistHomologyIso_untwist K H q p

end CochainComplex
