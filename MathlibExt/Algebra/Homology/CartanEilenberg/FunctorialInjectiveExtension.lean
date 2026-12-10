/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialInjectiveNaturality

/-!
# The actual injective CE bicomplex and native extension

The native extension/opposite isomorphism identifies each actual CE column
with the original injective-resolution complex extended from the naturals
to the integers. Its naturality supplies the whole bicomplex isomorphism.
The original positive-degree charts and original augmentation are retained.
This comparison is structural and requires no chosen total or infinity-page data.
-/

@[expose] public noncomputable section

universe u v w w'

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- The native extension/opposite comparison is natural in the original complex map. -/
@[reassoc]
theorem extendOpIso_hom_naturality {K L : HomologicalComplex C c}
    (φ : K ⟶ L) (e : c.Embedding c') :
    extendMap ((opFunctor C c).map φ.op) e.op ≫ (K.extendOpIso e).hom =
      (L.extendOpIso e).hom ≫ (opFunctor C c').map (extendMap φ e).op := by
  ext i'
  cases hr : e.r i' with
  | none =>
    apply ((L.op).isZero_extend_X' e.op i' hr).eq_of_src
  | some i =>
    change extend.mapX ((opFunctor C c).map φ.op) (e.r i') ≫
        (extend.XOpIso K (e.r i')).hom =
      (extend.XOpIso L (e.r i')).hom ≫ (extend.mapX φ (e.r i')).op
    rw [hr]
    simpa only [extend.mapX, extend.XOpIso, Iso.refl_hom,
      Category.comp_id, Category.id_comp]

private theorem XIso_op_XOpIso_inv (K : HomologicalComplex C c)
    (o : Option ι) (i : ι) (h : o = some i) :
    ((extend.XIso K h).hom).op ≫ (extend.XOpIso K o).inv = (extend.XIso K.op h).inv := by
  subst o
  simp [extend.XIso, extend.XOpIso]

/-- The native extension/opposite isomorphism retains the original supported-degree chart. -/
@[reassoc]
theorem extendOpIso_inv_f_chart (K : HomologicalComplex C c) (e : c.Embedding c')
    {i : ι} {i' : ι'} (hi : e.f i = i') :
    ((K.extendXIso e hi).hom).op ≫ (K.extendOpIso e).inv.f i' =
      (K.op.extendXIso e.op hi).inv := by
  change ((extend.XIso K (e.r_eq_some hi)).hom).op ≫
    (extend.XOpIso K (e.r i')).inv = (extend.XIso K.op (e.op.r_eq_some hi)).inv
  exact XIso_op_XOpIso_inv K (e.r i') i (e.r_eq_some hi)

end HomologicalComplex

namespace CategoryTheory.ExactInjectiveResolutionFunctor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : ExactInjectiveResolutionFunctor C)

/-- The actual opposite-derived column before it is assembled in the original degree. -/
abbrev oppositeExtendedColumn (X : C) : CochainComplex C ℤ :=
  ((D.J.obj X).op.extend ComplexShape.embeddingDownNatToInt).unop

/-- The actual column map, obtained from the original functor map by native duality. -/
def oppositeExtendedColumnMap {X Y : C} (f : X ⟶ Y) :
    D.oppositeExtendedColumn X ⟶ D.oppositeExtendedColumn Y :=
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map
    (extendMap ((HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map (D.J.map f).op)
      ComplexShape.embeddingDownNatToInt).op

/-- The actual CE column is the original injective resolution extended by
zero along the native opposite shape embedding. -/
def nativeColumnIso (X : C) : D.oppositeExtendedColumn X ≅
    (D.J.obj X).extend ComplexShape.embeddingDownNatToInt.op :=
  ((HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).mapIso
    ((D.J.obj X).extendOpIso ComplexShape.embeddingDownNatToInt.op).op).symm

/-- The actual column comparison is natural for every original morphism. -/
@[reassoc]
theorem nativeColumnIso_naturality {X Y : C} (f : X ⟶ Y) :
    D.oppositeExtendedColumnMap f ≫ (D.nativeColumnIso Y).hom =
      (D.nativeColumnIso X).hom ≫ extendMap (D.J.map f) ComplexShape.embeddingDownNatToInt.op := by
  have h := HomologicalComplex.extendOpIso_hom_naturality
    (D.J.map f) ComplexShape.embeddingDownNatToInt.op
  have hu := congrArg (fun g :
      (D.J.obj Y).op.extend ComplexShape.embeddingDownNatToInt ⟶
        ((D.J.obj X).extend ComplexShape.embeddingDownNatToInt.op).op =>
      (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map g.op) h
  simp only [op_comp, Functor.map_comp] at hu
  change (D.nativeColumnIso X).inv ≫ D.oppositeExtendedColumnMap f =
    extendMap (D.J.map f) ComplexShape.embeddingDownNatToInt.op ≫ (D.nativeColumnIso Y).inv at hu
  apply (cancel_epi (D.nativeColumnIso X).inv).1
  rw [← Category.assoc, hu, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The native comparison retains each original nonnegative resolution chart. -/
@[reassoc]
theorem nativeColumnIso_hom_extendXIso (X : C) (q : ℕ) :
    (D.nativeColumnIso X).hom.f (q : ℤ) ≫
        ((D.J.obj X).extendXIso ComplexShape.embeddingDownNatToInt.op rfl).hom =
      ((D.J.obj X).op.extendXIso ComplexShape.embeddingDownNatToInt rfl).inv.unop := by
  have h := HomologicalComplex.extendOpIso_inv_f_chart
    (D.J.obj X) ComplexShape.embeddingDownNatToInt.op (i := q) (i' := (q : ℤ)) rfl
  have hu := congrArg (fun g : Opposite.op ((D.J.obj X).X q) ⟶
      ((D.J.obj X).op.extend ComplexShape.embeddingDownNatToInt).X (q : ℤ) => g.unop) h
  simpa only [unop_comp] using hu

/-- The original exact resolution functor extended in the inner coordinate
of the original integer cochain complex. -/
def nativeExtendedBicomplexFunctor : CochainComplex C ℤ ⥤
    HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (D.J ⋙ ComplexShape.embeddingDownNatToInt.op.extendFunctor C).mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- The actual CE cochain bicomplex is the native extension of the original
resolution functor in the resolution coordinate. -/
def cochainBicomplexIso (A : CochainComplex C ℤ) :
    (D.cartanEilenberg A).cochainBicomplex ≅ D.nativeExtendedBicomplexFunctor.obj A :=
  HomologicalComplex.Hom.isoOfComponents (fun p => D.nativeColumnIso (A.X p))
    (fun p p' _ => (D.nativeColumnIso_naturality (A.d p p')).symm)

/-- The actual whole-bicomplex chart is the original injective CE term chart. -/
@[reassoc]
theorem cochainBicomplexIso_hom_extendXIso (A : CochainComplex C ℤ) (p : ℤ) (q : ℕ) :
    ((D.cochainBicomplexIso A).hom.f p).f (q : ℤ) ≫
        ((D.J.obj (A.X p)).extendXIso ComplexShape.embeddingDownNatToInt.op rfl).hom =
      (D.cochainTermIso A p q).hom := by
  exact D.nativeColumnIso_hom_extendXIso (A.X p) q

/-- The actual cochain-bicomplex map retains the original native opposite map. -/
def cochainBicomplexMap {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    (D.cartanEilenberg A).cochainBicomplex ⟶ (D.cartanEilenberg B).cochainBicomplex :=
  ((HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map
      ((HomologicalComplex.opFunctor (ChainComplex Cᵒᵖ ℤ) (ComplexShape.down ℤ)).map
        (D.cartanEilenbergMap f).op)

/-- The whole structural comparison is natural for every original cochain map. -/
@[reassoc]
theorem cochainBicomplexIso_naturality {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    D.cochainBicomplexMap f ≫ (D.cochainBicomplexIso B).hom =
      (D.cochainBicomplexIso A).hom ≫ D.nativeExtendedBicomplexFunctor.map f := by
  ext p q
  exact HomologicalComplex.congr_hom (D.nativeColumnIso_naturality (f.f p)) q

/-- The whole structural comparison keeps the original actual augmentation
through the original degree-zero injective-resolution chart. -/
@[reassoc]
theorem augmentation_comp_cochainBicomplexIso_zero (A : CochainComplex C ℤ) (p : ℤ) :
    ((D.cartanEilenberg A).aug.f p).unop ≫
        ((D.cochainBicomplexIso A).hom.f p).f 0 ≫
          ((D.J.obj (A.X p)).extendXIso ComplexShape.embeddingDownNatToInt.op rfl).hom =
      (D.unit.app (A.X p)).f 0 := by
  rw [D.cochainBicomplexIso_hom_extendXIso]
  exact D.augmentation_comp_cochainTermIso_zero A p

/-- The actual CE bicomplex compared with native extension in the inner
coordinate of the actual original resolution functor. -/
def cochainBicomplexExtensionIso (A : CochainComplex C ℤ) :
    (D.cartanEilenberg A).cochainBicomplex ≅
      ((ComplexShape.embeddingDownNatToInt.op.extendFunctor C).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((D.J.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) :=
  D.cochainBicomplexIso A ≪≫
    (Functor.mapHomologicalComplexCompIso (F := D.J)
      (G := ComplexShape.embeddingDownNatToInt.op.extendFunctor C)
      (H := D.J ⋙ ComplexShape.embeddingDownNatToInt.op.extendFunctor C)
      (Iso.refl _) (ComplexShape.up ℤ)).symm.app A

/-- The exact native inner-extension comparison is natural for every
original cochain map, with all original maps retained. -/
@[reassoc]
theorem cochainBicomplexExtensionIso_naturality {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    D.cochainBicomplexMap f ≫ (D.cochainBicomplexExtensionIso B).hom =
      (D.cochainBicomplexExtensionIso A).hom ≫
        ((ComplexShape.embeddingDownNatToInt.op.extendFunctor C).mapHomologicalComplex
          (ComplexShape.up ℤ)).map ((D.J.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  let e := Functor.mapHomologicalComplexCompIso (F := D.J)
    (G := ComplexShape.embeddingDownNatToInt.op.extendFunctor C)
    (H := D.J ⋙ ComplexShape.embeddingDownNatToInt.op.extendFunctor C)
    (Iso.refl _) (ComplexShape.up ℤ)
  change D.cochainBicomplexMap f ≫ ((D.cochainBicomplexIso B).hom ≫ e.inv.app B) =
    ((D.cochainBicomplexIso A).hom ≫ e.inv.app A) ≫ _
  rw [← Category.assoc, D.cochainBicomplexIso_naturality, Category.assoc, e.inv.naturality]
  simp only [Category.assoc]

end CategoryTheory.ExactInjectiveResolutionFunctor
