/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Adapted from the original `CategoryTheory/CopointedEndofunctor.lean`
formalization by toskua.
The source copyright and Apache 2.0 notice above are retained.
-/

module

public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Copointed endofunctors and their inverse towers

A copointed endofunctor is an endofunctor `D` equipped only with a natural transformation
`D ⟶ 𝟭`.  It is the part of a comonad that remains when no comultiplication has been supplied.
Such data canonically produces an inverse tower of iterates

`⋯ ⟶ D³ ⟶ D² ⟶ D ⟶ 𝟭`.

This small abstraction is useful for geometric deformation procedures that have canonical maps
back to the undeformed object but no canonical map in the opposite direction.  It deliberately
does not manufacture a co-Kleisli category on the whole ambient category: that construction
requires a genuine comonad.  If the counit is invertible, however, its inverse canonically supplies
a comultiplication.  More generally, every copointed endofunctor has a deformation-stable full
subcategory where its counit is invertible; on that locus the construction gives a comonad whose
Eilenberg--Moore and co-Kleisli categories are both equivalent to the base locus.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable (C : Type u) [Category.{v} C]

/-- An endofunctor with a chosen natural comparison to the identity. -/
structure CopointedEndofunctor where
  toFunctor : C ⥤ C
  counit : toFunctor ⟶ 𝟭 C

namespace CopointedEndofunctor

variable {C}

instance : Coe (CopointedEndofunctor C) (C ⥤ C) :=
  ⟨toFunctor⟩

/-- Every comonad has an underlying copointed endofunctor. -/
def ofComonad (G : Comonad C) : CopointedEndofunctor C where
  toFunctor := G.toFunctor
  counit := G.ε

end CopointedEndofunctor

/-- A copointed endofunctor whose comparison to the identity is invertible. -/
structure InvertiblyCopointedEndofunctor (C : Type u) [Category.{v} C] where
  toFunctor : C ⥤ C
  counitIso : toFunctor ≅ 𝟭 C

namespace InvertiblyCopointedEndofunctor

/-- Forget invertibility of the counit. -/
def toCopointed (D : InvertiblyCopointedEndofunctor C) : CopointedEndofunctor C where
  toFunctor := D.toFunctor
  counit := D.counitIso.hom

/-- The inverse counit, evaluated one deformation level higher, is the canonical
comultiplication. -/
def comultiplication (D : InvertiblyCopointedEndofunctor C) :
    D.toFunctor ⟶ D.toFunctor ⋙ D.toFunctor where
  app X := D.counitIso.inv.app (D.toFunctor.obj X)
  naturality := by
    intro X Y f
    exact D.counitIso.inv.naturality (D.toFunctor.map f)

/-- An invertibly copointed endofunctor carries the canonical comonad structure transported from
the identity comonad. -/
abbrev toComonad (D : InvertiblyCopointedEndofunctor C) : Comonad C where
  toFunctor := D.toFunctor
  ε := D.counitIso.hom
  δ := D.comultiplication
  coassoc X := by
    simpa only [comultiplication, Functor.comp_obj, Functor.id_obj,
      Functor.id_map, Category.id_comp] using
      (D.counitIso.inv.naturality
        (D.counitIso.inv.app (D.toFunctor.obj X))).symm
  left_counit X := D.counitIso.inv_hom_id_app (D.toFunctor.obj X)
  right_counit X := by
    calc
      D.comultiplication.app X ≫ D.toFunctor.map (D.counitIso.hom.app X) =
          D.counitIso.hom.app X ≫ D.counitIso.inv.app X := by
        simpa only [comultiplication, Functor.id_obj, Functor.id_map] using
          (D.counitIso.inv.naturality (D.counitIso.hom.app X)).symm
      _ = 𝟙 (D.toFunctor.obj X) := D.counitIso.hom_inv_id_app X

/-- The canonical comonad is not merely equivalent at the level of endofunctors: it is
isomorphic, as a comonad, to the identity comonad. -/
def toIdentityComonadIso (D : InvertiblyCopointedEndofunctor C) :
    D.toComonad ≅ Comonad.id C :=
  ComonadIso.mk D.counitIso
    (fun X => by simp [toComonad, Comonad.id])
    (fun X => by
      dsimp [toComonad, comultiplication, Comonad.id]
      rw [Category.comp_id]
      simpa only [Functor.id_obj] using
        (D.counitIso.inv_hom_id_app_assoc (D.toFunctor.obj X)
          (D.counitIso.hom.app X)).symm)

/-- Every object has a canonical Eilenberg--Moore coalgebra structure: its coaction is the inverse
of the counit. -/
abbrev canonicalCoalgebra (D : InvertiblyCopointedEndofunctor C) :
    C ⥤ Comonad.Coalgebra D.toComonad where
  obj X :=
    { A := X
      a := D.counitIso.inv.app X
      counit := by simp [toComonad]
      coassoc := by
        simpa [toComonad, comultiplication] using
          D.counitIso.inv.naturality (D.counitIso.inv.app X) }
  map f :=
    { f := f
      h := by simpa [toComonad] using (D.counitIso.inv.naturality f).symm }

/-- A coalgebra for the canonical comonad has no choice of coaction: the counit law forces it to
be the inverse counit. -/
theorem coalgebra_coaction_eq_inverse (D : InvertiblyCopointedEndofunctor C)
    (A : Comonad.Coalgebra D.toComonad) : A.a = D.counitIso.inv.app A.A := by
  apply ((D.counitIso.app A.A).comp_hom_eq_id).mp
  simpa [toComonad] using A.counit

/-- The Eilenberg--Moore category of an invertibly copointed endofunctor is equivalent to the base
category.  Thus invertible deformation has coalgebraic syntax but introduces no extra coalgebra
structure on objects. -/
def eilenbergMooreEquivalence (D : InvertiblyCopointedEndofunctor C) :
    Comonad.Coalgebra D.toComonad ≌ C where
  functor := Comonad.forget D.toComonad
  inverse := D.canonicalCoalgebra
  unitIso := NatIso.ofComponents (fun A =>
    Comonad.Coalgebra.isoMk (Iso.refl A.A) (by
      simpa only [Functor.id_obj, Functor.comp_obj, canonicalCoalgebra,
        Comonad.forget, toComonad, Iso.refl_hom, Functor.map_id,
        Category.comp_id, Category.id_comp] using
        coalgebra_coaction_eq_inverse C D A)) (fun f => by
        apply Comonad.Coalgebra.Hom.ext
        dsimp [canonicalCoalgebra, Comonad.forget, Comonad.Coalgebra.isoMk]
        simp only [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun f => by
    simp [canonicalCoalgebra])
  functor_unitIso_comp X := Category.id_comp _

/-- Evaluate a co-Kleisli morphism by first entering the invertible deformation through the
inverse counit. -/
abbrev cokleisliToBase (D : InvertiblyCopointedEndofunctor C) :
    Cokleisli D.toComonad ⥤ C where
  obj X := X.of
  map f := D.counitIso.inv.app _ ≫ f.of
  map_id X := by
    dsimp [Cokleisli.category, toComonad]
    exact D.counitIso.inv_hom_id_app X.of
  map_comp {X} {Y} {Z} f g := by
    rw [Cokleisli.category_comp_of]
    dsimp only [toComonad, comultiplication]
    change D.counitIso.inv.app X.of ≫
        (D.counitIso.inv.app (D.toFunctor.obj X.of) ≫ D.toFunctor.map f.of ≫ g.of) =
      (D.counitIso.inv.app X.of ≫ f.of) ≫
        D.counitIso.inv.app Y.of ≫ g.of
    simp only [Category.assoc]
    congr 1
    simpa [toComonad] using
      (D.counitIso.inv.naturality_assoc f.of g.of).symm

/-- For invertible deformation, the co-Kleisli category is equivalent to the base category.  Its
apparently modal morphisms `D X ⟶ Y` are exactly ordinary morphisms `X ⟶ Y`, transported across
the counit isomorphism. -/
def cokleisliEquivalence (D : InvertiblyCopointedEndofunctor C) :
    Cokleisli D.toComonad ≌ C where
  functor := D.cokleisliToBase
  inverse := Cokleisli.Adjunction.toCokleisli D.toComonad
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun f => by
    change f ≫ 𝟙 _ = 𝟙 _ ≫
      (Cokleisli.Adjunction.toCokleisli D.toComonad).map (D.cokleisliToBase.map f)
    rw [Category.comp_id, Category.id_comp]
    apply Cokleisli.hom_ext
    dsimp [cokleisliToBase, Cokleisli.Adjunction.toCokleisli, toComonad]
    simpa only [Functor.id_obj] using
      (D.counitIso.hom_inv_id_app_assoc _ f.of).symm)
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun f => by
    dsimp [cokleisliToBase, Cokleisli.Adjunction.toCokleisli, toComonad]
    simpa only [Functor.id_obj, Category.assoc, Category.comp_id, Category.id_comp] using
      D.counitIso.inv_hom_id_app_assoc _ f)
  functor_unitIso_comp X := by
    change D.cokleisliToBase.map (𝟙 X) ≫ 𝟙 X.of = 𝟙 X.of
    rw [D.cokleisliToBase.map_id]
    exact Category.id_comp _

end InvertiblyCopointedEndofunctor

namespace CopointedEndofunctor

variable {C}

/-- Iteration of the underlying endofunctor, oriented so that the counit induces inverse bonding
maps. -/
def iterate (D : CopointedEndofunctor C) : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | n + 1 => D.toFunctor ⋙ D.iterate n

@[simp]
theorem iterate_zero (D : CopointedEndofunctor C) : D.iterate 0 = 𝟭 C := rfl

@[simp]
theorem iterate_succ (D : CopointedEndofunctor C) (n : ℕ) :
    D.iterate (n + 1) = D.toFunctor ⋙ D.iterate n := rfl

/-- The bonding map from the `(n+1)`-st iterate to the `n`-th iterate. Its component at
`X` is `(D.iterate n).map (D.counit.app X)`. -/
def transition (D : CopointedEndofunctor C) (n : ℕ) :
    D.iterate (n + 1) ⟶ D.iterate n where
  app X := (D.iterate n).map (D.counit.app X)
  naturality := by
    intro X Y f
    change (D.iterate n).map (D.toFunctor.map f) ≫
          (D.iterate n).map (D.counit.app Y) =
      (D.iterate n).map (D.counit.app X) ≫ (D.iterate n).map f
    rw [← (D.iterate n).map_comp, ← (D.iterate n).map_comp]
    exact congrArg (fun q => (D.iterate n).map q) (D.counit.naturality f)

/-- The object property cutting out the locus where the copointed comparison is invertible. -/
def isCounitIso (D : CopointedEndofunctor C) : ObjectProperty C :=
  fun X => IsIso (D.counit.app X)

/-- The full subcategory on which a copointed deformation is invertible. -/
abbrev InvertibleLocus (D : CopointedEndofunctor C) := D.isCounitIso.FullSubcategory

/-- If the counit is invertible at `X`, it remains invertible after applying the deformation.
This closure is forced solely by naturality of the counit. -/
theorem isIso_counit_obj (D : CopointedEndofunctor C) (X : C)
    [IsIso (D.counit.app X)] : IsIso (D.counit.app (D.toFunctor.obj X)) := by
  have h : D.toFunctor.map (D.counit.app X) =
      D.counit.app (D.toFunctor.obj X) := by
    apply (cancel_mono (D.counit.app X)).1
    simpa only [Functor.id_obj, Functor.id_map] using
      D.counit.naturality (D.counit.app X)
  rw [← h]
  exact (D.toFunctor.mapIso (asIso (D.counit.app X))).isIso_hom

/-- The original endofunctor restricts to its invertible locus. -/
def invertibleLocusFunctor (D : CopointedEndofunctor C) :
    D.InvertibleLocus ⥤ D.InvertibleLocus :=
  D.isCounitIso.lift (D.isCounitIso.ι ⋙ D.toFunctor) (fun X => by
    let : IsIso (D.counit.app X.obj) := X.property
    exact D.isIso_counit_obj X.obj)

/-- On the invertible locus, the copointed comparison is a natural isomorphism. -/
noncomputable def invertibleLocusCounitIso (D : CopointedEndofunctor C) :
    D.invertibleLocusFunctor ≅ 𝟭 D.InvertibleLocus :=
  NatIso.ofComponents (fun X => by
    let hX : IsIso (D.counit.app X.obj) := by
      simpa [isCounitIso] using X.property
    exact ObjectProperty.isoMk D.isCounitIso
      (@asIso C _ _ _ (D.counit.app X.obj) hX)) (fun f => by
      apply ObjectProperty.hom_ext
      exact D.counit.naturality f.hom)

/-- Restriction to the invertible locus upgrades any copointed endofunctor to an invertibly
copointed one, hence canonically to a comonad with Eilenberg--Moore and co-Kleisli semantics. -/
noncomputable def onInvertibleLocus (D : CopointedEndofunctor C) :
    InvertiblyCopointedEndofunctor D.InvertibleLocus where
  toFunctor := D.invertibleLocusFunctor
  counitIso := D.invertibleLocusCounitIso

/-- A coalgebra for a copointed endofunctor: a section of the counit, without a coassociativity
condition because no comultiplication is part of the ambient data. -/
structure Coalgebra (D : CopointedEndofunctor C) where
  X : C
  coaction : X ⟶ D.toFunctor.obj X
  counit_coaction : coaction ≫ D.counit.app X = 𝟙 X

namespace Coalgebra

variable {D : CopointedEndofunctor C} {A B E : D.Coalgebra}

/-- A morphism commuting with copointed coactions. -/
structure Hom (A B : D.Coalgebra) where
  hom : A.X ⟶ B.X
  naturality : A.coaction ≫ D.toFunctor.map hom = hom ≫ B.coaction

namespace Hom

def id (A : D.Coalgebra) : Hom A A where
  hom := 𝟙 A.X
  naturality := by simp

def comp (f : Hom A B) (g : Hom B E) : Hom A E where
  hom := f.hom ≫ g.hom
  naturality := by
    rw [D.toFunctor.map_comp, ← Category.assoc, f.naturality,
      Category.assoc, g.naturality, ← Category.assoc]

end Hom

instance : CategoryStruct D.Coalgebra where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

@[ext]
theorem Hom.ext {A B : D.Coalgebra} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category D.Coalgebra where
  id_comp f := by
    apply Hom.ext
    exact Category.id_comp _
  comp_id f := by
    apply Hom.ext
    exact Category.comp_id _
  assoc f g h := by
    apply Hom.ext
    exact Category.assoc _ _ _

/-- Forget a copointed coalgebra to its carrier. -/
def forget (D : CopointedEndofunctor C) : D.Coalgebra ⥤ C where
  obj A := A.X
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance forget_faithful (D : CopointedEndofunctor C) : (forget D).Faithful where
  map_injective h := Hom.ext h

end Coalgebra

end CopointedEndofunctor

end CategoryTheory
