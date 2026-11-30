/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!+# Homology and degree objects of zero-differential complexes

For an arbitrary complex shape, complexes whose differentials are all zero form a
full subcategory equivalent to graded objects. In a category with chosen homology,
the canonical cycle inclusion and cycle-to-homology projection are isomorphisms on
these complexes. Their composite compares homology with the actual degree object
and is natural in chain maps. No flatness, projectivity or tensor comparison is used.

The grading type, category object and morphism universes are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

variable {I : Type w} {V : Type u} [Category.{v} V] [HasZeroMorphisms V]
  {c : ComplexShape I}

/-- Every differential of the complex is the zero morphism, including the
components outside the relation of its shape. -/
def ZeroDifferential (K : HomologicalComplex V c) : Prop :=
  ∀ i j : I, K.d i j = 0

namespace ZeroDifferential

/-- The object property selecting complexes with all differential components zero. -/
def objects (V : Type u) [Category.{v} V] [HasZeroMorphisms V] (c : ComplexShape I) :
    ObjectProperty (HomologicalComplex V c) := ZeroDifferential

/-- The full category of complexes with zero differentials in the specified shape. -/
abbrev Complexes (V : Type u) [Category.{v} V] [HasZeroMorphisms V] (c : ComplexShape I) :=
  (objects V c).FullSubcategory

/-- Place a graded object in the selected complex shape, with every differential zero. -/
def ofGraded (X : GradedObject I V) : HomologicalComplex V c where
  X := X
  d _ _ := 0

/-- The complex constructed from a graded object has zero differentials. -/
theorem ofGraded_zero (X : GradedObject I V) : ZeroDifferential (ofGraded (c := c) X) :=
  fun _ _ => rfl

/-- Graded morphisms define chain maps between the corresponding zero-differential
complexes, since both sides of every chain-map equation vanish. -/
def ofGradedFunctor (V : Type u) [Category.{v} V] [HasZeroMorphisms V]
    (c : ComplexShape I) : GradedObject I V ⥤ HomologicalComplex V c where
  obj := ofGraded
  map f :=
    { f := f
      comm' := fun i j _ => by
        change f i ≫ (0 : _ ⟶ _) = (0 : _ ⟶ _) ≫ f j
        rw [CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp] }

/-- The graded-object construction lands in the full zero-differential subcategory. -/
def fromGraded (V : Type u) [Category.{v} V] [HasZeroMorphisms V]
    (c : ComplexShape I) : GradedObject I V ⥤ Complexes V c :=
  (objects V c).lift (ofGradedFunctor V c) (fun X => ofGraded_zero (c := c) X)

/-- Forget only the zero-differential condition and the differentials, retaining
the original degree objects and degreewise morphisms. -/
def degrees (V : Type u) [Category.{v} V] [HasZeroMorphisms V]
    (c : ComplexShape I) : Complexes V c ⥤ GradedObject I V :=
  (objects V c).ι ⋙ HomologicalComplex.forget V c

/-- Rebuilding a zero-differential complex from its degree objects gives its
identity-component chain isomorphism. -/
def rebuildIso (K : Complexes V c) : (fromGraded V c).obj ((degrees V c).obj K) ≅ K :=
  (objects V c).isoMk (HomologicalComplex.Hom.isoOfComponents
    (C₁ := ((fromGraded V c).obj ((degrees V c).obj K)).obj) (C₂ := K.obj)
    (fun i => Iso.refl (K.obj.X i)) (by
      intro i j hij
      change 𝟙 (K.obj.X i) ≫ K.obj.d i j = (0 : K.obj.X i ⟶ K.obj.X j) ≫ 𝟙 _
      rw [Category.id_comp, CategoryTheory.Limits.zero_comp]
      exact K.property i j))

/-- Zero-differential complexes in any shape are equivalent to graded objects,
with the identity maps on their degree objects as unit and counit. -/
def gradedEquivalence (V : Type u) [Category.{v} V] [HasZeroMorphisms V]
    (c : ComplexShape I) : GradedObject I V ≌ Complexes V c where
  functor := fromGraded V c
  inverse := degrees V c
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    funext i
    change f i ≫ 𝟙 (Y i) = 𝟙 (X i) ≫ f i
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents rebuildIso (by
    intro K L f
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro i
    change f.hom.f i ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.f i
    rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp := by
    intro X
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro i
    change 𝟙 (X i) ≫ 𝟙 (X i) = 𝟙 (X i)
    exact Category.id_comp _

variable {K L : HomologicalComplex V c} (hK : ZeroDifferential K)

include hK in
/-- A zero outgoing differential makes the canonical cycle inclusion an isomorphism. -/
theorem isIso_cycles (i : I) [K.HasHomology i] : IsIso (K.iCycles i) :=
  K.isIso_iCycles i (c.next i) rfl (hK i (c.next i))

include hK in
/-- A zero incoming differential makes the canonical homology projection an isomorphism. -/
theorem isIso_projection (i : I) [K.HasHomology i] : IsIso (K.homologyπ i) :=
  K.isIso_homologyπ (c.prev i) i rfl (hK (c.prev i) i)

/-- Compare the chosen homology object with the original degree object by first
inverting the native homology projection, then taking the native cycle inclusion. -/
def homologyIso (i : I) [K.HasHomology i] : K.homology i ≅ K.X i :=
  (K.isoHomologyπ (c.prev i) i rfl (hK (c.prev i) i)).symm ≪≫
    K.iCyclesIso i (c.next i) rfl (hK i (c.next i))

/-- The homology comparison is characterized on the native cycle projection by
the original cycle inclusion. -/
@[reassoc (attr := simp)]
theorem projection_homologyIso (i : I) [K.HasHomology i] :
    K.homologyπ i ≫ (homologyIso hK i).hom = K.iCycles i := by
  change K.homologyπ i ≫
    ((K.isoHomologyπ (c.prev i) i rfl (hK (c.prev i) i)).inv ≫
      (K.iCyclesIso i (c.next i) rfl (hK i (c.next i))).hom) = _
  have h := (K.isoHomologyπ (c.prev i) i rfl (hK (c.prev i) i)).hom_inv_id
  change K.homologyπ i ≫
    (K.isoHomologyπ (c.prev i) i rfl (hK (c.prev i) i)).inv = 𝟙 _ at h
  rw [← Category.assoc, h, Category.id_comp]
  rfl

/-- The inverse comparison is the actual degree-to-cycles map followed by the
homology projection; its representatives are selected from the zero differential. -/
theorem homologyIso_inv (i : I) [K.HasHomology i] :
    (homologyIso hK i).inv =
      (K.iCyclesIso i (c.next i) rfl (hK i (c.next i))).inv ≫ K.homologyπ i := rfl

/-- Chain maps between zero-differential complexes commute with the canonical
homology-to-degree comparisons in every selected degree. -/
@[reassoc]
theorem homologyIso_naturality (hL : ZeroDifferential L) (f : K ⟶ L) (i : I)
    [K.HasHomology i] [L.HasHomology i] :
    K.homologyMap f i ≫ (homologyIso hL i).hom =
      (homologyIso hK i).hom ≫ f.f i := by
  apply (cancel_epi (K.homologyπ i)).mp
  rw [← Category.assoc, K.homologyπ_naturality, Category.assoc,
    projection_homologyIso, ← Category.assoc, projection_homologyIso, K.cyclesMap_i]

variable [CategoryWithHomology V]

/-- The graded homology functor restricted to zero-differential complexes. -/
def homologyFunctor (V : Type u) [Category.{v} V] [HasZeroMorphisms V]
    [CategoryWithHomology V] (c : ComplexShape I) : Complexes V c ⥤ GradedObject I V :=
  (objects V c).ι ⋙ gradedHomologyFunctor V c

/-- On zero-differential complexes, graded homology is naturally isomorphic to
the functor retaining their actual degree objects. -/
def homologyNatIso (V : Type u) [Category.{v} V] [HasZeroMorphisms V]
    [CategoryWithHomology V] (c : ComplexShape I) : homologyFunctor V c ≅ degrees V c :=
  NatIso.ofComponents
    (fun K => GradedObject.isoMk _ _ (fun i => homologyIso K.property i)) (by
      intro K L f
      funext i
      exact homologyIso_naturality K.property L.property f.hom i)

/-- The restricted graded homology functor is an equivalence, derived from its
natural comparison with the degree functor and the zero-differential reconstruction. -/
instance homologyFunctor_isEquivalence : (homologyFunctor V c).IsEquivalence := by
  let e : GradedObject I V ≌ Complexes V c := gradedEquivalence V c
  have he : e.inverse.IsEquivalence := inferInstance
  let _ : (degrees V c).IsEquivalence := he
  exact Functor.isEquivalence_of_iso (homologyNatIso V c).symm

/-- Homology gives the zero-differential category its canonical equivalence to graded
objects, with no comparison-isomorphism premise. -/
def homologyEquivalence (V : Type u) [Category.{v} V] [HasZeroMorphisms V]
    [CategoryWithHomology V] (c : ComplexShape I) : Complexes V c ≌ GradedObject I V :=
  (homologyFunctor V c).asEquivalence

end ZeroDifferential

end HomologicalComplex
