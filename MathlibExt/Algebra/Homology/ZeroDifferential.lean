/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Homology and degree objects of zero-differential complexes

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

/-- Place a graded object in the selected shape using the existing zero-differential
functor. This name retains the reconstruction object API without a second construction. -/
abbrev ofGraded (X : GradedObject I V) : HomologicalComplex V c :=
  (zeroDifferentialFunctor (C := V) c).obj X

/-- The canonical graded-object construction has zero differentials. -/
@[deprecated HomologicalComplex.zeroDifferentialFunctor_obj_d (since := "2026-12-03")]
theorem ofGraded_zero (X : GradedObject I V) : ZeroDifferential (ofGraded (c := c) X) :=
  zeroDifferentialFunctor_obj_d X

/-- The raw reconstruction is the existing componentwise zero-differential functor. -/
@[deprecated HomologicalComplex.zeroDifferentialFunctor (since := "2026-12-03")]
abbrev ofGradedFunctor (V : Type u) [Category.{v} V] [HasZeroMorphisms V]
    (c : ComplexShape I) : GradedObject I V ⥤ HomologicalComplex V c :=
  zeroDifferentialFunctor (C := V) c

/-- Lift the existing zero-differential functor into the full subcategory using
its canonical differential equation. -/
def fromGraded (V : Type u) [Category.{v} V] [HasZeroMorphisms V]
    (c : ComplexShape I) : GradedObject I V ⥤ Complexes V c :=
  (objects V c).lift (zeroDifferentialFunctor (C := V) c)
    (fun X => zeroDifferentialFunctor_obj_d X)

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

/-- Use the existing canonical homology-to-degree comparison of the zero-map
short complex. This name is an alias, not a second choice of homology coordinates. -/
@[deprecated HomologicalComplex.zeroDifferentialHomologyIso (since := "2026-12-03")]
abbrev homologyIso (i : I) [K.HasHomology i] : K.homology i ≅ K.X i :=
  K.zeroDifferentialHomologyIso i hK

/-- The existing homology comparison sends the native cycle projection to the
original cycle inclusion. -/
@[reassoc (attr := simp)]
theorem projection_homologyIso (i : I) [K.HasHomology i] :
    K.homologyπ i ≫ (K.zeroDifferentialHomologyIso i hK).hom = K.iCycles i := by
  let H := zeroDifferentialHomologyData K i hK
  have hπ := H.homologyπ_comp_homologyIso_hom
  have hi := H.cyclesIso_hom_comp_i
  change K.homologyπ i ≫ (K.zeroDifferentialHomologyIso i hK).hom =
    H.cyclesIso.hom ≫ 𝟙 (K.X i) at hπ
  change H.cyclesIso.hom ≫ 𝟙 (K.X i) = K.iCycles i at hi
  exact hπ.trans hi

/-- The inverse of the existing comparison is the native degree-to-cycles map
followed by the homology projection, characterized by the cycle inclusion. -/
theorem homologyIso_inv (i : I) [K.HasHomology i] :
    (K.zeroDifferentialHomologyIso i hK).inv =
      (K.iCyclesIso i (c.next i) rfl (hK i (c.next i))).inv ≫ K.homologyπ i := by
  letI : IsIso (K.iCycles i) := isIso_cycles hK i
  apply (cancel_epi (K.iCycles i)).mp
  rw [← Category.assoc, K.iCyclesIso_hom_inv_id, Category.id_comp]
  rw [← projection_homologyIso hK i, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Chain maps commute with the existing homology-to-degree comparison. -/
@[reassoc]
theorem homologyIso_naturality (hL : ZeroDifferential L) (f : K ⟶ L) (i : I)
    [K.HasHomology i] [L.HasHomology i] :
    K.homologyMap f i ≫ (L.zeroDifferentialHomologyIso i hL).hom =
      (K.zeroDifferentialHomologyIso i hK).hom ≫ f.f i :=
  zeroDifferentialHomologyIso_naturality f i hK hL

attribute [deprecated HomologicalComplex.zeroDifferentialHomologyIso_naturality
  (since := "2026-12-03")] homologyIso_naturality
attribute [deprecated HomologicalComplex.zeroDifferentialHomologyIso_naturality_assoc
  (since := "2026-12-03")] homologyIso_naturality_assoc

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
    (fun K => GradedObject.isoMk _ _
      (fun i => K.obj.zeroDifferentialHomologyIso i K.property)) (by
      intro K L f
      funext i
      exact zeroDifferentialHomologyIso_naturality f.hom i K.property L.property)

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
