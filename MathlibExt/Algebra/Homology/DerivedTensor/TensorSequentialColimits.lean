/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.DegreewiseSplitTensor
public import MathlibExt.Algebra.Homology.ExactColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Exact sequential colimits of actual tensor complexes

Native module tensor functors preserve colimits. Evaluating both degrees of the native
bicomplex, and then using graded pushforward for totalization, proves that tensoring with
any fixed unbounded complex preserves sequential colimits. The comparison with colimits
is proved natural in the moving coefficient-complex map.

Module AB5 and the existing homology-colimit comparison prove that a sequential colimit of
actual quasi-isomorphisms is a quasi-isomorphism. This gives uniform K-flatness of a colimit
of K-flat stages and will be applied to the exhaustive lower-truncation diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- The native module bicomplex total functor preserves sequential colimits by its actual
graded pushforward description. No finite-fiber condition is imposed on total degrees. -/
theorem totalFunctor_preservesSequentialColimits :
    PreservesColimitsOfShape ℕ
      (HomologicalComplex₂.totalFunctor (ModuleCat.{u} R)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro i
  let E := HomologicalComplex₂.toGradedObjectFunctor (ModuleCat.{u} R)
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⋙
      GradedObject.map (ModuleCat.{u} R)
        (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
          GradedObject.eval i
  letI : PreservesColimitsOfShape ℕ E := by
    letI : PreservesColimitsOfShape ℕ (GradedObject.map (ModuleCat.{u} R)
        (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ))) :=
      GradedObject.preservesColimitsOfShape_map ℕ _
    infer_instance
  exact preservesColimitsOfShape_of_natIso
    (HomologicalComplex₂.totalFunctorCompEvalIso (C := ModuleCat.{u} R)
      (c₁ := ComplexShape.up ℤ) (c₂ := ComplexShape.up ℤ) (c₁₂ := ComplexShape.up ℤ) i).symm

/-- The actual tensor bicomplex with a fixed unbounded coefficient preserves sequential
colimits, because every doubly evaluated functor is a native module tensor functor. -/
theorem tensorBicomplexRight_preservesSequentialColimits (L : Complex R) :
    PreservesColimitsOfShape ℕ (tensorBicomplexRight L) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro i
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro j
  change PreservesColimitsOfShape ℕ
    (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i ⋙ tensorRight (L.X j))
  infer_instance

/-- Tensoring an actual cochain complex on the right with any fixed unbounded coefficient
complex preserves sequential colimits. -/
theorem tensorRight_preservesSequentialColimits (L : Complex R) :
    PreservesColimitsOfShape ℕ ((curriedTensor (Complex R)).flip.obj L) := by
  letI := tensorBicomplexRight_preservesSequentialColimits L
  letI := totalFunctor_preservesSequentialColimits (R := R)
  change PreservesColimitsOfShape ℕ (tensorBicomplexRight L ⋙
    HomologicalComplex₂.totalFunctor (ModuleCat.{u} R)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  infer_instance

/-- The actual preserved-colimit comparison for tensoring with a fixed unbounded complex. -/
def tensorRightColimitIso (F : ℕ ⥤ Complex R) (L : Complex R) :
    colimit F ⊗ L ≅ colimit (F ⋙ (curriedTensor (Complex R)).flip.obj L) := by
  letI := tensorRight_preservesSequentialColimits L
  exact preservesColimitIso ((curriedTensor (Complex R)).flip.obj L) F

/-- The tensor-colimit comparison is natural in every actual coefficient-complex map. -/
theorem tensorRightColimitIso_naturality (F : ℕ ⥤ Complex R)
    {L L' : Complex R} (f : L ⟶ L') :
    (colimit F ◁ f) ≫ (tensorRightColimitIso F L').hom =
      (tensorRightColimitIso F L).hom ≫
        colim.map (whiskerLeft F ((curriedTensor (Complex R)).flip.map f)) := by
  let G := (curriedTensor (Complex R)).flip.obj L
  let G' := (curriedTensor (Complex R)).flip.obj L'
  let α := (curriedTensor (Complex R)).flip.map f
  let η := whiskerLeft F α
  letI := tensorRight_preservesSequentialColimits L
  letI := tensorRight_preservesSequentialColimits L'
  change α.app (colimit F) ≫ (preservesColimitIso G' F).hom =
    (preservesColimitIso G F).hom ≫ colim.map η
  apply (cancel_epi (preservesColimitIso G F).inv).1
  apply colimit.hom_ext
  intro n
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  calc
    colimit.ι (F ⋙ G) n ≫ (preservesColimitIso G F).inv ≫
        α.app (colimit F) ≫ (preservesColimitIso G' F).hom =
      G.map (colimit.ι F n) ≫ α.app (colimit F) ≫
        (preservesColimitIso G' F).hom := by
          rw [← Category.assoc, ι_preservesColimitIso_inv]
    _ = α.app (F.obj n) ≫ G'.map (colimit.ι F n) ≫
        (preservesColimitIso G' F).hom := by
          rw [← Category.assoc, α.naturality]
          simp only [Category.assoc]
    _ = α.app (F.obj n) ≫ colimit.ι (F ⋙ G') n := by
      rw [Category.assoc, ι_preservesColimitIso_hom]
    _ = colimit.ι (F ⋙ G) n ≫ colim.map η := (colimit.ι_map η n).symm

private theorem sequentialHomologyColimitIso_naturality
    {F G : ℕ ⥤ Complex R} (η : F ⟶ G) (i : ℤ) :
    HomologicalComplex.homologyMap (colim.map η) i ≫
        (HomologicalComplex.homologyColimitIso G i).hom =
      (HomologicalComplex.homologyColimitIso F i).hom ≫
        colim.map (whiskerRight η
          (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i)) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i
  apply (cancel_epi (HomologicalComplex.homologyColimitIso F i).inv).1
  apply colimit.hom_ext
  intro n
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [HomologicalComplex.ι_comp_homologyColimitIso_inv_assoc,
    ← Functor.map_comp_assoc, colimit.ι_map, Functor.map_comp, Category.assoc,
    HomologicalComplex.map_ι_comp_homologyColimitIso_hom, colimit.ι_map]

/-- In module categories, a sequential colimit of actual quasi-isomorphisms is a QI.
Native AB5 and the existing homology-colimit comparison provide exactness and convergence. -/
theorem sequentialColimitMap_quasiIso {F G : ℕ ⥤ Complex R} (η : F ⟶ G)
    (hη : ∀ n : ℕ, QuasiIso (η.app n)) : QuasiIso (colim.map η) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i
  let α := whiskerRight η H
  letI : ∀ n : ℕ, IsIso (α.app n) := fun n => by
    letI : QuasiIso (η.app n) := hη n
    infer_instance
  letI : IsIso α := NatIso.isIso_of_isIso_app α
  haveI : IsIso (H.map (colim.map η) ≫ (HomologicalComplex.homologyColimitIso G i).hom) := by
    rw [sequentialHomologyColimitIso_naturality η i]
    infer_instance
  exact IsIso.of_isIso_comp_right _ _

private theorem sequentialColimit_tensorLeft_quasiIso (F : ℕ ⥤ Complex R)
    (hF : ∀ n : ℕ, IsKFlat (F.obj n)) {L L' : Complex R}
    (f : L ⟶ L') [QuasiIso f] : QuasiIso (colimit F ◁ f) := by
  let η := whiskerLeft F ((curriedTensor (Complex R)).flip.map f)
  have hη : ∀ n : ℕ, QuasiIso (η.app n) := fun n => by
    letI : IsKFlat (F.obj n) := hF n
    infer_instance
  letI : QuasiIso (colim.map η) := sequentialColimitMap_quasiIso η hη
  haveI : QuasiIso ((colimit F ◁ f) ≫ (tensorRightColimitIso F L').hom) := by
    rw [tensorRightColimitIso_naturality F f]
    infer_instance
  exact HomologicalComplex.quasiIso_of_comp_right _ _

/-- A sequential colimit of actually K-flat complexes is uniformly K-flat against every
unbounded coefficient quasi-isomorphism. The statement uses module AB4 and AB5. -/
theorem sequentialColimit_isKFlat (F : ℕ ⥤ Complex R)
    (hF : ∀ n : ℕ, IsKFlat (F.obj n)) : IsKFlat (colimit F) where
  tensorLeft f hf := by
    letI : QuasiIso f := hf
    exact sequentialColimit_tensorLeft_quasiIso F hF f
  tensorRight f hf := by
    letI : QuasiIso f := hf
    exact (quasiIso_tensorRight_iff_tensorLeft f (colimit F)).mpr
      (sequentialColimit_tensorLeft_quasiIso F hF f)

end ModuleCat.DerivedTensor
