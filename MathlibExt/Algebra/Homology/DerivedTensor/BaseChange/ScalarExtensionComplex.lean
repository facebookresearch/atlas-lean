/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.LocalizedTensorShift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Scalar extension of actual projective complexes

For arbitrary commutative ring homomorphisms, restriction of scalars is exact. Its native
adjunction with scalar extension therefore proves projective preservation by extension.
This statement has independent ring and coefficient universes in their common carrier world.

Applying the existing additive complex functor extends an actual projective complex term by
term and preserves its upper support bound. No flatness of the target scalar ring is assumed,
and no assertion is made that an ordinary augmentation stays a QI after scalar extension.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat.DerivedTensor.BaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Native scalar extension in a common carrier world containing both rings and coefficients. -/
abbrev extendModules (f : R →+* S) :
    ModuleCat.{max u v w} R ⥤ ModuleCat.{max u v w} S := ModuleCat.extendScalars f

/-- Native restriction preserves the common coefficient carrier world. -/
abbrev restrictModules (f : R →+* S) :
    ModuleCat.{max u v w} S ⥤ ModuleCat.{max u v w} R := ModuleCat.restrictScalars f

/-- Restriction is exact because its actual underlying module maps are unchanged. -/
theorem restrictModules_map_exact (f : R →+* S)
    (A : ShortComplex (ModuleCat.{max u v w} S)) (hA : A.Exact) :
    (A.map (restrictModules.{u, v, w} f)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact A).mp hA

/-- The native exact restriction functor preserves homology, independently of scalar flatness. -/
theorem restrictModules_preservesHomology (f : R →+* S) :
    (restrictModules.{u, v, w} f).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (restrictModules_map_exact f)

/-- Exact restriction preserves actual epimorphisms; this is the projective-adjunction input. -/
theorem restrictModules_preservesEpimorphisms (f : R →+* S) :
    (restrictModules.{u, v, w} f).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_map_exact _ (restrictModules_map_exact f)

/-- Scalar extension is additive by its native left-adjoint finite-colimit preservation. -/
theorem extendModules_additive (f : R →+* S) : (extendModules.{u, v, w} f).Additive :=
  preservesFiniteColimits_le_additiveFunctor _ _ _ (by infer_instance)

/-- The actual extension-restriction adjunction and exact restriction earn projectivity
of every extended module, with no target-ring flatness condition. -/
theorem extendModules_preservesProjective (f : R →+* S) :
    (extendModules.{u, v, w} f).PreservesProjectiveObjects := by
  letI := restrictModules_preservesEpimorphisms.{u, v, w} f
  let adj : extendModules.{u, v, w} f ⊣ restrictModules.{u, v, w} f :=
    ModuleCat.extendRestrictScalarsAdj f
  exact Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms adj

/-- The actual native complex functor for extension of scalars. -/
def extendComplexFunctor (f : R →+* S) :
    CochainComplex (ModuleCat.{max u v w} R) ℤ ⥤
      CochainComplex (ModuleCat.{max u v w} S) ℤ := by
  letI := extendModules_additive.{u, v, w} f
  exact (extendModules.{u, v, w} f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The actual native exact complex functor for restriction of scalars. -/
abbrev restrictComplexFunctor (f : R →+* S) :
    CochainComplex (ModuleCat.{max u v w} S) ℤ ⥤
      CochainComplex (ModuleCat.{max u v w} R) ℤ :=
  (restrictModules.{u, v, w} f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Extension preserves actual term projectivity via the earned module adjunction theorem. -/
theorem extended_term_projective (f : R →+* S)
    (P : CochainComplex (ModuleCat.{max u v w} R) ℤ)
    [∀ i : ℤ, Projective (P.X i)] (i : ℤ) :
    Projective (((extendComplexFunctor.{u, v, w} f).obj P).X i) := by
  letI := extendModules_preservesProjective.{u, v, w} f
  change Projective ((extendModules.{u, v, w} f).obj (P.X i))
  infer_instance

/-- The native additive extension functor preserves actual bounded-above support. -/
theorem extended_isStrictlyLE (f : R →+* S)
    (P : CochainComplex (ModuleCat.{max u v w} R) ℤ) (d : ℤ) [P.IsStrictlyLE d] :
    ((extendComplexFunctor.{u, v, w} f).obj P).IsStrictlyLE d := by
  letI := extendModules_additive.{u, v, w} f
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact (extendModules.{u, v, w} f).map_isZero (P.isZero_of_isStrictlyLE d i hi)

/-- Exact restriction preserves every actual QI of possibly unbounded coefficient complexes. -/
theorem restriction_map_quasiIso (f : R →+* S)
    {L L' : CochainComplex (ModuleCat.{max u v w} S) ℤ} (g : L ⟶ L') [QuasiIso g] :
    QuasiIso ((restrictComplexFunctor.{u, v, w} f).map g) := by
  letI := restrictModules_preservesHomology.{u, v, w} f
  infer_instance

end ModuleCat.DerivedTensor.BaseChange
