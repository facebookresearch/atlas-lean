/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.PlusArrowModels
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExact
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Conservativity of exact bounded-below right-derived functors

The original exact unit transports invertibility of a localized cochain map
to its actual mapped cochain map. Native quasi-isomorphism reflection then
detects the original map. Original derived arrow representatives extend this
criterion to every bounded-below derived morphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- **Invertibility through the original exact unit.**

For an additive homology-preserving \(F:C\to D\) and \(f:A\to B\) in
\(\mathrm{Ch}^+(C)\), with fixed derived categories and enough injectives in \(C\),
\[
R^+F(Q_Cf)\in\mathrm{Iso}\iff Q_D(F_*f)\in\mathrm{Iso}.
\]

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactMap_isIso_iff
    {A B : CochainComplex.Plus C} (f : A ⟶ B) :
    IsIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) ↔
      IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f)) := by
  simpa only [Functor.comp_map] using
    (NatIso.isIso_map_iff (rightDerivedFunctorPlusExactIso F) f).symm

/-- **Original quasi-isomorphisms detected by an exact derived functor.**

If \(F:C\to D\) also reflects isomorphisms, then every original bounded-below
cochain map satisfies
\(R^+F(Q_Cf)\in\mathrm{Iso}\iff f\in\mathrm{QI}\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactMap_isIso_iff_quasiIso
    [F.ReflectsIsomorphisms] {A B : CochainComplex.Plus C} (f : A ⟶ B) :
    IsIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) ↔
      QuasiIso f.hom := by
  rw [rightDerivedFunctorPlusExactMap_isIso_iff,
    DerivedCategory.Plus.isIso_Q_map_iff_quasiIso]
  change QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) ↔
    QuasiIso f.hom
  exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f.hom F

/-- **Conservativity of the exact right-derived functor.**

For additive homology-preserving \(F:C\to D\) reflecting isomorphisms, with
enough injectives in \(C\) and fixed derived categories, \(R^+F:D^+(C)\to D^+(D)\)
reflects isomorphisms of every actual derived morphism.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_reflectsIsomorphisms
    [F.ReflectsIsomorphisms] :
    F.rightDerivedFunctorPlus.ReflectsIsomorphisms := by
  letI : (DerivedCategory.Plus.Q :
      CochainComplex.Plus C ⥤ DerivedCategory.Plus C).mapArrow.EssSurj :=
    DerivedCategory.Plus.Q_mapArrow_essSurj
  refine reflectsIsomorphisms_of_mapArrow_essSurj
    (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
    F.rightDerivedFunctorPlus ?_
  intro a ha
  rw [DerivedCategory.Plus.isIso_Q_map_iff_quasiIso]
  exact (rightDerivedFunctorPlusExactMap_isIso_iff_quasiIso F a.hom).1 ha

/-- **Native reflection instance for an exact right-derived functor.**

Under the same hypotheses, the native class
\(\mathrm{ReflectsIsomorphisms}(R^+F)\) is supplied by the original-arrow criterion.

Source: derived here.
-/
instance rightDerivedFunctorPlusExact_reflectsIsomorphisms_instance
    [F.ReflectsIsomorphisms] :
    F.rightDerivedFunctorPlus.ReflectsIsomorphisms :=
  rightDerivedFunctorPlusExact_reflectsIsomorphisms F

/-- **Invertibility of an actual derived map.**

For additive homology-preserving \(F:C\to D\) reflecting isomorphisms,
\(R^+F(f)\in\mathrm{Iso}\iff f\in\mathrm{Iso}\) for \(f:X\to Y\) in \(D^+(C)\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isIso_map_iff
    [F.ReflectsIsomorphisms] {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    IsIso (F.rightDerivedFunctorPlus.map f) ↔ IsIso f :=
  isIso_iff_of_reflects_iso f F.rightDerivedFunctorPlus

/-- **Ordinary homology criterion for derived invertibility.**

Under the same hypotheses, the actual map \(f:X\to Y\) satisfies
\[
R^+F(f)\in\mathrm{Iso}\iff
\forall n\in\mathbb Z,\quad H_C^n(f)\in\mathrm{Iso}.
\]

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isIso_map_iff_homology
    [F.ReflectsIsomorphisms] {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    IsIso (F.rightDerivedFunctorPlus.map f) ↔
      ∀ n : ℤ, IsIso ((DerivedCategory.Plus.homologyFunctor C n).map f) :=
  (rightDerivedFunctorPlusExact_isIso_map_iff F f).trans
    (DerivedCategory.Plus.isIso_iff f)

/-- **Faithful exact functors are derived conservative.**

For faithful additive homology-preserving \(F:C\to D\), with enough injectives in
\(C\) and fixed derived categories, \(R^+F\) reflects actual derived isomorphisms.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_reflectsIsomorphisms_of_faithful
    [F.Faithful] :
    F.rightDerivedFunctorPlus.ReflectsIsomorphisms := by
  letI : F.ReflectsIsomorphisms := inferInstance
  exact rightDerivedFunctorPlusExact_reflectsIsomorphisms F

end CategoryTheory.Functor
