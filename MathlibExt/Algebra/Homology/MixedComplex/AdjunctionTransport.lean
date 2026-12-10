/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.FunctorTransportComposition
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Additive adjunctions on mixed complexes

The original unit and counit act in every mixed degree. Native identity
and composition comparisons identify their endpoints; the two triangle
equations remain the original triangle equations in each degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Category HomologicalComplex

namespace CategoryTheory.Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] {F : C ⥤ D} {G : D ⥤ C}
  [F.Additive] [G.Additive] (adj : F ⊣ G)

/-- The original adjunction unit, with its native identity and composition
endpoints transported to the actual mixed functors. -/
def mixedUnit : 𝟭 (MixedComplex C) ⟶ F.mapMixedComplex ⋙ G.mapMixedComplex :=
  (Functor.mapMixedComplexIdIso (C := C)).inv ≫ adj.unit.mapMixedComplex ≫
    (Functor.mapMixedComplexCompIso F G).inv

/-- The original adjunction counit, with its actual mixed functor endpoints. -/
def mixedCounit : G.mapMixedComplex ⋙ F.mapMixedComplex ⟶ 𝟭 (MixedComplex D) :=
  (Functor.mapMixedComplexCompIso G F).hom ≫ adj.counit.mapMixedComplex ≫
    (Functor.mapMixedComplexIdIso (C := D)).hom

/-- The transported unit is the original unit in every native degree. -/
@[simp]
theorem mixedUnit_app_f (M : MixedComplex C) (n : ℕ) :
    ((mixedUnit adj).app M).underlying.f n = adj.unit.app (M.underlying.X n) := by
  simp [mixedUnit, Functor.mapMixedComplexIdIso, Functor.mapMixedComplexCompIso,
    MixedComplex.isoOfUnderlying, Functor.mapHomologicalComplexIdIso,
    Functor.mapHomologicalComplexCompIso, NatIso.mapHomologicalComplex,
    NatTrans.mapMixedComplex, MixedComplex.comp_underlying, HomologicalComplex.comp_f]

/-- The transported counit is the original counit in every native degree. -/
@[simp]
theorem mixedCounit_app_f (N : MixedComplex D) (n : ℕ) :
    ((mixedCounit adj).app N).underlying.f n = adj.counit.app (N.underlying.X n) := by
  simp [mixedCounit, Functor.mapMixedComplexIdIso, Functor.mapMixedComplexCompIso,
    MixedComplex.isoOfUnderlying, Functor.mapHomologicalComplexIdIso,
    Functor.mapHomologicalComplexCompIso, NatIso.mapHomologicalComplex,
    NatTrans.mapMixedComplex, MixedComplex.comp_underlying, HomologicalComplex.comp_f]

/-- The degreewise unit and counit give an actual adjunction on the
existing mixed-complex categories. No tensor strength or exactness is needed. -/
def mapMixedComplex : F.mapMixedComplex ⊣ G.mapMixedComplex where
  unit := mixedUnit adj
  counit := mixedCounit adj
  left_triangle_components M := by
    apply MixedComplex.hom_ext
    ext n
    change F.map (((mixedUnit adj).app M).underlying.f n) ≫
      ((mixedCounit adj).app (F.mapMixedComplexObj M)).underlying.f n = 𝟙 _
    rw [mixedUnit_app_f, mixedCounit_app_f]
    exact adj.left_triangle_components (M.underlying.X n)
  right_triangle_components N := by
    apply MixedComplex.hom_ext
    ext n
    change ((mixedUnit adj).app (G.mapMixedComplexObj N)).underlying.f n ≫
      G.map (((mixedCounit adj).app N).underlying.f n) = 𝟙 _
    rw [mixedUnit_app_f, mixedCounit_app_f]
    exact adj.right_triangle_components (N.underlying.X n)

/-- The mixed unit still commutes with the actual mapped B in every degree. -/
theorem mixedUnit_comm_B (M : MixedComplex C) (n : ℕ) :
    adj.unit.app (M.underlying.X n) ≫ G.map (F.map (M.B n)) =
      M.B n ≫ adj.unit.app (M.underlying.X (n + 1)) := by
  simpa only [mixedUnit_app_f, Functor.mapMixedComplexObj_B] using
    ((mixedUnit adj).app M).comm_B n

/-- The mixed counit retains the original naturality square for B. -/
theorem mixedCounit_comm_B (N : MixedComplex D) (n : ℕ) :
    adj.counit.app (N.underlying.X n) ≫ N.B n =
      F.map (G.map (N.B n)) ≫ adj.counit.app (N.underlying.X (n + 1)) := by
  simpa only [mixedCounit_app_f, Functor.mapMixedComplexObj_B] using
    ((mixedCounit adj).app N).comm_B n

end CategoryTheory.Adjunction
