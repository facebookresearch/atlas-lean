/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteWindowCoefficientComplex
public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowShifts

/-!
# Shifted finite-window coefficient coordinates

For the genuinely unbounded coefficient complex, Hⁿ(K[s]) is the
original coefficient module in input degree n+s. The actual singleton
window [n+s,n+s] has the same coordinates, naturally in all coefficient
maps. The native output-shift square identifies this chart with the
earned window comparison rather than assuming a truncation interchange.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DerivedCategory.FiniteWindow.CoefficientComplex

variable {R : Type u} [Ring R]
local notation "MC" => ModuleCat.{v} R
variable [HasDerivedCategory.{w} MC]

/-- Native shift cohomology computes the original input-degree coefficient. -/
def shiftedCohomologyIso (M : MC) (s n : ℤ) :
    (homologyFunctor MC n).obj ((shiftFunctor (DerivedCategory MC) s).obj (object M)) ≅ M :=
  ((homologyFunctor MC 0).shiftIso s n (n + s) (by omega)).app (object M) ≪≫
    cohomologyIso M (n + s)

/-- The actual shifted singleton-window object has the same original coefficient chart. -/
def shiftedWindowCohomologyIso (M : MC) (s n : ℤ) :
    (homologyFunctor MC n).obj ((shiftFunctor (DerivedCategory MC) s).obj
      ((window (n + s) (n + s)).obj (object M))) ≅ M :=
  ((homologyFunctor MC 0).shiftIso s n (n + s) (by omega)).app
    ((window (n + s) (n + s)).obj (object M)) ≪≫ windowCohomologyIso M (n + s)

@[reassoc]
theorem shiftedWindowCohomologyIso_naturality {M N : MC} (f : M ⟶ N) (s n : ℤ) :
    (homologyFunctor MC n).map ((shiftFunctor (DerivedCategory MC) s).map
      ((window (n + s) (n + s)).map (objectMap f))) ≫
        (shiftedWindowCohomologyIso N s n).hom =
      (shiftedWindowCohomologyIso M s n).hom ≫ f := by
  dsimp only [shiftedWindowCohomologyIso, Iso.trans_hom]
  rw [← Category.assoc, ((homologyFunctor MC 0).shiftIso s n (n + s) (by omega)).hom.naturality,
    Category.assoc, windowCohomologyIso_naturality, ← Category.assoc]

/-- The actual shift-window comparison preserves the original coefficient coordinates. -/
theorem shiftedComparison_coordinates (M : MC) (s n : ℤ) :
    (comparisonIso (shiftFunctor (DerivedCategory MC) s) (-s) (-s) n (n + s) (n + s)
      (by omega) (by omega) (object M)).hom ≫ (shiftedWindowCohomologyIso M s n).hom =
        (shiftedCohomologyIso M s n).hom := by
  have h := comparisonIso_outputShift (𝟭 (DerivedCategory MC)) 0 0 s n
    (n + s) (n + s) (by omega) (by omega) (object M)
  simp only [zero_sub] at h
  dsimp only [shiftedWindowCohomologyIso, shiftedCohomologyIso, windowCohomologyIso,
    Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

def shiftedWindowClass (M : MC) (s n : ℤ) (x : M) :
    (homologyFunctor MC n).obj ((shiftFunctor (DerivedCategory MC) s).obj
      ((window (n + s) (n + s)).obj (object M))) := (shiftedWindowCohomologyIso M s n).inv x

theorem shiftedWindowClass_coordinate (M : MC) (s n : ℤ) (x : M) :
    (shiftedWindowCohomologyIso M s n).hom (shiftedWindowClass M s n x) = x :=
  congrArg (fun f : M ⟶ M => f x) (shiftedWindowCohomologyIso M s n).inv_hom_id

theorem shiftedWindowClass_eq_zero_iff (M : MC) (s n : ℤ) (x : M) :
    shiftedWindowClass M s n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun z => (shiftedWindowCohomologyIso M s n).hom z) h
    simpa only [shiftedWindowClass_coordinate, map_zero] using hv
  · intro h
    rw [shiftedWindowClass, h, map_zero]

/-- Every original coefficient map still acts literally in the correctly translated window. -/
theorem shiftedWindowClass_map {M N : MC} (f : M ⟶ N) (s n : ℤ) (x : M) :
    (homologyFunctor MC n).map ((shiftFunctor (DerivedCategory MC) s).map
      ((window (n + s) (n + s)).map (objectMap f))) (shiftedWindowClass M s n x) =
        shiftedWindowClass N s n (f x) := by
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (shiftedWindowCohomologyIso N s n).hom)
  have h := congrArg (fun k => k (shiftedWindowClass M s n x))
    (shiftedWindowCohomologyIso_naturality f s n)
  simpa only [ModuleCat.comp_apply, shiftedWindowClass_coordinate] using h

end DerivedCategory.FiniteWindow.CoefficientComplex
