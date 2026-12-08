/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteWindowCoefficientComplex
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Noninvertible naturality on a genuinely unbounded torsion complex

The coefficient is ℤ/6 in every integer degree. Actual coefficient maps
and natural scalar transformations of the derived identity functor act
on its native homology and finite-window coordinates. Doubling the
coordinate-one class gives a nonzero coordinate-two class; subsequent
tripling kills it. The doubling transformation is not invertible, since
it kills the nonzero coordinate-three class. These statements retain
the actual maps and the actual finite-window naturality square.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.FiniteWindow.TorsionNaturality

universe w
local notation "MC" => ModuleCat.{0} ℤ
variable [HasDerivedCategory.{w} MC]
open CoefficientComplex

def residues : MC := ModuleCat.of ℤ (ZMod 6)
def scaleMap (k : ℕ) : residues ⟶ residues := k • 𝟙 residues

theorem scaleMap_apply (k : ℕ) (x : ZMod 6) : scaleMap k x = k • x := by simp [scaleMap]

/-- The original coefficient action is the actual cohomology action in every integer degree. -/
theorem scale_degreeClass (k : ℕ) (n : ℤ) (x : ZMod 6) :
    (homologyFunctor MC n).map (objectMap (scaleMap k)) (degreeClass residues n x) =
      degreeClass residues n (k • x) := by
  simpa only [scaleMap_apply] using degreeClass_map (scaleMap k) n x

/-- The same coefficient map acts on the actual finite-window class, without changing its value. -/
theorem scale_windowClass (k : ℕ) (n : ℤ) (x : ZMod 6) :
    (homologyFunctor MC n).map ((window n n).map (objectMap (scaleMap k)))
        (windowClass residues n x) = windowClass residues n (k • x) := by
  simpa only [scaleMap_apply] using windowClass_map (scaleMap k) n x

theorem window_one_ne_zero (n : ℤ) : windowClass residues n (1 : ZMod 6) ≠ 0 := by
  intro h
  have hv := (windowClass_eq_zero_iff residues n (1 : ZMod 6)).mp h
  norm_num at hv

theorem window_two_ne_zero (n : ℤ) : windowClass residues n (2 : ZMod 6) ≠ 0 := by
  intro h
  have hv := (windowClass_eq_zero_iff residues n (2 : ZMod 6)).mp h
  norm_num at hv

theorem degree_three_ne_zero (n : ℤ) : degreeClass residues n (3 : ZMod 6) ≠ 0 := by
  intro h
  have hv := (degreeClass_eq_zero_iff residues n (3 : ZMod 6)).mp h
  norm_num at hv

/-- Doubling the actual coordinate-one window class produces the nonzero coordinate-two class. -/
theorem double_one (n : ℤ) :
    (homologyFunctor MC n).map ((window n n).map (objectMap (scaleMap 2)))
      (windowClass residues n (1 : ZMod 6)) = windowClass residues n (2 : ZMod 6) := by
  rw [scale_windowClass, show (2 : ℕ) • (1 : ZMod 6) = 2 by norm_num]

/-- Tripling the nonzero coordinate-two window class really annihilates it. -/
theorem triple_two (n : ℤ) :
    (homologyFunctor MC n).map ((window n n).map (objectMap (scaleMap 3)))
      (windowClass residues n (2 : ZMod 6)) = 0 := by
  rw [scale_windowClass, show (3 : ℕ) • (2 : ZMod 6) = 0 by norm_num, windowClass, map_zero]

theorem triple_after_double_one (n : ℤ) :
    (homologyFunctor MC n).map ((window n n).map (objectMap (scaleMap 3)))
      ((homologyFunctor MC n).map ((window n n).map (objectMap (scaleMap 2)))
        (windowClass residues n (1 : ZMod 6))) = 0 := by rw [double_one, triple_two]

/-- Natural scalar transformations of the actual derived identity functor. -/
def scalarTransformation (k : ℕ) : 𝟭 (DerivedCategory MC) ⟶ 𝟭 (DerivedCategory MC) :=
  k • 𝟙 (𝟭 (DerivedCategory MC))

@[simp]
theorem scalarTransformation_app (k : ℕ) (K : DerivedCategory MC) :
    (scalarTransformation k).app K = k • 𝟙 K := by simp [scalarTransformation, NatTrans.app_nsmul]

/-- The native additive homology functor computes the actual transformation on cohomology. -/
theorem homology_scalarTransformation (k : ℕ) (n : ℤ) (K : DerivedCategory MC) :
    (homologyFunctor MC n).map ((scalarTransformation k).app K) =
      k • 𝟙 ((homologyFunctor MC n).obj K) := by
  rw [scalarTransformation_app, Functor.map_nsmul, Functor.map_id]

theorem scalarTransformation_degreeClass (k : ℕ) (n : ℤ) (x : ZMod 6) :
    (homologyFunctor MC n).map ((scalarTransformation k).app (object residues))
      (degreeClass residues n x) = degreeClass residues n (k • x) := by
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (cohomologyIso residues n).hom)
  rw [degreeClass_coordinate, homology_scalarTransformation]
  change (cohomologyIso residues n).hom (k • degreeClass residues n x) = k • x
  rw [map_nsmul, degreeClass_coordinate]

theorem scalarTransformation_windowClass (k : ℕ) (n : ℤ) (x : ZMod 6) :
    (homologyFunctor MC n).map ((scalarTransformation k).app ((window n n).obj (object residues)))
      (windowClass residues n x) = windowClass residues n (k • x) := by
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (windowCohomologyIso residues n).hom)
  rw [windowClass_coordinate, homology_scalarTransformation]
  change (windowCohomologyIso residues n).hom (k • windowClass residues n x) = k • x
  rw [map_nsmul, windowClass_coordinate]

/-- The doubling transformation is genuinely noninvertible on this unbounded object. -/
theorem scalarTransformation_two_not_isIso (n : ℤ) :
    ¬ IsIso ((scalarTransformation 2).app (object residues)) := by
  intro h
  letI := h
  apply degree_three_ne_zero n
  apply (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((homologyFunctor MC n).map ((scalarTransformation 2).app (object residues))))
  rw [scalarTransformation_degreeClass, show (2 : ℕ) • (3 : ZMod 6) = 0 by norm_num,
    degreeClass, map_zero, map_zero]

/-- The actual noninvertible transformation satisfies the finite-window comparison square. -/
theorem scalarTransformation_window_square (k : ℕ) (n : ℤ) :
    (homologyFunctor MC n).map ((scalarTransformation k).app (object residues)) ≫
      (comparisonIso (𝟭 (DerivedCategory MC)) 0 0 n n n (by omega) (by omega) (object residues)).hom =
    (comparisonIso (𝟭 (DerivedCategory MC)) 0 0 n n n (by omega) (by omega) (object residues)).hom ≫
      (homologyFunctor MC n).map ((scalarTransformation k).app ((window n n).obj (object residues))) :=
  comparisonIso_transformation (𝟭 (DerivedCategory MC)) (𝟭 (DerivedCategory MC)) 0 0 0 0 n n n
    (by omega) (by omega) (by omega) (by omega) (scalarTransformation k) (object residues)

/-- All three coefficient classes are retained on an object unbounded in both directions. -/
theorem residues_object_unbounded (a b : ℤ) :
    ¬ (object residues).IsGE a ∧ ¬ (object residues).IsLE b :=
  ⟨object_not_isGE residues (1 : ZMod 6) (by norm_num) a,
    object_not_isLE residues (1 : ZMod 6) (by norm_num) b⟩

end DerivedCategory.FiniteWindow.TorsionNaturality
