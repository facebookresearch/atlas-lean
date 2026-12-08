/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowComposition

/-!
# Shifts and actual finite-window comparisons

An output shift by s changes structural amplitude [e,d] to [e-s,d-s]
and cohomology degree n to n+s. The native shift sequence identifies
the two cospans, so their earned window comparisons agree. The actual
commutation of T with shifts also computes T(K[s]) from a translated
finite window of K, without replacing the native truncation engine.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (T : DerivedCategory C ⥤ DerivedCategory D) [T.CommShift ℤ] [T.IsTriangulated]
  (e d : ℤ) [StructuralAmplitude T e d] (s n : ℤ)

/-- The native output shift subtracts s from both structural bounds. -/
def outputShiftAmplitude :
    StructuralAmplitude (T ⋙ shiftFunctor (DerivedCategory D) s) (e - s) (d - s) := by
  simpa only [sub_eq_add_neg] using
    (inferInstance : StructuralAmplitude (T ⋙ shiftFunctor (DerivedCategory D) s) (e + -s) (d + -s))

/-- The native shift sequence gives the actual cohomological coordinate change. -/
def outputShiftCohomologyIso (K : DerivedCategory C) :
    (homologyFunctor D n).obj (((T ⋙ shiftFunctor (DerivedCategory D) s)).obj K) ≅
      (homologyFunctor D (n + s)).obj (T.obj K) :=
  ((homologyFunctor D 0).shiftIso s n (n + s) (by omega)).app (T.obj K)

@[reassoc]
theorem outputShiftCohomologyIso_naturality {K L : DerivedCategory C} (f : K ⟶ L) :
    (homologyFunctor D n).map ((T ⋙ shiftFunctor (DerivedCategory D) s).map f) ≫
        (outputShiftCohomologyIso T s n L).hom =
      (outputShiftCohomologyIso T s n K).hom ≫
        (homologyFunctor D (n + s)).map (T.map f) :=
  ((homologyFunctor D 0).shiftIso s n (n + s) (by omega)).hom.naturality (T.map f)

private theorem outputShift_lower (a : ℤ) (K : DerivedCategory C) :
    lowerMap (T ⋙ shiftFunctor (DerivedCategory D) s) n a K ≫
        (outputShiftCohomologyIso T s n ((TStructure.t.truncGE a).obj K)).hom =
      (outputShiftCohomologyIso T s n K).hom ≫ lowerMap T (n + s) a K :=
  ((homologyFunctor D 0).shiftIso s n (n + s) (by omega)).hom.naturality
    (T.map ((TStructure.t.truncGEπ a).app K))

private theorem outputShift_upper (a b : ℤ) (K : DerivedCategory C) :
    upperMap (T ⋙ shiftFunctor (DerivedCategory D) s) n a b K ≫
        (outputShiftCohomologyIso T s n ((TStructure.t.truncGE a).obj K)).hom =
      (outputShiftCohomologyIso T s n ((window a b).obj K)).hom ≫ upperMap T (n + s) a b K :=
  ((homologyFunctor D 0).shiftIso s n (n + s) (by omega)).hom.naturality
    (T.map ((TStructure.t.truncLEι b).app ((TStructure.t.truncGE a).obj K)))

/-- Native output-shift coordinates commute with the actual projection/inclusion comparison. -/
theorem comparisonIso_outputShift (a b : ℤ) (ha : a + d ≤ n + s) (hb : n + s ≤ b + e)
    (K : DerivedCategory C) :
    letI := outputShiftAmplitude T e d s
    (outputShiftCohomologyIso T s n K).hom ≫
        (comparisonIso T e d (n + s) a b ha hb K).hom =
      (comparisonIso (T ⋙ shiftFunctor (DerivedCategory D) s) (e - s) (d - s) n a b
        (by omega) (by omega) K).hom ≫
          (outputShiftCohomologyIso T s n ((window a b).obj K)).hom := by
  letI := outputShiftAmplitude T e d s
  letI := upperMap_isIso T e d (n + s) a b K hb
  apply (cancel_mono (upperMap T (n + s) a b K)).mp
  rw [Category.assoc, comparisonIso_cospan, ← outputShift_lower,
    Category.assoc, ← outputShift_upper, ← Category.assoc, comparisonIso_cospan]

/-- Actual commutation of T with shifts, followed by the native cohomology shift sequence. -/
def inputShiftCohomologyIso (K : DerivedCategory C) :
    (homologyFunctor D n).obj (T.obj (K⟦s⟧)) ≅
      (homologyFunctor D (n + s)).obj (T.obj K) :=
  (homologyFunctor D n).mapIso ((T.commShiftIso s).app K) ≪≫
    outputShiftCohomologyIso T s n K

@[reassoc]
theorem inputShiftCohomologyIso_naturality {K L : DerivedCategory C} (f : K ⟶ L) :
    (homologyFunctor D n).map (T.map ((shiftFunctor (DerivedCategory C) s).map f)) ≫
        (inputShiftCohomologyIso T s n L).hom =
      (inputShiftCohomologyIso T s n K).hom ≫
        (homologyFunctor D (n + s)).map (T.map f) := by
  dsimp only [inputShiftCohomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, (T.commShiftIso s).hom.naturality,
    Functor.map_comp, Category.assoc, outputShiftCohomologyIso_naturality, ← Category.assoc]

/-- A shifted input is computed from the translated finite interval of the original input. -/
def inputShiftWindowIso (K : DerivedCategory C) :
    (homologyFunctor D n).obj (T.obj (K⟦s⟧)) ≅
      (homologyFunctor D (n + s)).obj
        (T.obj ((window (n + s - d) (n + s - e)).obj K)) :=
  inputShiftCohomologyIso T s n K ≪≫ canonicalIso T e d (n + s) K

/-- The translated-window comparison retains actual shifted derived input maps. -/
@[reassoc]
theorem inputShiftWindowIso_naturality {K L : DerivedCategory C} (f : K ⟶ L) :
    (homologyFunctor D n).map (T.map ((shiftFunctor (DerivedCategory C) s).map f)) ≫
        (inputShiftWindowIso T e d s n L).hom =
      (inputShiftWindowIso T e d s n K).hom ≫
        (homologyFunctor D (n + s)).map
          (T.map ((window (n + s - d) (n + s - e)).map f)) := by
  dsimp only [inputShiftWindowIso, Iso.trans_hom]
  rw [← Category.assoc, inputShiftCohomologyIso_naturality, Category.assoc]
  exact congrArg (fun k => (inputShiftCohomologyIso T s n K).hom ≫ k)
    (comparisonIso_naturality T e d (n + s) (n + s - d) (n + s - e)
      (by omega) (by omega) f)

/-- Compare truncating the shifted input with translating the input interval before applying T. -/
def translatedWindowIso (K : DerivedCategory C) :
    (homologyFunctor D n).obj (T.obj ((window (n - d) (n - e)).obj (K⟦s⟧))) ≅
      (homologyFunctor D (n + s)).obj
        (T.obj ((window (n + s - d) (n + s - e)).obj K)) :=
  (canonicalIso T e d n (K⟦s⟧)).symm ≪≫ inputShiftWindowIso T e d s n K

/-- Both finite-window computations recover the same actual shifted-input class. -/
theorem translatedWindowIso_factor (K : DerivedCategory C) :
    (canonicalIso T e d n (K⟦s⟧)).hom ≫ (translatedWindowIso T e d s n K).hom =
      (inputShiftWindowIso T e d s n K).hom := by
  simp only [translatedWindowIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end DerivedCategory.FiniteWindow
