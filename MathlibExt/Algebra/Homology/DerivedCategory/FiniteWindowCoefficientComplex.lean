/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteWindowComparisonCanonicity
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Unbounded coefficient complexes and their actual finite windows

A coefficient module M gives the native zero-differential complex with
M in every integer degree. Native homology and localization identify
each Hⁿ with M, naturally in arbitrary module maps. The finite-window
comparison then identifies the actual degree-n window cohomology with
M and retains those same maps. This construction uses no coefficient
flatness or boundedness input and no separate homology engine.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DerivedCategory.FiniteWindow.CoefficientComplex

variable {R : Type u} [Ring R]
local notation "MC" => ModuleCat.{v} R
variable [HasDerivedCategory.{w} MC]

def complex (M : MC) : CochainComplex MC ℤ :=
  CochainComplex.of (fun _ => M) (fun _ => 0) (by intro n; simp)

theorem complex_d (M : MC) (i j : ℤ) : (complex M).d i j = 0 := by
  simp [complex, CochainComplex.of.d]

/-- The original coefficient map acts in every degree of the actual native complex. -/
def complexMap {M N : MC} (f : M ⟶ N) : complex M ⟶ complex N where
  f _ := f
  comm' i j hij := by rw [complex_d, complex_d, Category.comp_zero, Category.zero_comp]

@[simp]
theorem complexMap_id (M : MC) : complexMap (𝟙 M) = 𝟙 (complex M) := by ext n; rfl

theorem complexMap_comp {M N P : MC} (f : M ⟶ N) (g : N ⟶ P) :
    complexMap (f ≫ g) = complexMap f ≫ complexMap g := by ext n; rfl

theorem complexMap_add {M N : MC} (f g : M ⟶ N) :
    complexMap (f + g) = complexMap f + complexMap g := by ext n; rfl

private def complexHomologyIso (M : MC) (n : ℤ) : (complex M).homology n ≅ M :=
  (ShortComplex.HomologyData.ofZeros ((complex M).sc n) (complex_d M _ _) (complex_d M _ _)).left.homologyIso

private theorem complexHomologyIso_naturality {M N : MC} (f : M ⟶ N) (n : ℤ) :
    HomologicalComplex.homologyMap (complexMap f) n ≫ (complexHomologyIso N n).hom =
      (complexHomologyIso M n).hom ≫ f := by
  let φ := (HomologicalComplex.shortComplexFunctor MC (.up ℤ) n).map (complexMap f)
  let γ := ShortComplex.HomologyMapData.ofZeros φ
    (complex_d M _ _) (complex_d M _ _) (complex_d N _ _) (complex_d N _ _)
  with_unfolding_all exact γ.left.homologyMap_comm

def object (M : MC) : DerivedCategory MC := Q.obj (complex M)
def objectMap {M N : MC} (f : M ⟶ N) : object M ⟶ object N := Q.map (complexMap f)

/-- The coefficient family is packaged through the existing native derived localization. -/
def embedding : MC ⥤ DerivedCategory MC where
  obj M := object M
  map f := objectMap f
  map_id M := by simp [objectMap, complexMap_id]
  map_comp f g := by simp [objectMap, complexMap_comp]

instance embedding_additive : (embedding (R := R)).Additive where
  map_add f g := by simp [embedding, objectMap, complexMap_add]

/-- Every degree of the actual unbounded object has the original coefficient module as cohomology. -/
def cohomologyIso (M : MC) (n : ℤ) : (homologyFunctor MC n).obj (object M) ≅ M :=
  (homologyFunctorFactors MC n).app (complex M) ≪≫ complexHomologyIso M n

@[reassoc]
theorem cohomologyIso_naturality {M N : MC} (f : M ⟶ N) (n : ℤ) :
    (homologyFunctor MC n).map (objectMap f) ≫ (cohomologyIso N n).hom =
      (cohomologyIso M n).hom ≫ f := by
  dsimp only [cohomologyIso, Iso.trans_hom, objectMap]
  rw [← Category.assoc, (homologyFunctorFactors MC n).hom.naturality,
    Category.assoc, complexHomologyIso_naturality, ← Category.assoc]

def cohomologyNatIso (n : ℤ) : embedding (R := R) ⋙ homologyFunctor MC n ≅ 𝟭 MC :=
  NatIso.ofComponents (fun M => cohomologyIso M n) (fun f => cohomologyIso_naturality f n)

def degreeClass (M : MC) (n : ℤ) (x : M) : (homologyFunctor MC n).obj (object M) :=
  (cohomologyIso M n).inv x

theorem degreeClass_coordinate (M : MC) (n : ℤ) (x : M) :
    (cohomologyIso M n).hom (degreeClass M n x) = x :=
  congrArg (fun f : M ⟶ M => f x) (cohomologyIso M n).inv_hom_id

theorem degreeClass_eq_zero_iff (M : MC) (n : ℤ) (x : M) : degreeClass M n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun z => (cohomologyIso M n).hom z) h
    simpa only [degreeClass_coordinate, map_zero] using hv
  · intro h
    rw [degreeClass, h, map_zero]

/-- The original coefficient map computes the actual derived cohomology map. -/
theorem degreeClass_map {M N : MC} (f : M ⟶ N) (n : ℤ) (x : M) :
    (homologyFunctor MC n).map (objectMap f) (degreeClass M n x) = degreeClass N n (f x) := by
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (cohomologyIso N n).hom)
  have h := congrArg (fun k => k (degreeClass M n x)) (cohomologyIso_naturality f n)
  simpa only [ModuleCat.comp_apply, degreeClass_coordinate] using h

/-- A nonzero coefficient detects failure of every proposed lower cohomological bound. -/
theorem object_not_isGE (M : MC) (x : M) (hx : x ≠ 0) (a : ℤ) : ¬ (object M).IsGE a := by
  intro h
  letI := h
  have hz := DerivedCategory.isZero_of_isGE (object M) a (a - 1) (by omega)
  letI := ModuleCat.subsingleton_of_isZero hz
  exact hx ((degreeClass_eq_zero_iff M (a - 1) x).mp (Subsingleton.elim _ _))

/-- A nonzero coefficient also detects failure of every upper cohomological bound. -/
theorem object_not_isLE (M : MC) (x : M) (hx : x ≠ 0) (b : ℤ) : ¬ (object M).IsLE b := by
  intro h
  letI := h
  have hz := DerivedCategory.isZero_of_isLE (object M) b (b + 1) (by omega)
  letI := ModuleCat.subsingleton_of_isZero hz
  exact hx ((degreeClass_eq_zero_iff M (b + 1) x).mp (Subsingleton.elim _ _))

/-- The actual singleton-window cohomology is computed in the original coefficient coordinates. -/
def windowCohomologyIso (M : MC) (n : ℤ) :
    (homologyFunctor MC n).obj ((window n n).obj (object M)) ≅ M :=
  (comparisonIso (𝟭 (DerivedCategory MC)) 0 0 n n n (by omega) (by omega) (object M)).symm ≪≫
    cohomologyIso M n

@[reassoc]
theorem windowCohomologyIso_naturality {M N : MC} (f : M ⟶ N) (n : ℤ) :
    (homologyFunctor MC n).map ((window n n).map (objectMap f)) ≫
        (windowCohomologyIso N n).hom = (windowCohomologyIso M n).hom ≫ f := by
  apply (cancel_epi (comparisonIso (𝟭 (DerivedCategory MC)) 0 0 n n n
    (by omega) (by omega) (object M)).hom).mp
  dsimp only [windowCohomologyIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, ← comparisonIso_naturality, Category.assoc,
    Iso.hom_inv_id_assoc, ← Category.assoc, Iso.hom_inv_id_assoc, cohomologyIso_naturality]

def windowClass (M : MC) (n : ℤ) (x : M) :
    (homologyFunctor MC n).obj ((window n n).obj (object M)) := (windowCohomologyIso M n).inv x

theorem windowClass_coordinate (M : MC) (n : ℤ) (x : M) :
    (windowCohomologyIso M n).hom (windowClass M n x) = x :=
  congrArg (fun f : M ⟶ M => f x) (windowCohomologyIso M n).inv_hom_id

theorem windowClass_eq_zero_iff (M : MC) (n : ℤ) (x : M) : windowClass M n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun z => (windowCohomologyIso M n).hom z) h
    simpa only [windowClass_coordinate, map_zero] using hv
  · intro h
    rw [windowClass, h, map_zero]

/-- The finite-window map still computes the original coefficient action. -/
theorem windowClass_map {M N : MC} (f : M ⟶ N) (n : ℤ) (x : M) :
    (homologyFunctor MC n).map ((window n n).map (objectMap f)) (windowClass M n x) =
      windowClass N n (f x) := by
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (windowCohomologyIso N n).hom)
  have h := congrArg (fun k => k (windowClass M n x)) (windowCohomologyIso_naturality f n)
  simpa only [ModuleCat.comp_apply, windowClass_coordinate] using h

end DerivedCategory.FiniteWindow.CoefficientComplex
