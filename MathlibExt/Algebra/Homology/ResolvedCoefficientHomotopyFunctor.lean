/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolvedCoefficientComplexComparison
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.NatIso
import Mathlib.Tactic

/-!
# Resolved coefficients as a native homotopy-category functor

Native projective-resolution lifts need not compose as chain maps, but their
native homotopies make tensor-total a genuine coefficient functor into the
homotopy category. Actual fixed-complex maps give natural transformations.
The existing tensor homotopy comparison supplies computed natural isomorphisms
when the fixed complexes are related by actual chain homotopies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.ResolvedCoefficientTensor

variable (R : Type u) [CommRing R]
local notation "C" => ModuleCat.{max u w} R
local notation "D" => ModuleCat.{v} R
local notation "E" => ModuleCat.{max u v w} R
local notation "c" => ComplexShape.down ℕ
local notation "Q" => HomotopyCategory.quotient E c
local notation "F" => ModuleCat.tensorBifunctorAt.{u, v, max u w} R

local instance (K : ChainComplex D ℕ) (P : ChainComplex C ℕ) :
    HomologicalComplex.HasMapBifunctor K P F c :=
  HomologicalComplex₂.hasTotalDownNat _

local notation "T" => F.map₂HomologicalComplex c c c

/-- The actual resolved tensor model is functorial before taking homology,
in the native homotopy category. -/
def homotopyFunctor (K : ChainComplex D ℕ) : C ⥤ HomotopyCategory E c where
  obj M := Q.obj (model R K M)
  map f := Q.map (coefficientMap R K f)
  map_id M := by
    let P := projectiveResolution M
    have h := mapCoefficientHomotopy R K (ProjectiveResolution.liftIdHomotopy M P)
    change Q.map ((complexFunctor R K).map (ProjectiveResolution.lift (𝟙 M) P P)) = 𝟙 _
    rw [HomotopyCategory.eq_of_homotopy _ _ h, (complexFunctor R K).map_id, Q.map_id]
  map_comp {M N P} f g := by
    let PM := projectiveResolution M
    let PN := projectiveResolution N
    let PP := projectiveResolution P
    have h := mapCoefficientHomotopy R K
      (ProjectiveResolution.liftCompHomotopy f g PM PN PP)
    change Q.map ((complexFunctor R K).map (ProjectiveResolution.lift (f ≫ g) PM PP)) = _
    rw [HomotopyCategory.eq_of_homotopy _ _ h,
      (complexFunctor R K).map_comp, Q.map_comp]

/-- Native uniqueness of augmented resolution lifts supplies the actual
tensor homotopy for addition of coefficient maps. -/
def coefficientMap_addHomotopy (K : ChainComplex D ℕ) {M N : C} (f g : M ⟶ N) :
    Homotopy (coefficientMap R K (f + g))
      (coefficientMap R K f + coefficientMap R K g) := by
  let PM := projectiveResolution M
  let PN := projectiveResolution N
  let a := ProjectiveResolution.lift (f + g) PM PN
  let b := ProjectiveResolution.lift f PM PN + ProjectiveResolution.lift g PM PN
  have ha : a ≫ PN.π = PM.π ≫ (ChainComplex.single₀ C).map (f + g) :=
    ProjectiveResolution.lift_commutes _ _ _
  have hb : b ≫ PN.π = PM.π ≫ (ChainComplex.single₀ C).map (f + g) := by
    simp only [b, Preadditive.add_comp, ProjectiveResolution.lift_commutes,
      Functor.map_add, Preadditive.comp_add]
  let h := mapCoefficientHomotopy R K
    (ProjectiveResolution.liftHomotopy (f + g) a b ha hb)
  exact h.trans (Homotopy.ofEq ((complexFunctor R K).map_add _ _))

/-- The actual coefficient functor is additive, even though the chosen
resolution lifts satisfy addition only through native homotopies. -/
instance homotopyFunctor_additive (K : ChainComplex D ℕ) :
    (homotopyFunctor R K).Additive where
  map_add {M N f g} := by
    change Q.map (coefficientMap R K (f + g)) =
      Q.map (coefficientMap R K f) + Q.map (coefficientMap R K g)
    rw [HomotopyCategory.eq_of_homotopy _ _ (coefficientMap_addHomotopy R K f g), Q.map_add]

/-- An actual complex map induces the native transformation on the chosen
coefficient resolutions in the homotopy category. -/
def homotopyTransformation {K L : ChainComplex D ℕ} (a : K ⟶ L) :
    homotopyFunctor R K ⟶ homotopyFunctor R L where
  app M := Q.map ((T.map a).app (projectiveResolution M).complex)
  naturality {M N} f := by
    have h := (T.map a).naturality
      (ProjectiveResolution.lift f (projectiveResolution M) (projectiveResolution N))
    simpa only [Functor.map_comp] using congrArg Q.map h

/-- Identity fixed-complex maps induce identity transformations. -/
@[simp]
theorem homotopyTransformation_id (K : ChainComplex D ℕ) :
    homotopyTransformation R (𝟙 K) = 𝟙 (homotopyFunctor R K) := by
  apply NatTrans.ext
  funext M
  simp only [homotopyTransformation, T.map_id, NatTrans.id_app, Q.map_id]

/-- Actual fixed-complex maps compose as natural transformations. -/
@[simp]
theorem homotopyTransformation_comp {K L P : ChainComplex D ℕ}
    (a : K ⟶ L) (b : L ⟶ P) :
    homotopyTransformation R (a ≫ b) =
      homotopyTransformation R a ≫ homotopyTransformation R b := by
  apply NatTrans.ext
  funext M
  simp only [homotopyTransformation, T.map_comp, NatTrans.comp_app, Q.map_comp]

/-- Actual chain homotopies give equal transformations after the native quotient. -/
theorem homotopyTransformation_eq_of_homotopy
    {K L : ChainComplex D ℕ} {a b : K ⟶ L} (h : Homotopy a b) :
    homotopyTransformation R a = homotopyTransformation R b := by
  apply NatTrans.ext
  funext M
  exact HomotopyCategory.eq_of_homotopy _ _ (mapComplexHomotopy R h M)

/-- The existing actual complex homotopy equivalence induces a computed
natural isomorphism of resolved coefficient functors. -/
def homotopyFunctorComparison {K L : ChainComplex D ℕ}
    (h : HomotopyEquiv K L) : homotopyFunctor R K ≅ homotopyFunctor R L :=
  NatIso.ofComponents
    (fun M => HomotopyCategory.isoOfHomotopyEquiv (complexHomotopyEquiv R h M))
    (fun f => (homotopyTransformation R h.hom).naturality f)

/-- The homotopy-category comparison retains the actual forward complex map. -/
@[simp]
theorem homotopyFunctorComparison_hom {K L : ChainComplex D ℕ}
    (h : HomotopyEquiv K L) :
    (homotopyFunctorComparison R h).hom = homotopyTransformation R h.hom := rfl

/-- The inverse retains the actual reverse map. -/
@[simp]
theorem homotopyFunctorComparison_inv {K L : ChainComplex D ℕ}
    (h : HomotopyEquiv K L) :
    (homotopyFunctorComparison R h).inv = homotopyTransformation R h.inv := rfl

/-- Simultaneous actual fixed-complex and coefficient changes in the native
homotopy category. -/
def homotopyBaseChange {K L : ChainComplex D ℕ} (a : K ⟶ L)
    {M N : C} (f : M ⟶ N) :
    (homotopyFunctor R K).obj M ⟶ (homotopyFunctor R L).obj N :=
  (homotopyFunctor R K).map f ≫ (homotopyTransformation R a).app N

/-- Either order of changing the actual complex and coefficient agrees. -/
theorem homotopyBaseChange_commutes {K L : ChainComplex D ℕ} (a : K ⟶ L)
    {M N : C} (f : M ⟶ N) :
    homotopyBaseChange R a f =
      (homotopyTransformation R a).app M ≫ (homotopyFunctor R L).map f :=
  (homotopyTransformation R a).naturality f

/-- The actual simultaneous chain map represents the homotopy-category change. -/
theorem homotopyBaseChange_eq_quotientMap {K L : ChainComplex D ℕ} (a : K ⟶ L)
    {M N : C} (f : M ⟶ N) :
    homotopyBaseChange R a f = Q.map (simultaneousChainMap R a f) :=
  (Q.map_comp _ _).symm

/-- Every actual commuting comparison square gives the functorial comparison
square for simultaneous ground-coefficient changes. -/
@[reassoc]
theorem homotopyFunctorComparison_baseChange
    {K L K' L' : ChainComplex D ℕ}
    (h : HomotopyEquiv K L) (h' : HomotopyEquiv K' L')
    (a : K ⟶ K') (b : L ⟶ L') (hs : a ≫ h'.hom = h.hom ≫ b)
    {M N : C} (f : M ⟶ N) :
    homotopyBaseChange R a f ≫ (homotopyFunctorComparison R h').hom.app N =
      (homotopyFunctorComparison R h).hom.app M ≫ homotopyBaseChange R b f := by
  have e := simultaneousChainMap_complexSquare R h.hom h'.hom a b hs f
  simpa only [homotopyBaseChange_eq_quotientMap, homotopyFunctorComparison,
    HomotopyCategory.isoOfHomotopyEquiv, complexHomotopyEquiv,
    Functor.map_comp] using congrArg Q.map e

/-- The native homotopy-category homology factor calibrates the resolved
coefficient functor to the existing actual homology functor. -/
def homotopyFunctorHomologyIso (K : ChainComplex D ℕ) (n : ℕ) :
    homotopyFunctor R K ⋙ HomotopyCategory.homologyFunctor E c n ≅
      homologyFunctor R K n :=
  NatIso.ofComponents
    (fun M => (HomotopyCategory.homologyFunctorFactors E c n).app (model R K M))
    (fun f => (HomotopyCategory.homologyFunctorFactors E c n).hom.naturality
      (coefficientMap R K f))

/-- Passing the computed homotopy-category comparison through native homology
and its factor comparisons gives the original actual resolved homology map. -/
@[reassoc]
theorem homotopyComparison_homology_calibration
    {K L : ChainComplex D ℕ} (h : HomotopyEquiv K L) (M : C) (n : ℕ) :
    (homotopyFunctorHomologyIso R K n).inv.app M ≫
        (HomotopyCategory.homologyFunctor E c n).map
          ((homotopyFunctorComparison R h).hom.app M) ≫
        (homotopyFunctorHomologyIso R L n).hom.app M =
      (complexHomologyIso R h M n).hom := by
  have e := (HomotopyCategory.homologyFunctorFactors E c n).hom.naturality
    (complexHomotopyEquiv R h M).hom
  rw [Category.assoc, e, ← Category.assoc]
  simp only [homotopyFunctorHomologyIso, homotopyFunctorComparison,
    HomotopyCategory.isoOfHomotopyEquiv, Iso.inv_hom_id_app_assoc]
  rfl

end ModuleCat.ResolvedCoefficientTensor
