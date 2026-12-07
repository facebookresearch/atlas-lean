/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Coefficient morphisms in the native cyclic periodic complex

The differentials are the actual norm and generator difference. Every
representation morphism commutes with both, and hence acts in every degree
of the periodic cochain complex. The same coefficient morphism gives the
maps of the two short complexes used in odd and positive even degrees.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable {A B C : Rep k G} (g : G)

/-- The actual generator difference on the underlying coefficient module. -/
abbrev coefficientDifference (A : Rep k G) : ModuleCat.of k A.V ⟶ ModuleCat.of k A.V :=
  ModuleCat.ofHom (applyAsHom A g - 𝟙 A).hom.toLinearMap

/-- The actual norm on the underlying coefficient module. -/
abbrev coefficientNorm (A : Rep k G) : ModuleCat.of k A.V ⟶ ModuleCat.of k A.V :=
  ModuleCat.ofHom A.norm.asHom.hom.toLinearMap

@[simp]
lemma coefficientDifference_apply (A : Rep k G) (x : A) :
    (coefficientDifference g A).hom x = A.ρ g x - x := rfl

@[simp]
lemma coefficientNorm_apply (A : Rep k G) (x : A) :
    (coefficientNorm A).hom x = ∑ h : G, A.ρ h x := rfl

@[reassoc]
lemma coefficientDifference_comm (f : A ⟶ B) :
    coefficientDifference g A ≫ f.toModuleCatHom =
      f.toModuleCatHom ≫ coefficientDifference g B := by
  have h : (applyAsHom A g - 𝟙 A) ≫ f = f ≫ (applyAsHom B g - 𝟙 B) := by
    simp only [sub_comp, comp_sub, Category.id_comp, Category.comp_id, applyAsHom_comm]
  simpa only [Functor.map_comp, Rep.forget₂_moduleCat_map] using
    congrArg ((forget₂ (Rep k G) (ModuleCat k)).map) h

@[reassoc]
lemma coefficientNorm_comm (f : A ⟶ B) :
    coefficientNorm A ≫ f.toModuleCatHom = f.toModuleCatHom ≫ coefficientNorm B := by
  simpa only [Functor.map_comp, Rep.forget₂_moduleCat_map] using
    congrArg ((forget₂ (Rep k G) (ModuleCat k)).map) (norm_comm f).symm

/-- Every coefficient morphism acts by its actual underlying map in every degree. -/
def periodicCochainsMap (f : A ⟶ B) :
    moduleCatCochainComplex A g ⟶ moduleCatCochainComplex B g where
  f _ := f.toModuleCatHom
  comm' := by
    rintro i j rfl
    by_cases hi : Even i
    · simpa [moduleCatCochainComplex, HomologicalComplex.alternatingConst, hi] using
        coefficientDifference_comm g f
    · simpa [moduleCatCochainComplex, HomologicalComplex.alternatingConst, hi] using
        coefficientNorm_comm f

@[simp]
lemma periodicCochainsMap_apply (f : A ⟶ B) (i : ℕ) (x : A) :
    ((periodicCochainsMap g f).f i).hom x = f.hom x := rfl

@[simp]
lemma periodicCochainsMap_id (A : Rep k G) :
    periodicCochainsMap g (𝟙 A) = 𝟙 (moduleCatCochainComplex A g) := rfl

lemma periodicCochainsMap_comp (f : A ⟶ B) (h : B ⟶ C) :
    periodicCochainsMap g (f ≫ h) = periodicCochainsMap g f ≫ periodicCochainsMap g h := rfl

@[simp]
lemma periodicCochainsMap_zero (A B : Rep k G) :
    periodicCochainsMap g (0 : A ⟶ B) = 0 := rfl

/-- The native periodic cochain complex, functorial in coefficients. -/
def periodicCochainsFunctor : Rep k G ⥤ CochainComplex (ModuleCat k) ℕ where
  obj A := moduleCatCochainComplex A g
  map f := periodicCochainsMap g f
  map_id A := periodicCochainsMap_id g A
  map_comp f h := periodicCochainsMap_comp g f h

instance : (periodicCochainsFunctor (k := k) g).Additive where
  map_add _ _ := rfl

/-- The original coefficient map on the odd-degree short complex. -/
def oddCoefficientShortComplexMap (f : A ⟶ B) :
    subCompNormHom A g ⟶ subCompNormHom B g where
  τ₁ := f.toModuleCatHom
  τ₂ := f.toModuleCatHom
  τ₃ := f.toModuleCatHom
  comm₁₂ := coefficientDifference_comm g f
  comm₂₃ := coefficientNorm_comm f

/-- The original coefficient map on the positive even-degree short complex. -/
def evenCoefficientShortComplexMap (f : A ⟶ B) :
    normHomCompSub A g ⟶ normHomCompSub B g where
  τ₁ := f.toModuleCatHom
  τ₂ := f.toModuleCatHom
  τ₃ := f.toModuleCatHom
  comm₁₂ := coefficientNorm_comm f
  comm₂₃ := coefficientDifference_comm g f

/-- The short complex computing odd cohomology, with its actual coefficient maps. -/
def oddCoefficientShortComplexFunctor : Rep k G ⥤ ShortComplex (ModuleCat k) where
  obj A := subCompNormHom A g
  map f := oddCoefficientShortComplexMap g f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The short complex computing positive even cohomology, with its coefficient maps. -/
def evenCoefficientShortComplexFunctor : Rep k G ⥤ ShortComplex (ModuleCat k) where
  obj A := normHomCompSub A g
  map f := evenCoefficientShortComplexMap g f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The native parity identification in an arbitrary odd degree. -/
def oddPeriodicShortComplexIso (A : Rep k G) (n : ℕ) (hn : Odd n) :
    (moduleCatCochainComplex A g).sc n ≅ subCompNormHom A g :=
  HomologicalComplex.alternatingConstScIsoOdd (ModuleCat.of k A.V)
    (by ext; simp [sub_hom]) (by ext; simp [sub_hom])
    (fun _ _ => ComplexShape.up_nat_odd_add)
    (by rcases hn with ⟨j, rfl⟩; simp) (by simp) hn

/-- The native parity identification in an arbitrary positive even degree. -/
def evenPeriodicShortComplexIso (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n) :
    (moduleCatCochainComplex A g).sc n ≅ normHomCompSub A g :=
  HomologicalComplex.alternatingConstScIsoEven (ModuleCat.of k A.V)
    (by ext; simp [sub_hom]) (by ext; simp [sub_hom])
    (fun _ _ => ComplexShape.up_nat_odd_add)
    (by cases n with | zero => exact (NeZero.ne 0 rfl).elim | succ j => simp)
    (by simp) hn

@[reassoc]
lemma oddPeriodicShortComplexIso_naturality (f : A ⟶ B) (n : ℕ) (hn : Odd n) :
    (HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map
        (periodicCochainsMap g f) ≫ (oddPeriodicShortComplexIso g B n hn).hom =
      (oddPeriodicShortComplexIso g A n hn).hom ≫ oddCoefficientShortComplexMap g f := by
  ext <;> simp [oddPeriodicShortComplexIso, HomologicalComplex.alternatingConstScIsoOdd,
    periodicCochainsMap, oddCoefficientShortComplexMap]

@[reassoc]
lemma evenPeriodicShortComplexIso_naturality (f : A ⟶ B)
    (n : ℕ) [NeZero n] (hn : Even n) :
    (HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map
        (periodicCochainsMap g f) ≫ (evenPeriodicShortComplexIso g B n hn).hom =
      (evenPeriodicShortComplexIso g A n hn).hom ≫ evenCoefficientShortComplexMap g f := by
  ext <;> simp [evenPeriodicShortComplexIso, HomologicalComplex.alternatingConstScIsoEven,
    periodicCochainsMap, evenCoefficientShortComplexMap]

/-- Periodic cohomology in an odd degree identifies naturally with short-complex homology. -/
def oddPeriodicHomologyNatIso (n : ℕ) (hn : Odd n) :
    periodicCochainsFunctor (k := k) g ⋙
        HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n ≅
      oddCoefficientShortComplexFunctor (k := k) g ⋙ ShortComplex.homologyFunctor (ModuleCat k) :=
  NatIso.ofComponents
    (fun A => ShortComplex.homologyMapIso (oddPeriodicShortComplexIso g A n hn)) (by
      intro A B f
      have h := congrArg ShortComplex.homologyMap
        (oddPeriodicShortComplexIso_naturality g f n hn)
      simpa only [ShortComplex.homologyMap_comp] using h)

/-- Positive even periodic cohomology identifies naturally with short-complex homology. -/
def evenPeriodicHomologyNatIso (n : ℕ) [NeZero n] (hn : Even n) :
    periodicCochainsFunctor (k := k) g ⋙
        HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n ≅
      evenCoefficientShortComplexFunctor (k := k) g ⋙ ShortComplex.homologyFunctor (ModuleCat k) :=
  NatIso.ofComponents
    (fun A => ShortComplex.homologyMapIso (evenPeriodicShortComplexIso g A n hn)) (by
      intro A B f
      have h := congrArg ShortComplex.homologyMap
        (evenPeriodicShortComplexIso_naturality g f n hn)
      simpa only [ShortComplex.homologyMap_comp] using h)

end Rep.FiniteCyclicGroup
