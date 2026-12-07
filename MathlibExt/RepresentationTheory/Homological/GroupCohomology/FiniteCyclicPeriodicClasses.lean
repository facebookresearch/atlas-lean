/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientShortExact
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientQuotients

/-!
# Periodic cocycles and cyclic coefficient quotient classes

In odd degree the periodic cocycles are the kernel of the norm; in positive
even degree they are the kernel of the generator difference. The cycle and
homology isomorphisms preserve the coefficient vector and identify the
periodic class projection with the corresponding quotient class projection.
These identities provide coordinates for connecting homomorphisms.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] {S T : ShortComplex (ModuleCat.{v} R)}

/-- A short-complex isomorphism transports the cycle projection to the quotient chart. -/
lemma moduleCatClassTransport (e : S ≅ T) :
    (cyclesMapIso e ≪≫ T.moduleCatCyclesIso).inv ≫ S.homologyπ =
      T.moduleCatLeftHomologyData.π ≫ (homologyMapIso e ≪≫ T.moduleCatHomologyIso).inv := by
  change T.moduleCatCyclesIso.inv ≫ cyclesMap e.inv ≫ S.homologyπ =
    T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv ≫ homologyMap e.inv
  rw [← homologyπ_naturality e.inv, ← Category.assoc,
    moduleCatCyclesIso_inv_π, Category.assoc]

end CategoryTheory.ShortComplex

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)

lemma periodicDifferential_even (A : Rep k G) (i : ℕ) (hi : Even i) :
    (moduleCatCochainComplex A g).d i (i + 1) = coefficientDifference g A := by
  simp [moduleCatCochainComplex, HomologicalComplex.alternatingConst, hi]

lemma periodicDifferential_odd (A : Rep k G) (i : ℕ) (hi : Odd i) :
    (moduleCatCochainComplex A g).d i (i + 1) = coefficientNorm A := by
  simp [moduleCatCochainComplex, HomologicalComplex.alternatingConst,
    Nat.not_even_iff_odd.mpr hi]

/-- Odd periodic cocycles identify with the coefficient norm kernel. -/
def oddPeriodicCyclesIso (A : Rep k G) (i : ℕ) (hi : Odd i) :
    (moduleCatCochainComplex A g).cycles i ≅ oddCoefficientCycles A :=
  ShortComplex.cyclesMapIso (oddPeriodicShortComplexIso g A i hi) ≪≫
    (subCompNormHom A g).moduleCatCyclesIso

/-- Positive even periodic cocycles identify with the generator-difference kernel. -/
def evenPeriodicCyclesIso (A : Rep k G) (i : ℕ) [NeZero i] (hi : Even i) :
    (moduleCatCochainComplex A g).cycles i ≅ evenCoefficientCycles g A :=
  ShortComplex.cyclesMapIso (evenPeriodicShortComplexIso g A i hi) ≪≫
    (normHomCompSub A g).moduleCatCyclesIso

@[reassoc]
lemma oddPeriodicCyclesIso_i (A : Rep k G) (i : ℕ) (hi : Odd i) :
    (oddPeriodicCyclesIso g A i hi).hom ≫
      ModuleCat.ofHom (coefficientNorm A).hom.ker.subtype =
        (moduleCatCochainComplex A g).iCycles i := by
  rw [oddPeriodicCyclesIso, Iso.trans_hom, Category.assoc,
    ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i]
  change (moduleCatCochainComplex A g).iCycles i ≫ 𝟙 _ = _
  exact Category.comp_id _

@[reassoc]
lemma evenPeriodicCyclesIso_i (A : Rep k G) (i : ℕ) [NeZero i] (hi : Even i) :
    (evenPeriodicCyclesIso g A i hi).hom ≫
      ModuleCat.ofHom (coefficientDifference g A).hom.ker.subtype =
        (moduleCatCochainComplex A g).iCycles i := by
  rw [evenPeriodicCyclesIso, Iso.trans_hom, Category.assoc,
    ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i]
  change (moduleCatCochainComplex A g).iCycles i ≫ 𝟙 _ = _
  exact Category.comp_id _

@[simp]
lemma oddPeriodicCyclesIso_inv_i (A : Rep k G) (i : ℕ) (hi : Odd i)
    (z : oddCoefficientCycles A) :
    ((moduleCatCochainComplex A g).iCycles i).hom
      ((oddPeriodicCyclesIso g A i hi).inv.hom z) = z.val := by
  have h : (oddPeriodicCyclesIso g A i hi).inv ≫
      (moduleCatCochainComplex A g).iCycles i =
        ModuleCat.ofHom (coefficientNorm A).hom.ker.subtype := by
    rw [← oddPeriodicCyclesIso_i g A i hi, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun f : oddCoefficientCycles A ⟶ ModuleCat.of k A.V => f.hom z) h

@[simp]
lemma evenPeriodicCyclesIso_inv_i (A : Rep k G) (i : ℕ) [NeZero i] (hi : Even i)
    (z : evenCoefficientCycles g A) :
    ((moduleCatCochainComplex A g).iCycles i).hom
      ((evenPeriodicCyclesIso g A i hi).inv.hom z) = z.val := by
  have h : (evenPeriodicCyclesIso g A i hi).inv ≫
      (moduleCatCochainComplex A g).iCycles i =
        ModuleCat.ofHom (coefficientDifference g A).hom.ker.subtype := by
    rw [← evenPeriodicCyclesIso_i g A i hi, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun f : evenCoefficientCycles g A ⟶ ModuleCat.of k A.V => f.hom z) h

lemma oddCoefficientCohomologyIso_factor (A : Rep k G) (i : ℕ) (hi : Odd i) :
    oddCoefficientCohomologyIso g hg A i hi = periodicCohomologyIso g hg A i ≪≫
      ShortComplex.homologyMapIso (oddPeriodicShortComplexIso g A i hi) ≪≫
        (subCompNormHom A g).moduleCatHomologyIso := rfl

lemma evenCoefficientCohomologyIso_factor (A : Rep k G) (i : ℕ) [NeZero i] (hi : Even i) :
    evenCoefficientCohomologyIso g hg A i hi = periodicCohomologyIso g hg A i ≪≫
      ShortComplex.homologyMapIso (evenPeriodicShortComplexIso g A i hi) ≪≫
        (normHomCompSub A g).moduleCatHomologyIso := rfl

/-- The odd coefficient class projection is the periodic cocycle class projection. -/
lemma oddPeriodicClassProjection (A : Rep k G) (i : ℕ) (hi : Odd i) :
    (oddPeriodicCyclesIso g A i hi).inv ≫ periodicClassProjection g hg A i =
      oddClassProjection g hg A i hi := by
  have h := ShortComplex.moduleCatClassTransport (oddPeriodicShortComplexIso g A i hi)
  dsimp only [oddPeriodicCyclesIso, periodicClassProjection, oddClassProjection]
  rw [oddCoefficientCohomologyIso_factor]
  simpa only [Iso.trans_inv, Category.assoc] using
    congrArg (fun f => f ≫ (periodicCohomologyIso g hg A i).inv) h

/-- The positive even coefficient class projection is the periodic class projection. -/
lemma evenPeriodicClassProjection (A : Rep k G) (i : ℕ) [NeZero i] (hi : Even i) :
    (evenPeriodicCyclesIso g A i hi).inv ≫ periodicClassProjection g hg A i =
      evenClassProjection g hg A i hi := by
  have h := ShortComplex.moduleCatClassTransport (evenPeriodicShortComplexIso g A i hi)
  dsimp only [evenPeriodicCyclesIso, periodicClassProjection, evenClassProjection]
  rw [evenCoefficientCohomologyIso_factor]
  simpa only [Iso.trans_inv, Category.assoc] using
    congrArg (fun f => f ≫ (periodicCohomologyIso g hg A i).inv) h

/-- A periodic coefficient cocycle determines a group-cohomology class. -/
def coefficientPeriodicClass (A : Rep k G) (i : ℕ) (z : A)
    (hz : ((moduleCatCochainComplex A g).d i (i + 1)).hom z = 0) : groupCohomology A i :=
  (periodicClassProjection g hg A i).hom
    ((moduleCatCochainComplex A g).cyclesMk z (i + 1) (by simp) hz)

lemma coefficientPeriodicClass_odd (A : Rep k G) (i : ℕ) (hi : Odd i)
    (z : oddCoefficientCycles A) :
    coefficientPeriodicClass g hg A i z.val
        (by simpa only [periodicDifferential_odd g A i hi] using z.property) =
      (oddClassProjection g hg A i hi).hom z := by
  have hcycle : (moduleCatCochainComplex A g).cyclesMk z.val (i + 1) (by simp)
      (by simpa only [periodicDifferential_odd g A i hi] using z.property) =
        (oddPeriodicCyclesIso g A i hi).inv.hom z := by
    apply (ModuleCat.mono_iff_injective ((moduleCatCochainComplex A g).iCycles i)).mp inferInstance
    simp only [HomologicalComplex.i_cyclesMk, oddPeriodicCyclesIso_inv_i]
  rw [coefficientPeriodicClass, hcycle]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun f => f.hom z) (oddPeriodicClassProjection g hg A i hi)

lemma coefficientPeriodicClass_even (A : Rep k G) (i : ℕ) [NeZero i] (hi : Even i)
    (z : evenCoefficientCycles g A) :
    coefficientPeriodicClass g hg A i z.val
        (by simpa only [periodicDifferential_even g A i hi] using z.property) =
      (evenClassProjection g hg A i hi).hom z := by
  have hcycle : (moduleCatCochainComplex A g).cyclesMk z.val (i + 1) (by simp)
      (by simpa only [periodicDifferential_even g A i hi] using z.property) =
        (evenPeriodicCyclesIso g A i hi).inv.hom z := by
    apply (ModuleCat.mono_iff_injective ((moduleCatCochainComplex A g).iCycles i)).mp inferInstance
    simp only [HomologicalComplex.i_cyclesMk, evenPeriodicCyclesIso_inv_i]
  rw [coefficientPeriodicClass, hcycle]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun f => f.hom z) (evenPeriodicClassProjection g hg A i hi)

end Rep.FiniteCyclicGroup
