/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalBoundedVerticalTruncation
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
meta import Lean.Elab.Tactic.Omega

/-!
# The actual single-cohomology map in vertical truncation

The first retained cohomology of `τ≥n K` is the actual retained
cohomology of `K`. Its homology projection is invertible because there is
no incoming term. The inverse projection followed by the actual cycles
inclusion constructs the canonical map `H^n(K)[-n] → τ≥n K`.

Its native cohomology map is the standard single-object chart followed
by the actual truncation-cohomology map. After applying the existing
canonical derived functor, the first-degree comparisons prove that its
degree-`n` map is invertible. Its inverse followed by the actual
single-object coefficient comparison is exactly the target factor in the
vertical truncation map. No target projectivity or comparison isomorphism
is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private instance truncGE_homologyπ_isIso (K : CochainComplex C ℤ) (n : ℤ) :
    IsIso ((K.truncGE n).homologyπ n) := by
  have hzero : IsZero (((K.truncGE n).sc n).X₁) := by
    with_unfolding_all exact isZero_of_isStrictlyGE (K.truncGE n) n (n - 1) (by omega)
  with_unfolding_all exact ((K.truncGE n).sc n).isIso_homologyπ (hzero.eq_of_src _ _)

/-- The actual single-cohomology inclusion into the native smart lower truncation. -/
def singleToLowerTruncation (K : CochainComplex C ℤ) (n : ℤ) :
    (CochainComplex.singleFunctor C n).obj (K.homology n) ⟶ K.truncGE n := by
  letI := truncGE_homologyπ_isIso K n
  exact HomologicalComplex.mkHomFromSingle
    ((retainedTruncationHomologyIso K n).hom ≫ inv ((K.truncGE n).homologyπ n) ≫ (K.truncGE n).iCycles n)
    (fun i hi => by
      obtain rfl : i = n + 1 := hi.symm
      simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero])

private theorem singleToLowerTruncation_cycles (K : CochainComplex C ℤ) (n : ℤ) :
    (singleObjCyclesSelfIso (ComplexShape.up ℤ) n (K.homology n)).inv ≫
        cyclesMap (singleToLowerTruncation K n) n =
      (retainedTruncationHomologyIso K n).hom ≫ inv ((K.truncGE n).homologyπ n) := by
  letI := truncGE_homologyπ_isIso K n
  apply (cancel_mono ((K.truncGE n).iCycles n)).mp
  rw [Category.assoc, cyclesMap_i, ← Category.assoc, singleObjCyclesSelfIso_inv_iCycles,
    singleToLowerTruncation, HomologicalComplex.mkHomFromSingle_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Its actual cohomology morphism is the retained-cohomology projection with the native single chart. -/
theorem singleToLowerTruncation_homology (K : CochainComplex C ℤ) (n : ℤ) :
    homologyMap (singleToLowerTruncation K n) n =
      (singleObjHomologySelfIso (ComplexShape.up ℤ) n (K.homology n)).hom ≫
        (retainedTruncationHomologyIso K n).hom := by
  letI := truncGE_homologyπ_isIso K n
  let e := singleObjHomologySelfIso (ComplexShape.up ℤ) n (K.homology n)
  apply (cancel_epi e.inv).mp
  calc
    e.inv ≫ homologyMap (singleToLowerTruncation K n) n =
        (singleObjCyclesSelfIso (ComplexShape.up ℤ) n (K.homology n)).inv ≫
          cyclesMap (singleToLowerTruncation K n) n ≫ (K.truncGE n).homologyπ n := by
      rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality]
    _ = (retainedTruncationHomologyIso K n).hom := by
      rw [← Category.assoc, singleToLowerTruncation_cycles, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]
    _ = e.inv ≫ (e.hom ≫ (retainedTruncationHomologyIso K n).hom) := by simp

instance singleToLowerTruncation_quasiIsoAt (K : CochainComplex C ℤ) (n : ℤ) :
    QuasiIsoAt (singleToLowerTruncation K n) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap, singleToLowerTruncation_homology]
  infer_instance

end CochainComplex

namespace CategoryTheory.Functor

universe uC vC wC wG uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
local notation "H" => DerivedCategory.homologyFunctor D

/-- The actual single-to-truncation image recovers the earned target comparison, as an equality of maps. -/
theorem canonicalSingleToLowerTruncation_comparison (K : CochainComplex C ℤ) (n : ℤ) :
    (H n).map (RF.map (DerivedCategory.Q.map (CochainComplex.singleToLowerTruncation K n))) ≫
        (canonicalFirstRetainedDegreeIso F (K.truncGE n) n).hom ≫
          F.map (CochainComplex.retainedTruncationHomologyIso K n).inv =
      (canonicalBoundedSingleHomologyIso F (K.homology n) n).hom := by
  rw [← Category.assoc, canonicalFirstRetainedDegreeIso_naturality,
    CochainComplex.singleToLowerTruncation_homology]
  simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id,
    F.map_id, Category.comp_id, canonicalBoundedSingleHomologyIso, Iso.trans_hom]

/-- The degree-`n` derived comparison is invertible because both first-degree factors are earned isomorphisms. -/
def canonicalSingleToLowerTruncationHomologyIso (K : CochainComplex C ℤ) (n : ℤ) :
    (H n).obj (RF.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C n).obj (K.homology n)))) ≅
      (H n).obj (RF.obj (DerivedCategory.Q.obj (K.truncGE n))) := by
  let e := (canonicalFirstRetainedDegreeIso F (K.truncGE n) n) ≪≫
    F.mapIso (CochainComplex.retainedTruncationHomologyIso K n).symm
  have h : (H n).map (RF.map (DerivedCategory.Q.map (CochainComplex.singleToLowerTruncation K n))) ≫
      e.hom = (canonicalBoundedSingleHomologyIso F (K.homology n) n).hom := by
    simpa only [e, Iso.trans_hom, Category.assoc] using
      canonicalSingleToLowerTruncation_comparison F K n
  letI : IsIso ((H n).map (RF.map (DerivedCategory.Q.map (CochainComplex.singleToLowerTruncation K n)))) :=
    IsIso.of_isIso_fac_right h
  exact asIso ((H n).map (RF.map (DerivedCategory.Q.map (CochainComplex.singleToLowerTruncation K n))))

@[simp]
theorem canonicalSingleToLowerTruncationHomologyIso_hom (K : CochainComplex C ℤ) (n : ℤ) :
    (canonicalSingleToLowerTruncationHomologyIso F K n).hom =
      (H n).map (RF.map (DerivedCategory.Q.map (CochainComplex.singleToLowerTruncation K n))) := rfl

/-- The vertical truncation map is the actual lower projection followed by
the inverse actual single-sheaf comparison and the original coefficient identification. -/
theorem canonicalBoundedVerticalTruncationMap_single_formula
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    canonicalBoundedVerticalTruncationMap F K b n =
      canonicalBoundedTruncationHomologyMap F K n ≫
        (canonicalSingleToLowerTruncationHomologyIso F K n).inv ≫
          (canonicalBoundedSingleHomologyIso F (K.homology n) n).hom := by
  rw [canonicalBoundedVerticalTruncationMap]
  have h := canonicalSingleToLowerTruncation_comparison F K n
  have ht : (canonicalFirstRetainedDegreeIso F (K.truncGE n) n).hom ≫
        F.map (CochainComplex.retainedTruncationHomologyIso K n).inv =
      (canonicalSingleToLowerTruncationHomologyIso F K n).inv ≫
        (canonicalBoundedSingleHomologyIso F (K.homology n) n).hom := by
    apply (cancel_epi (canonicalSingleToLowerTruncationHomologyIso F K n).hom).mp
    simpa only [Category.assoc, canonicalSingleToLowerTruncationHomologyIso_hom,
      Iso.hom_inv_id_assoc] using h
  rw [Category.assoc, ht]

/-- The actual native derived single object maps to the actual good lower truncation. -/
def nativeDerivedSingleToLowerTruncation (K : CochainComplex C ℤ) (n : ℤ) :
    (DerivedCategory.singleFunctor C n).obj (K.homology n) ⟶ DerivedCategory.Q.obj (K.truncGE n) :=
  (DerivedCategory.singleFunctorIsoCompQ C n).hom.app (K.homology n) ≫
    DerivedCategory.Q.map (CochainComplex.singleToLowerTruncation K n)

/-- The single-sheaf comparison is transported by the actual native single/quotient isomorphism. -/
def canonicalDerivedSingleHomologyIso (A : C) (n : ℤ) :
    (H n).obj (RF.obj ((DerivedCategory.singleFunctor C n).obj A)) ≅ F.obj A :=
  (H n).mapIso (RF.mapIso ((DerivedCategory.singleFunctorIsoCompQ C n).app A)) ≪≫
    canonicalBoundedSingleHomologyIso F A n

/-- The original termwise coefficient unit, read at the native derived single object. -/
def canonicalDerivedSingleUnit (A : C) (n : ℤ) :
    F.obj A ⟶ (H n).obj (RF.obj ((DerivedCategory.singleFunctor C n).obj A)) :=
  canonicalBoundedSingleUnit F A n ≫
    ((H n).mapIso (RF.mapIso ((DerivedCategory.singleFunctorIsoCompQ C n).app A))).inv

theorem canonicalDerivedSingleUnit_comp_comparison (A : C) (n : ℤ) :
    canonicalDerivedSingleUnit F A n ≫ (canonicalDerivedSingleHomologyIso F A n).hom = 𝟙 (F.obj A) := by
  simp only [canonicalDerivedSingleUnit, canonicalDerivedSingleHomologyIso, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_assoc, canonicalBoundedSingleUnit_comp_comparison]

/-- The true derived-single-to-truncation map induces the earned first-degree isomorphism. -/
def canonicalDerivedSingleToLowerTruncationHomologyIso (K : CochainComplex C ℤ) (n : ℤ) :
    (H n).obj (RF.obj ((DerivedCategory.singleFunctor C n).obj (K.homology n))) ≅
      (H n).obj (RF.obj (DerivedCategory.Q.obj (K.truncGE n))) :=
  (H n).mapIso (RF.mapIso ((DerivedCategory.singleFunctorIsoCompQ C n).app (K.homology n))) ≪≫
    canonicalSingleToLowerTruncationHomologyIso F K n

theorem canonicalDerivedSingleToLowerTruncationHomologyIso_hom (K : CochainComplex C ℤ) (n : ℤ) :
    (canonicalDerivedSingleToLowerTruncationHomologyIso F K n).hom =
      (H n).map (RF.map (nativeDerivedSingleToLowerTruncation K n)) := by
  simp only [canonicalDerivedSingleToLowerTruncationHomologyIso, nativeDerivedSingleToLowerTruncation,
    Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    canonicalSingleToLowerTruncationHomologyIso_hom]

/-- This is the requested actual vertical formula with source `H^n(K)[-n]`,
the inverse of its true derived image, and the actual single-sheaf coefficient comparison. -/
theorem canonicalBoundedVerticalTruncationMap_native_single_formula
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    canonicalBoundedVerticalTruncationMap F K b n =
      canonicalBoundedTruncationHomologyMap F K n ≫
        (canonicalDerivedSingleToLowerTruncationHomologyIso F K n).inv ≫
          (canonicalDerivedSingleHomologyIso F (K.homology n) n).hom := by
  rw [canonicalBoundedVerticalTruncationMap_single_formula]
  simp only [canonicalDerivedSingleToLowerTruncationHomologyIso, canonicalDerivedSingleHomologyIso,
    Iso.trans_inv, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Functor
