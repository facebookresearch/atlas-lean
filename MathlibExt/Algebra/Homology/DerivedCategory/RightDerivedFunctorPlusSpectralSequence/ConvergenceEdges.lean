/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.EdgeFiltration
public import MathlibExt.Algebra.Homology.SpectralObject.StepClassToPage

/-!
# The actual interval classes and infinity projections

The class maps of the native truncation spectral object lift to the cycles
of the same sequence and commute with its actual successor homology
isomorphisms. They therefore form a cone over the actual inverse page
tower. The stable-page comparison preserves their literal image and
cokernel maps.

For connective inputs the horizontal map to infinity is a finite
composite of the native successor quotients. Its graded normalization
recovers the original horizontal truncation edge. The vertical edge is
the literal zeroth inverse-tower projection after the actual abutment
quotient and the earned infinity comparison. All maps use the same
native right-derived truncation sequence.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits ComposableArrows HomologicalComplex
open CategoryTheory.Abelian.SpectralObject SpectralSequenceDataCore

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The full lower-to-cut interval class maps to the actual native page. -/
def rightDerivedFunctorPlusStepClassToPage
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStep (p + q)
        ((q + 1 : ℤ) : EInt) ⟶
      ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).X (p, q) :=
  (F.rightDerivedFunctorPlusSpectralObject K).stepClassToE (p + q)
      (show ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega)
      (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
      (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega) ≫
    (F.rightDerivedFunctorPlusPageIntervalIso K r hr p q).inv

private def rightDerivedFunctorPlusSuccessorHomologyData
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).sc (p, q)).HomologyData :=
  (F.rightDerivedFunctorPlusSpectralObject K).spectralSequenceHomologyData
    coreE₂Cohomological r (r + 1) rfl hr
    ((ComplexShape.up' (r, 1 - r : ℤ × ℤ)).prev (p, q)) (p, q)
    ((ComplexShape.up' (r, 1 - r : ℤ × ℤ)).next (p, q)) rfl rfl
    ((q - (r + 1) + 2 : ℤ) : EInt) ((q - r + 2 : ℤ) : EInt)
    (q : EInt) ((q + 1 : ℤ) : EInt) ((q + r - 1 : ℤ) : EInt)
    ((q + (r + 1) - 1 : ℤ) : EInt) rfl rfl rfl rfl rfl rfl
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)

private theorem rightDerivedFunctorPlusSuccessorHomologyData_i
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSuccessorHomologyData K r hr p q).left.i =
      (F.rightDerivedFunctorPlusSpectralObject K).mapFourδ₁Toδ₀'
        ((q - (r + 1) + 2 : ℤ) : EInt) ((q - r + 2 : ℤ) : EInt)
        (q : EInt) ((q + 1 : ℤ) : EInt) ((q + r - 1 : ℤ) : EInt)
        (by simp; omega) (by simp; omega) (by simp) (by simp; omega)
        (p + q - 1) (p + q) (p + q + 1) ≫
        (F.rightDerivedFunctorPlusPageIntervalIso K r hr p q).inv := by
  have h := (F.rightDerivedFunctorPlusSpectralObject K).spectralSequenceHomologyData_left_i
    coreE₂Cohomological r (r + 1) rfl hr
    ((ComplexShape.up' (r, 1 - r : ℤ × ℤ)).prev (p, q)) (p, q)
    ((ComplexShape.up' (r, 1 - r : ℤ × ℤ)).next (p, q)) rfl rfl
    ((q - (r + 1) + 2 : ℤ) : EInt) ((q - r + 2 : ℤ) : EInt)
    (q : EInt) ((q + 1 : ℤ) : EInt) ((q + r - 1 : ℤ) : EInt)
    ((q + (r + 1) - 1 : ℤ) : EInt) rfl rfl rfl rfl rfl rfl
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)
  simpa only [rightDerivedFunctorPlusSuccessorHomologyData,
    rightDerivedFunctorPlusPageIntervalIso, HomologicalComplex.homologyIsoSc'_eq_refl,
    Iso.refl_hom, Category.comp_id] using h

private theorem rightDerivedFunctorPlusSuccessorHomologyData_π
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSuccessorHomologyData K r hr p q).left.π =
      (F.rightDerivedFunctorPlusSpectralObject K).mapFourδ₄Toδ₃'
        ((q - (r + 1) + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
        ((q + r - 1 : ℤ) : EInt) ((q + (r + 1) - 1 : ℤ) : EInt)
        (by simp; omega) (by simp) (by simp; omega) (by simp)
        (p + q - 1) (p + q) (p + q + 1) := rfl

private theorem rightDerivedFunctorPlusSequence_iso_eq_successorHomologyData
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralSequence K).iso r (r + 1) (p, q) rfl hr =
      (F.rightDerivedFunctorPlusSuccessorHomologyData K r hr p q).left.homologyIso ≪≫
        (F.rightDerivedFunctorPlusPageIntervalIso K (r + 1) (by omega) p q).symm := by
  have h := (F.rightDerivedFunctorPlusSpectralObject K).spectralSequence_iso
    coreE₂Cohomological r (r + 1) rfl hr
    ((ComplexShape.up' (r, 1 - r : ℤ × ℤ)).prev (p, q)) (p, q)
    ((ComplexShape.up' (r, 1 - r : ℤ × ℤ)).next (p, q)) rfl rfl
    ((q - (r + 1) + 2 : ℤ) : EInt) ((q - r + 2 : ℤ) : EInt)
    (q : EInt) ((q + 1 : ℤ) : EInt) ((q + r - 1 : ℤ) : EInt)
    ((q + (r + 1) - 1 : ℤ) : EInt) rfl rfl rfl rfl rfl rfl
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)
  simpa only [rightDerivedFunctorPlusSuccessorHomologyData,
    rightDerivedFunctorPlusPageIntervalIso, HomologicalComplex.homologyIsoSc'_eq_refl,
    Iso.refl_trans] using h

private theorem rightDerivedFunctorPlusStepClassToPage_successor_i
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralObject K).stepClassToE (p + q)
        (show ((q - (r + 1) + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega)
        (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
        (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega) ≫
        (F.rightDerivedFunctorPlusSuccessorHomologyData K r hr p q).left.i =
      F.rightDerivedFunctorPlusStepClassToPage K r hr p q := by
  rw [rightDerivedFunctorPlusSuccessorHomologyData_i]
  erw [← Category.assoc, stepClassToE_left]
  rfl

private theorem rightDerivedFunctorPlusStepClassToPage_successor_π
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralObject K).stepClassToE (p + q)
        (show ((q - (r + 1) + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega)
        (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
        (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega) ≫
        (F.rightDerivedFunctorPlusSuccessorHomologyData K r hr p q).left.π ≫
        (F.rightDerivedFunctorPlusPageIntervalIso K (r + 1) (by omega) p q).inv =
      F.rightDerivedFunctorPlusStepClassToPage K (r + 1) (by omega) p q := by
  rw [rightDerivedFunctorPlusSuccessorHomologyData_π]
  erw [← Category.assoc, stepClassToE_right]
  rfl

/-- The actual interval class lifts to the native cycles of the same page. -/
def rightDerivedFunctorPlusStepClassToPageCycles
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStep (p + q)
        ((q + 1 : ℤ) : EInt) ⟶
      ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).cycles (p, q) :=
  (F.rightDerivedFunctorPlusSpectralObject K).stepClassToE (p + q)
      (show ((q - (r + 1) + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega)
      (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
      (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega) ≫
    (F.rightDerivedFunctorPlusSuccessorHomologyData K r hr p q).left.cyclesIso.inv

/-- The cycle inclusion recovers the original interval class on the actual page. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPageCycles_i
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    F.rightDerivedFunctorPlusStepClassToPageCycles K r hr p q ≫
        ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).iCycles (p, q) =
      F.rightDerivedFunctorPlusStepClassToPage K r hr p q := by
  dsimp only [rightDerivedFunctorPlusStepClassToPageCycles, HomologicalComplex.iCycles]
  erw [Category.assoc,
    (F.rightDerivedFunctorPlusSuccessorHomologyData K r hr p q).left.cyclesIso_inv_comp_iCycles]
  exact F.rightDerivedFunctorPlusStepClassToPage_successor_i K r hr p q

/-- The native homology projection and successor map recover the next interval class. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPageCycles_homology
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    F.rightDerivedFunctorPlusStepClassToPageCycles K r hr p q ≫
        ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).homologyπ (p, q) ≫
        ((F.rightDerivedFunctorPlusSpectralSequence K).iso r (r + 1) (p, q) rfl hr).hom =
      F.rightDerivedFunctorPlusStepClassToPage K (r + 1) (by omega) p q := by
  dsimp only [rightDerivedFunctorPlusStepClassToPageCycles, HomologicalComplex.homologyπ]
  rw [rightDerivedFunctorPlusSequence_iso_eq_successorHomologyData]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  erw [(F.rightDerivedFunctorPlusSuccessorHomologyData K r hr p q).left.homologyπ_comp_homologyIso_hom_assoc]
  simp only [Iso.inv_hom_id_assoc]
  exact F.rightDerivedFunctorPlusStepClassToPage_successor_π K r hr p q

/-- The actual interval classes commute with the actual inverse-page embedding. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_inverse
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)
    (hin : (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).sc (p, q)).f = 0) :
    F.rightDerivedFunctorPlusStepClassToPage K (r + 1) (by omega) p q ≫
        (F.rightDerivedFunctorPlusSpectralSequence K).inversePageOfIncomingZero
          r (r + 1) (p, q) rfl hr hin =
      F.rightDerivedFunctorPlusStepClassToPage K r hr p q := by
  rw [← F.rightDerivedFunctorPlusStepClassToPageCycles_homology K r hr p q]
  simp only [Category.assoc]
  rw [(F.rightDerivedFunctorPlusSpectralSequence K).homologyπ_iso_inversePageOfIncomingZero]
  exact F.rightDerivedFunctorPlusStepClassToPageCycles_i K r hr p q

/-- The actual forward successor projection when the outgoing differential vanishes. -/
def rightDerivedFunctorPlusForwardPageOfOutgoingZero
    (K : DerivedCategory.Plus C) (r r' : ℤ) (hrr' : r + 1 = r')
    (hr : 2 ≤ r) (p q : ℤ)
    (hout : (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).sc (p, q)).g = 0) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).X (p, q) ⟶
      ((F.rightDerivedFunctorPlusSpectralSequence K).page r' (by omega)).X (p, q) := by
  letI : IsIso (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).iCycles (p, q)) :=
    ShortComplex.isIso_iCycles _ hout
  exact inv (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).iCycles (p, q)) ≫
    ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).homologyπ (p, q) ≫
    ((F.rightDerivedFunctorPlusSpectralSequence K).iso r r' (p, q) hrr' hr).hom

/-- The actual forward projection retains the native cycle-to-homology square. -/
@[reassoc]
theorem rightDerivedFunctorPlusForwardPageOfOutgoingZero_i
    (K : DerivedCategory.Plus C) (r r' : ℤ) (hrr' : r + 1 = r')
    (hr : 2 ≤ r) (p q : ℤ)
    (hout : (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).sc (p, q)).g = 0) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).iCycles (p, q) ≫
        F.rightDerivedFunctorPlusForwardPageOfOutgoingZero K r r' hrr' hr p q hout =
      ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).homologyπ (p, q) ≫
        ((F.rightDerivedFunctorPlusSpectralSequence K).iso r r' (p, q) hrr' hr).hom := by
  letI : IsIso (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).iCycles (p, q)) :=
    ShortComplex.isIso_iCycles _ hout
  dsimp only [rightDerivedFunctorPlusForwardPageOfOutgoingZero]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

/-- Native interval classes commute with the actual forward successor projection. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_forward
    (K : DerivedCategory.Plus C) (r r' : ℤ) (hrr' : r + 1 = r')
    (hr : 2 ≤ r) (p q : ℤ)
    (hout : (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).sc (p, q)).g = 0) :
    F.rightDerivedFunctorPlusStepClassToPage K r hr p q ≫
        F.rightDerivedFunctorPlusForwardPageOfOutgoingZero K r r' hrr' hr p q hout =
      F.rightDerivedFunctorPlusStepClassToPage K r' (by omega) p q := by
  subst r'
  rw [← F.rightDerivedFunctorPlusStepClassToPageCycles_i K r hr p q, Category.assoc,
    F.rightDerivedFunctorPlusForwardPageOfOutgoingZero_i]
  exact F.rightDerivedFunctorPlusStepClassToPageCycles_homology K r hr p q

/-- Changing an equal page index preserves the literal interval class map. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_cast
    (K : DerivedCategory.Plus C) (r r' : ℤ) (h : r = r')
    (hr : 2 ≤ r) (p q : ℤ) :
    F.rightDerivedFunctorPlusStepClassToPage K r hr p q ≫
        ((F.rightDerivedFunctorPlusSpectralSequence K).pageXIsoOfEq (p, q) r r' h hr).hom =
      F.rightDerivedFunctorPlusStepClassToPage K r' (by omega) p q := by
  subst r'
  simp only [CategoryTheory.SpectralSequence.pageXIsoOfEq, eqToIso_refl,
    Iso.refl_hom, Category.comp_id]

/-- The horizontal axis has an actual direct tower of native successor quotients. -/
def rightDerivedFunctorPlusHorizontalPageTower
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) : ℕ ⥤ D :=
  Functor.ofSequence (X := fun k : ℕ =>
    ((F.rightDerivedFunctorPlusSpectralSequence K).page (2 + k) (by omega)).X (n, 0))
    (fun k => F.rightDerivedFunctorPlusForwardPageOfOutgoingZero K
      (2 + k) (2 + (k + 1 : ℕ)) (by omega) (by omega) n 0
      (F.rightDerivedFunctorPlus_outgoing_eq_zero K 0 (2 + k) (by omega) n 0 (by omega)))

/-- Actual horizontal interval classes are natural for those native finite-page quotients. -/
def rightDerivedFunctorPlusHorizontalClassNatTrans
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    (Functor.const ℕ).obj
      ((F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStep n (1 : EInt)) ⟶
        F.rightDerivedFunctorPlusHorizontalPageTower K n :=
  NatTrans.ofSequence
    (fun k => F.rightDerivedFunctorPlusStepClassToPage K (2 + k) (by omega) n 0)
    (fun k => by
      simp only [Functor.const_obj_map, Category.id_comp]
      change F.rightDerivedFunctorPlusStepClassToPage K (2 + (k + 1 : ℕ)) _ n 0 =
        F.rightDerivedFunctorPlusStepClassToPage K (2 + k) _ n 0 ≫
          (F.rightDerivedFunctorPlusHorizontalPageTower K n).map (homOfLE (Nat.le_succ k))
      rw [rightDerivedFunctorPlusHorizontalPageTower, Functor.ofSequence_map_homOfLE_succ]
      exact (F.rightDerivedFunctorPlusStepClassToPage_forward K
        (2 + k) (2 + (k + 1 : ℕ)) (by omega) (by omega) n 0 _).symm)

private theorem rightDerivedFunctorPlusStepClassToPage_inverse_of_eq
    (K : DerivedCategory.Plus C) (r r' : ℤ) (hrr' : r + 1 = r')
    (hr : 2 ≤ r) (p q : ℤ)
    (hin : (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).sc (p, q)).f = 0) :
    F.rightDerivedFunctorPlusStepClassToPage K r' (by omega) p q ≫
        (F.rightDerivedFunctorPlusSpectralSequence K).inversePageOfIncomingZero
          r r' (p, q) hrr' hr hin =
      F.rightDerivedFunctorPlusStepClassToPage K r hr p q := by
  subst r'
  exact F.rightDerivedFunctorPlusStepClassToPage_inverse K r hr p q hin

/-- The actual interval classes form a cone over the actual inverse page tower. -/
def rightDerivedFunctorPlusStepClassCone (K : DerivedCategory.Plus C) (p q : ℤ) :
    Cone (F.rightDerivedFunctorPlusPageTower K p q) where
  pt := (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStep (p + q)
    ((q + 1 : ℤ) : EInt)
  π := NatTrans.ofOpSequence
    (fun k => F.rightDerivedFunctorPlusStepClassToPage K
      (rightDerivedFunctorPlusPageTowerStart p + k) (by
        have h := le_max_left (2 : ℤ) (p + 1)
        dsimp [rightDerivedFunctorPlusPageTowerStart]
        omega) p q)
    (fun k => by
      simp only [Functor.const_obj_map, Category.id_comp]
      change F.rightDerivedFunctorPlusStepClassToPage K
          (rightDerivedFunctorPlusPageTowerStart p + k) _ p q =
        F.rightDerivedFunctorPlusStepClassToPage K
          (rightDerivedFunctorPlusPageTowerStart p + (k + 1 : ℕ)) _ p q ≫
            (F.rightDerivedFunctorPlusPageTower K p q).map (homOfLE (Nat.le_succ k)).op
      rw [rightDerivedFunctorPlusPageTower,
        CategoryTheory.SpectralSequence.inversePageTower_map_succ]
      exact (F.rightDerivedFunctorPlusStepClassToPage_inverse_of_eq K
        (rightDerivedFunctorPlusPageTowerStart p + k)
        (rightDerivedFunctorPlusPageTowerStart p + (k + 1 : ℕ)) (by omega) _ p q
        (F.rightDerivedFunctorPlusPageTower_incoming K p q k)).symm)

/-- The actual interval class maps into the genuine infinity term by the limit lift. -/
def rightDerivedFunctorPlusStepClassToInfinity
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStep (p + q)
        ((q + 1 : ℤ) : EInt) ⟶
      F.rightDerivedFunctorPlusPageInfinity K b p q := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  exact limit.lift (F.rightDerivedFunctorPlusPageTower K p q)
    (F.rightDerivedFunctorPlusStepClassCone K p q)

/-- Every infinity projection is the literal interval class at that page. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToInfinity_π
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) (k : ℕ) :
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
    F.rightDerivedFunctorPlusStepClassToInfinity K b p q ≫
        limit.π (F.rightDerivedFunctorPlusPageTower K p q) (Opposite.op k) =
      F.rightDerivedFunctorPlusStepClassToPage K
        (rightDerivedFunctorPlusPageTowerStart p + k) (by
          have h := le_max_left (2 : ℤ) (p + 1)
          dsimp [rightDerivedFunctorPlusPageTowerStart]
          omega) p q := by
  dsimp only [rightDerivedFunctorPlusStepClassToInfinity]
  rw [limit.lift_π]
  rfl

/-- The genuine infinity map preserves every literal inverse-tower
projection and the corresponding actual native page map. -/
@[reassoc]
theorem rightDerivedFunctorPlusPageInfinityMap_π
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (b : ℤ)
    [K.IsGE b] [L.IsGE b] (p q : ℤ) (k : ℕ) :
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit L b p q
    F.rightDerivedFunctorPlusPageInfinityMap f b p q ≫
        limit.π (F.rightDerivedFunctorPlusPageTower L p q) (Opposite.op k) =
      limit.π (F.rightDerivedFunctorPlusPageTower K p q) (Opposite.op k) ≫
        ((F.rightDerivedFunctorPlusSpectralSequenceMap f).hom
          (rightDerivedFunctorPlusPageTowerStart p + k) (by
            have h₂ : 2 ≤ rightDerivedFunctorPlusPageTowerStart p := le_max_left _ _
            omega)).f (p, q) := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit L b p q
  have h := limMap_π
    ((F.rightDerivedFunctorPlusSpectralSequence K).inversePageTowerMap
      (F.rightDerivedFunctorPlusSpectralSequenceMap f)
      (rightDerivedFunctorPlusPageTowerStart p) (le_max_left _ _) (p, q)
      (F.rightDerivedFunctorPlusPageTower_incoming K p q)
      (F.rightDerivedFunctorPlusPageTower_incoming L p q)) (Opposite.op k)
  simpa only [rightDerivedFunctorPlusPageInfinityMap,
    CategoryTheory.SpectralSequence.inversePageInfinityMap,
    rightDerivedFunctorPlusPageTower,
    CategoryTheory.SpectralSequence.inversePageTowerMap,
    NatTrans.ofOpSequence_app] using h

/-- The finite number of native successor quotients needed on the horizontal axis. -/
def rightDerivedFunctorPlusHorizontalStableIndex (n : ℕ) : ℕ :=
  (rightDerivedFunctorPlusPageTowerStart n - 2).toNat

theorem rightDerivedFunctorPlusHorizontalStableIndex_eq (n : ℕ) :
    2 + (rightDerivedFunctorPlusHorizontalStableIndex n : ℤ) =
      rightDerivedFunctorPlusPageTowerStart n := by
  have h₂ : 2 ≤ rightDerivedFunctorPlusPageTowerStart n := le_max_left _ _
  dsimp only [rightDerivedFunctorPlusHorizontalStableIndex]
  omega

/-- The literal zeroth projection of the horizontal inverse tower is invertible,
because every outgoing differential on that axis is zero. -/
def rightDerivedFunctorPlusHorizontalInfinityIsoPage
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusPageInfinity K 0 n 0 ≅
      ((F.rightDerivedFunctorPlusSpectralSequence K).page
        (rightDerivedFunctorPlusPageTowerStart n + (0 : ℕ)) (by
          have h₂ : 2 ≤ rightDerivedFunctorPlusPageTowerStart n := le_max_left _ _
          omega)).X (n, 0) := by
  have h₂ : 2 ≤ rightDerivedFunctorPlusPageTowerStart n := le_max_left _ _
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K 0 n 0
  exact (F.rightDerivedFunctorPlusSpectralSequence K).inversePageInfinityIsoAt
    (rightDerivedFunctorPlusPageTowerStart n) (le_max_left _ _) (n, 0)
    (F.rightDerivedFunctorPlusPageTower_incoming K n 0) 0
    (fun k _ => F.rightDerivedFunctorPlus_outgoing_eq_zero K 0
      (rightDerivedFunctorPlusPageTowerStart n + k) (by omega) n 0 (by omega))

/-- That stable-stage isomorphism uses the actual limit projection. -/
@[simp]
theorem rightDerivedFunctorPlusHorizontalInfinityIsoPage_hom
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit K 0 n 0
    (F.rightDerivedFunctorPlusHorizontalInfinityIsoPage K n).hom =
      limit.π (F.rightDerivedFunctorPlusPageTower K n 0) (Opposite.op 0) := by
  rfl

/-- The actual horizontal page-two quotient is a finite composite of the
native successor projections, followed by the inverse stable limit projection. -/
def rightDerivedFunctorPlusHorizontalPageTwoToInfinity
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page 2 le_rfl).X (n, 0) ⟶
      F.rightDerivedFunctorPlusPageInfinity K 0 n 0 :=
  (F.rightDerivedFunctorPlusHorizontalPageTower K n).map
      (homOfLE (Nat.zero_le (rightDerivedFunctorPlusHorizontalStableIndex n))) ≫
    ((F.rightDerivedFunctorPlusSpectralSequence K).pageXIsoOfEq (n, 0)
      (2 + (rightDerivedFunctorPlusHorizontalStableIndex n : ℤ))
      (rightDerivedFunctorPlusPageTowerStart n + (0 : ℕ))
      (by simpa only [Nat.cast_zero, add_zero] using
        rightDerivedFunctorPlusHorizontalStableIndex_eq n) (by omega)).hom ≫
    (F.rightDerivedFunctorPlusHorizontalInfinityIsoPage K n).inv

/-- The actual finite-page quotient sends the initial interval class to its
actual limit lift; no page-to-infinity map is supplied as an input. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_horizontal_infinity
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl n 0 ≫
        F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity K n =
      F.rightDerivedFunctorPlusStepClassToInfinity K 0 n 0 := by
  let m := rightDerivedFunctorPlusHorizontalStableIndex n
  have hm : 2 + (m : ℤ) = rightDerivedFunctorPlusPageTowerStart n + (0 : ℕ) := by
    simpa only [Nat.cast_zero, add_zero] using rightDerivedFunctorPlusHorizontalStableIndex_eq n
  have hclasses : F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl n 0 ≫
      (F.rightDerivedFunctorPlusHorizontalPageTower K n).map (homOfLE (Nat.zero_le m)) =
      F.rightDerivedFunctorPlusStepClassToPage K (2 + (m : ℤ)) (by omega) n 0 := by
    have h := (F.rightDerivedFunctorPlusHorizontalClassNatTrans K n).naturality
      (homOfLE (Nat.zero_le m))
    dsimp only [rightDerivedFunctorPlusHorizontalClassNatTrans, NatTrans.ofSequence] at h
    simpa only [Functor.const_obj_map, Category.id_comp] using h.symm
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K 0 n 0
  apply (cancel_mono (F.rightDerivedFunctorPlusHorizontalInfinityIsoPage K n).hom).1
  calc
    _ = (F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl n 0 ≫
          (F.rightDerivedFunctorPlusHorizontalPageTower K n).map (homOfLE (Nat.zero_le m))) ≫
        ((F.rightDerivedFunctorPlusSpectralSequence K).pageXIsoOfEq (n, 0)
          (2 + (m : ℤ)) (rightDerivedFunctorPlusPageTowerStart n + (0 : ℕ))
          hm (by omega)).hom := by
      dsimp only [rightDerivedFunctorPlusHorizontalPageTwoToInfinity]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = F.rightDerivedFunctorPlusStepClassToPage K
          (rightDerivedFunctorPlusPageTowerStart n + (0 : ℕ)) (by
            have h₂ : 2 ≤ rightDerivedFunctorPlusPageTowerStart n := le_max_left _ _
            omega) n 0 := by
      rw [hclasses]
      exact F.rightDerivedFunctorPlusStepClassToPage_cast K (2 + (m : ℤ))
        (rightDerivedFunctorPlusPageTowerStart n + (0 : ℕ)) hm (by omega) n 0
    _ = _ := by
      rw [F.rightDerivedFunctorPlusHorizontalInfinityIsoPage_hom]
      exact (F.rightDerivedFunctorPlusStepClassToInfinity_π K 0 n 0 0).symm

/-- The interval class maps onto the actual cohomology associated graded by
its image factor and the literal cokernel projection. -/
def rightDerivedFunctorPlusStepClassToGraded
    (K : DerivedCategory.Plus C) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStep (p + q)
        ((q + 1 : ℤ) : EInt) ⟶ F.rightDerivedFunctorPlusGraded K (p + q) p := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  have hcut : p + q - p + 1 = q + 1 := by omega
  have hcut' : p + q - (p + 1) + 1 = q := by omega
  simpa [rightDerivedFunctorPlusGraded, rightDerivedFunctorPlusFiltration,
    stableIntervalKernelGraded, hcut, hcut'] using
    (Y.stableIntervalStepToImage (p + q) ((q + 1 : ℤ) : EInt) ≫
      (Y.stableIntervalImageKernelIso (p + q) ((q + 1 : ℤ) : EInt)).hom ≫
      cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone
        (p + q) (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))))

/-- The actual finite-page comparison preserves the literal class image/cokernel factor. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_graded
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b]
    (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)
    (hleft : q - r + 2 ≤ b) (hright : p < r) :
    F.rightDerivedFunctorPlusStepClassToPage K r hr p q ≫
        (F.rightDerivedFunctorPlusPageGradedIso K b r hr p q hleft hright).hom =
      F.rightDerivedFunctorPlusStepClassToGraded K p q := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  have h := Y.stepClassToE_kernelGraded (p + q)
    (show ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega)
    (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
    (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega)
    (F.isZero_rightDerivedFunctorPlus_lowerInterval K b (p + q + 1) (q - r + 2) hleft)
    (F.isZero_rightDerivedFunctorPlus_upperInterval K (p + q - 1) (q + r - 1) (by omega))
  have hcut : p + q - p + 1 = q + 1 := by omega
  have hcut' : p + q - (p + 1) + 1 = q := by omega
  simpa [rightDerivedFunctorPlusStepClassToPage, rightDerivedFunctorPlusPageGradedIso,
    rightDerivedFunctorPlusStepClassToGraded, rightDerivedFunctorPlusGraded,
    rightDerivedFunctorPlusFiltration, stableIntervalKernelGraded, Y,
    hcut, hcut', Category.assoc] using h

/-- The actual infinity comparison is normalized by the literal interval class
image and cokernel factor, through its actual stable-stage projection. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToInfinity_graded
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) :
    F.rightDerivedFunctorPlusStepClassToInfinity K b p q ≫
        (F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q).hom =
      F.rightDerivedFunctorPlusStepClassToGraded K p q := by
  let a := rightDerivedFunctorPlusPageTowerStart p
  let N := rightDerivedFunctorPlusPageTowerStableOffset b p q
  have ha : 2 ≤ a := le_max_left _ _
  have hp : p + 1 ≤ a := le_max_right _ _
  have hR : q - b + 2 ≤ a + N := by
    dsimp [a, N, rightDerivedFunctorPlusPageTowerStableOffset]
    omega
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  dsimp only [rightDerivedFunctorPlusPageInfinityGradedIso]
  simp only [Iso.trans_hom, Category.assoc,
    CategoryTheory.SpectralSequence.inversePageInfinityIsoAt_hom]
  rw [← Category.assoc, F.rightDerivedFunctorPlusStepClassToInfinity_π K b p q N]
  exact F.rightDerivedFunctorPlusStepClassToPage_graded K b (a + N) (by omega)
    p q (by omega) (by omega)

instance rightDerivedFunctorPlusStepClassToGraded_epi
    (K : DerivedCategory.Plus C) (p q : ℤ) :
    Epi (F.rightDerivedFunctorPlusStepClassToGraded K p q) := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  have hcut : p + q - p + 1 = q + 1 := by omega
  have hcut' : p + q - (p + 1) + 1 = q := by omega
  simpa [rightDerivedFunctorPlusStepClassToGraded, rightDerivedFunctorPlusGraded,
    rightDerivedFunctorPlusFiltration, stableIntervalKernelGraded, Y, hcut, hcut'] using
    (show Epi (Y.stableIntervalStepToImage (p + q) ((q + 1 : ℤ) : EInt) ≫
      (Y.stableIntervalImageKernelIso (p + q) ((q + 1 : ℤ) : EInt)).hom ≫
      cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone
        (p + q) (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)))) from by
      dsimp [stableIntervalStepToImage]
      infer_instance)

/-- Under the earned bounded convergence comparison, the actual class-to-infinity map is epic. -/
instance rightDerivedFunctorPlusStepClassToInfinity_epi
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) :
    Epi (F.rightDerivedFunctorPlusStepClassToInfinity K b p q) := by
  let e := F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q
  haveI : Epi (F.rightDerivedFunctorPlusStepClassToInfinity K b p q ≫ e.hom) := by
    rw [F.rightDerivedFunctorPlusStepClassToInfinity_graded]
    infer_instance
  haveI : Epi ((F.rightDerivedFunctorPlusStepClassToInfinity K b p q ≫ e.hom) ≫ e.inv) :=
    inferInstance
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    (inferInstance : Epi ((F.rightDerivedFunctorPlusStepClassToInfinity K b p q ≫ e.hom) ≫ e.inv))

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The initial class is the original lower-interval restriction to the
length-one truncation, through the actual native page-two presentation. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_two_hom
    (K : DerivedCategory.Plus C) (p q : ℤ) :
    F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl p q ≫
        (F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso K p q).hom =
      ((F.rightDerivedFunctorPlusSpectralObject K).H (p + q)).map
        (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : EInt) ≤ (q : EInt)))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt))) (by subsingleton)) := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  rw [rightDerivedFunctorPlusSpectralSequenceE2IntervalIso,
    Y.spectralSequenceFirstPageXIso_hom coreE₂Cohomological (p, q) q (q + 1)
      rfl rfl (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)]
  have h₀ : q - (2 : ℤ) + 2 = q := by omega
  have h₃ : q + (2 : ℤ) - 1 = q + 1 := by omega
  simpa [rightDerivedFunctorPlusStepClassToPage, rightDerivedFunctorPlusPageIntervalIso,
    h₀, h₃, Y, Category.assoc] using
    Y.stepClassToE_identity_hom (p + q)
      (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)

/-- The same initial class is RF applied to the actual lower-truncation
projection on the actual upper-truncated object. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_two_hom_rf
    (K : DerivedCategory.Plus C) (p q : ℤ) :
    F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl p q ≫
        (F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso K p q).hom =
      (DerivedCategory.Plus.homologyFunctor D (p + q)).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncGEπ q).app
            ((DerivedCategory.Plus.TStructure.t.truncLT (q + 1)).obj K))) := by
  rw [F.rightDerivedFunctorPlusStepClassToPage_two_hom]
  change (DerivedCategory.Plus.homologyFunctor D (p + q)).map
    (F.rightDerivedFunctorPlus.map
      ((DerivedCategory.Plus.TStructure.t.truncGEπ q).app
        ((DerivedCategory.Plus.TStructure.t.truncLT (q + 1)).obj K))) = _
  rfl

/-- The initial horizontal interval class uses exactly the same singleton
and ordinary-derived normalization as the existing horizontal truncation edge. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_horizontal
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl n 0 ≫
        (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).hom =
      (F.rightDerivedFunctorPlusHorizontalStepIso n K).inv := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let π := (t.truncGEπ 0).app ((t.truncLT 1).obj K)
  let s := (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor 0).app K
  let e := (F.rightDerivedFunctorPlusSingleIso n).app
    ((DerivedCategory.Plus.homologyFunctor C 0).obj K)
  have hfirst : F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl n 0 ≫
      (Y.fiveTermHorizontalPageIso n).hom = P.map π := by
    exact F.rightDerivedFunctorPlusStepClassToPage_two_hom_rf K n 0
  rw [F.rightDerivedFunctorPlusSpectralSequenceE2Iso_horizontal K n]
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, hfirst]
  change P.map π ≫ P.map s.hom ≫ e.hom = P.map (π ≫ s.hom) ≫ e.hom
  rw [P.map_comp, Category.assoc]

instance rightDerivedFunctorPlusStepClassToPage_horizontal_isIso
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    IsIso (F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl n 0) := by
  have h := congrArg
    (fun f => f ≫ (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).inv)
    (F.rightDerivedFunctorPlusStepClassToPage_horizontal K n)
  have h' : F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl n 0 =
      (F.rightDerivedFunctorPlusHorizontalStepIso n K).inv ≫
        (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  rw [h']
  infer_instance

instance rightDerivedFunctorPlusHorizontalPageTwoToInfinity_epi
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    Epi (F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity K n) :=
  epi_of_epi_fac (F.rightDerivedFunctorPlusStepClassToPage_horizontal_infinity K n)

/-- The original horizontal interval step maps into the actual restriction
kernel by its image factor and the native image-to-kernel isomorphism. -/
def rightDerivedFunctorPlusHorizontalStepToFiltration
    (K : DerivedCategory.Plus C) (n : ℕ) :
    (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStep n (1 : EInt) ⟶
      (F.rightDerivedFunctorPlusFiltration K n n : D) := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  simpa only [rightDerivedFunctorPlusFiltration, sub_self, zero_add] using
    (Y.stableIntervalStepToImage n (1 : EInt) ≫
      (Y.stableIntervalImageKernelIso n (1 : EInt)).hom)

/-- The horizontal step factor retains the literal original abutment inclusion. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalStepToFiltration_arrow
    (K : DerivedCategory.Plus C) (n : ℕ) :
    F.rightDerivedFunctorPlusHorizontalStepToFiltration K n ≫
        (F.rightDerivedFunctorPlusFiltration K n n).arrow =
      (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStepToAbutment n (1 : EInt) := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  have h : Y.stableIntervalStepToImage n (1 : EInt) ≫
      (Y.stableIntervalImageKernelIso n (1 : EInt)).hom ≫
        (Y.stableIntervalKernelFiltration n (1 : EInt)).arrow =
      Y.stableIntervalStepToAbutment n (1 : EInt) := by
    rw [Category.assoc, Y.stableIntervalImageKernelIso_hom_arrow]
    exact Limits.image.fac _
  simpa only [rightDerivedFunctorPlusHorizontalStepToFiltration,
    rightDerivedFunctorPlusFiltration, sub_self, zero_add] using h

/-- The literal graded cokernel projection of that step factor is the
same interval class-to-graded map used by the convergence comparison. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalStepToFiltration_graded
    (K : DerivedCategory.Plus C) (n : ℕ) :
    F.rightDerivedFunctorPlusHorizontalStepToFiltration K n ≫
        cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
          (show (n : ℤ) ≤ (n : ℤ) + 1 by omega))) =
      F.rightDerivedFunctorPlusStepClassToGraded K n 0 := by
  have hcut : (n : ℤ) - ((n : ℤ) + 1) + 1 = 0 := by omega
  simp [rightDerivedFunctorPlusHorizontalStepToFiltration,
    rightDerivedFunctorPlusStepClassToGraded, rightDerivedFunctorPlusGraded,
    rightDerivedFunctorPlusFiltration, stableIntervalKernelGraded, hcut, Category.assoc]

/-- The existing ordinary horizontal image factor is the same native step
factor, under its earned singleton source isomorphism. -/
theorem rightDerivedFunctorPlusHorizontalToFiltration_eq_stepFactor
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusHorizontalToFiltration n K =
      (F.rightDerivedFunctorPlusHorizontalStepIso n K).hom ≫
        F.rightDerivedFunctorPlusHorizontalStepToFiltration K n := by
  apply (cancel_mono (F.rightDerivedFunctorPlusFiltration K n n).arrow).1
  rw [F.rightDerivedFunctorPlusHorizontalToFiltration_arrow, Category.assoc,
    F.rightDerivedFunctorPlusHorizontalStepToFiltration_arrow]
  exact F.rightDerivedFunctorPlusHorizontalEdge_eq_step n K

/-- The actual page-two-to-infinity quotient is the literal horizontal
image/cokernel factor after the earned convergence and E₂ identifications. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalPageTwoToInfinity_graded
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity K n ≫
        (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 n 0).hom =
      (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).hom ≫
        F.rightDerivedFunctorPlusHorizontalToFiltration n K ≫
          cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
            (show (n : ℤ) ≤ (n : ℤ) + 1 by omega))) := by
  apply (cancel_epi (F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl n 0)).1
  calc
    _ = F.rightDerivedFunctorPlusStepClassToInfinity K 0 n 0 ≫
          (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 n 0).hom := by
      rw [← Category.assoc, F.rightDerivedFunctorPlusStepClassToPage_horizontal_infinity K n]
    _ = F.rightDerivedFunctorPlusStepClassToGraded K n 0 :=
      F.rightDerivedFunctorPlusStepClassToInfinity_graded K 0 n 0
    _ = F.rightDerivedFunctorPlusHorizontalStepToFiltration K n ≫
        cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
          (show (n : ℤ) ≤ (n : ℤ) + 1 by omega))) :=
      (F.rightDerivedFunctorPlusHorizontalStepToFiltration_graded K n).symm
    _ = (F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl n 0 ≫
          (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).hom) ≫
        F.rightDerivedFunctorPlusHorizontalToFiltration n K ≫
          cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
            (show (n : ℤ) ≤ (n : ℤ) + 1 by omega))) := by
      rw [F.rightDerivedFunctorPlusStepClassToPage_horizontal K n,
        F.rightDerivedFunctorPlusHorizontalToFiltration_eq_stepFactor K n]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by simp only [Category.assoc]

/-- The original horizontal truncation edge factors through the actual
native page-two quotient and the actual infinity graded inclusion. -/
theorem rightDerivedFunctorPlusHorizontalEdge_eq_infinityFactor
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusHorizontalEdge n K =
      (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).inv ≫
        F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity K n ≫
          (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 n 0).hom ≫
            F.rightDerivedFunctorPlusHorizontalGradedToTotal n K := by
  rw [F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity_graded_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact F.rightDerivedFunctorPlusHorizontalEdge_eq_gradedFactor n K

/-- The actual horizontal finite-page quotient is natural for the same
native page map and the genuine inverse-limit map. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalPageTwoToInfinity_naturality
    {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) (n : ℕ) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (n, 0) ≫
        F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity L n =
      F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity K n ≫
        F.rightDerivedFunctorPlusPageInfinityMap f 0 n 0 := by
  apply (cancel_mono (F.rightDerivedFunctorPlusPageInfinityGradedIso L 0 n 0).hom).1
  simp only [Category.assoc]
  rw [F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity_graded L n,
    F.rightDerivedFunctorPlusPageInfinityGradedIso_naturality f 0 n 0,
    F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity_graded_assoc K n,
    F.rightDerivedFunctorPlusSpectralSequenceE2Iso_naturality_assoc f n 0,
    F.rightDerivedFunctorPlusHorizontalToFiltration_naturality_assoc n f,
    ← F.rightDerivedFunctorPlusGradedMap_π f n n]
  simp only [Category.assoc]

/-- On a connective input, the actual interval class on the vertical axis
is the actual native vertical edge after the actual step-to-abutment map. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_vertical
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl 0 n =
      (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStepToAbutment n
        (((n : ℤ) + 1) : EInt) ≫
        (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).inv ≫
          (F.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalEdge n := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  apply (cancel_mono (Y.cohomologicalVerticalPageIso n).hom).1
  apply (cancel_mono (Y.cohomologicalTailIso n).hom).1
  have hpage : (Y.cohomologicalVerticalPageIso n).hom =
      (F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso K 0 n).hom := rfl
  simp only [Category.assoc, cohomologicalVerticalEdge, Iso.inv_hom_id_assoc]
  rw [hpage, F.rightDerivedFunctorPlusStepClassToPage_two_hom_rf K 0 n,
    F.rightDerivedFunctorPlusSpectralSequenceTailIso_hom K n,
    F.rightDerivedFunctorPlusSpectralSequence_restriction_comp_projection K n,
    F.rightDerivedFunctorPlusSpectralObject_stepToAbutment K n ((n : ℤ) + 1)]
  change P.map ((t.truncGEπ (n : ℤ)).app ((t.truncLT ((n : ℤ) + 1)).obj K)) ≫
      P.map ((t.truncGE (n : ℤ)).map ((t.truncLTι ((n : ℤ) + 1)).app K)) =
    P.map ((t.truncLTι ((n : ℤ) + 1)).app K) ≫ P.map ((t.truncGEπ (n : ℤ)).app K)
  rw [← P.map_comp, ← P.map_comp]
  apply P.congr_map
  simpa using ((t.truncGEπ (n : ℤ)).naturality
    ((t.truncLTι ((n : ℤ) + 1)).app K)).symm

/-- On the vertical axis, the class-to-graded map is the original actual
abutment map followed by the literal quotient by `F¹`. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToGraded_vertical
    (K : DerivedCategory.Plus C) (n : ℤ) :
    F.rightDerivedFunctorPlusStepClassToGraded K 0 n =
      (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStepToAbutment n
        ((n + 1 : ℤ) : EInt) ≫ F.rightDerivedFunctorPlusVerticalTotalToGraded n K := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  have hfactor : Y.stableIntervalStepToImage n ((n + 1 : ℤ) : EInt) ≫
      (Y.stableIntervalImageKernelIso n ((n + 1 : ℤ) : EInt)).hom =
      Y.stableIntervalStepToAbutment n ((n + 1 : ℤ) : EInt) ≫
        inv (F.rightDerivedFunctorPlusFiltration K n 0).arrow := by
    apply (cancel_mono (F.rightDerivedFunctorPlusFiltration K n 0).arrow).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    erw [Category.assoc, Y.stableIntervalImageKernelIso_hom_arrow]
    exact Limits.image.fac _
  simpa [rightDerivedFunctorPlusStepClassToGraded,
    rightDerivedFunctorPlusVerticalTotalToGraded, rightDerivedFunctorPlusGraded,
    rightDerivedFunctorPlusFiltration, stableIntervalKernelGraded, Y,
    Category.assoc] using congrArg
      (fun h => h ≫ cokernel.π (Subobject.ofLE _ _
        (F.rightDerivedFunctorPlusFiltration_antitone K n (show (0 : ℤ) ≤ 1 by omega)))) hfactor

section LeftExactVertical

variable [PreservesFiniteLimits F]

/-- The literal infinity projection on the vertical axis is the actual
graded edge factor transported by the earned infinity comparison. -/
theorem rightDerivedFunctorPlusVerticalGradedToPageTwo_eq_infinityProjection
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit K 0 0 n
    (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 0 n).hom ≫
        F.rightDerivedFunctorPlusVerticalGradedToPageTwo n K =
      limit.π (F.rightDerivedFunctorPlusPageTower K 0 n) (Opposite.op 0) := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K 0 0 n
  apply (cancel_epi (F.rightDerivedFunctorPlusStepClassToInfinity K 0 0 n)).1
  rw [← Category.assoc, F.rightDerivedFunctorPlusStepClassToInfinity_graded,
    F.rightDerivedFunctorPlusStepClassToGraded_vertical]
  rw [Category.assoc, ← F.rightDerivedFunctorPlusSpectralSequenceVerticalEdge_eq_gradedFactor]
  rw [← F.rightDerivedFunctorPlusStepClassToPage_vertical]
  simpa [rightDerivedFunctorPlusPageTowerStart] using
    (F.rightDerivedFunctorPlusStepClassToInfinity_π K 0 0 n 0).symm

/-- The native vertical edge is the literal infinity projection after
the actual abutment quotient and the earned infinity comparison. -/
theorem rightDerivedFunctorPlusSpectralSequenceVerticalEdge_eq_infinityFactor
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit K 0 0 n
    (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).inv ≫
        (F.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalEdge n =
      F.rightDerivedFunctorPlusVerticalTotalToGraded n K ≫
        (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 0 n).inv ≫
          limit.π (F.rightDerivedFunctorPlusPageTower K 0 n) (Opposite.op 0) := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K 0 0 n
  rw [← F.rightDerivedFunctorPlusVerticalGradedToPageTwo_eq_infinityProjection K n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact F.rightDerivedFunctorPlusSpectralSequenceVerticalEdge_eq_gradedFactor n K

/-- The original unit-normalized vertical truncation edge uses that same
literal infinity projection, followed by its earned degree-zero axis iso. -/
theorem rightDerivedFunctorPlusVerticalEdge_eq_infinityFactor
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit K 0 0 n
    F.rightDerivedFunctorPlusVerticalEdge n K =
      F.rightDerivedFunctorPlusVerticalTotalToGraded n K ≫
        (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 0 n).inv ≫
          limit.π (F.rightDerivedFunctorPlusPageTower K 0 n) (Opposite.op 0) ≫
            (F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso K n).hom := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K 0 0 n
  rw [← F.rightDerivedFunctorPlusVerticalGradedToPageTwo_eq_infinityProjection K n]
  simp only [rightDerivedFunctorPlusVerticalGradedToPageTwo,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact F.rightDerivedFunctorPlusVerticalEdge_eq_gradedFactor n K

end LeftExactVertical

end CategoryTheory.Functor
