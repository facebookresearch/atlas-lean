/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleQuotientCoefficientObstruction
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
meta import Lean.Elab.Tactic.Omega

/-!
# Exact target comparisons for decreasing near-cycle diagrams

An additive exact functor is applied to the original cochain diagram. Native
finite cokernel comparisons identify the degree quotients and the cochain
quotients. The original differential test then gives a native kernel map of
near cycles, with its original inclusion as characteristic equation.

These finite comparisons preserve arbitrary diagram coefficients and both
cutoff and offset transitions. Countable-product preservation is not involved
in these constructions or their finite comparison isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex.DecreasingDiagram

universe uC vC uD vD

namespace CochainComplex.DecreasingDiagram.ExactTarget

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The original integer diagram is mapped by the native cochain functor. -/
abbrev mappedDiagram : ℤᵒᵖ ⥤ CochainComplex D ℤ :=
  F ⋙ H.mapHomologicalComplex (.up ℤ)

/-- The original later-piece degree quotient has the native finite cokernel comparison. -/
def degreeQuotientIso (p : ℤ) (r : ℕ) (n : ℤ) :
    H.obj (quotient F p r n) ≅ quotient (mappedDiagram H F) p r n :=
  PreservesCokernel.iso H ((inclusion F p (p + (r : ℤ)) (by omega)).f n)

/-- The degree comparison retains the original quotient projection. -/
@[reassoc]
theorem degreeQuotientIso_π (p : ℤ) (r : ℕ) (n : ℤ) :
    H.map (cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f n)) ≫
        (degreeQuotientIso H F p r n).hom =
      cokernel.π ((inclusion (mappedDiagram H F) p (p + (r : ℤ)) (by omega)).f n) :=
  PreservesCokernel.π_iso_hom H _

/-- The differential test is mapped before passing through the actual finite quotient. -/
@[reassoc]
theorem nearCycleTest_comparison (p : ℤ) (r : ℕ) (n : ℤ) :
    H.map (nearCycleTest F p r n) ≫ (degreeQuotientIso H F p r (n + 1)).hom =
      nearCycleTest (mappedDiagram H F) p r n := by
  change H.map ((F.obj (op p)).d n (n + 1) ≫
      cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1))) ≫
      (PreservesCokernel.iso H
        ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1))).hom =
    H.map ((F.obj (op p)).d n (n + 1)) ≫
      cokernel.π (H.map ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)))
  rw [H.map_comp, Category.assoc, PreservesCokernel.π_iso_hom]

/-- The original differential-test square induces the native near-cycle kernel comparison. -/
def nearCycleMap (p : ℤ) (r : ℕ) (n : ℤ) :
    H.obj (nearCycles F p r n) ⟶ nearCycles (mappedDiagram H F) p r n :=
  kernelComparison (nearCycleTest F p r n) H ≫
    kernel.map (H.map (nearCycleTest F p r n))
      (nearCycleTest (mappedDiagram H F) p r n) (𝟙 _)
      (degreeQuotientIso H F p r (n + 1)).hom
      (by simpa only [Category.id_comp] using nearCycleTest_comparison H F p r n)

/-- The finite near-cycle comparison is an isomorphism by exactness. -/
instance nearCycleMap_isIso (p : ℤ) (r : ℕ) (n : ℤ) :
    IsIso (nearCycleMap H F p r n) := by
  dsimp only [nearCycleMap]
  infer_instance

/-- The near-cycle comparison is the actual native finite kernel isomorphism. -/
def nearCycleIso (p : ℤ) (r : ℕ) (n : ℤ) :
    H.obj (nearCycles F p r n) ≅ nearCycles (mappedDiagram H F) p r n :=
  asIso (nearCycleMap H F p r n)

/-- The actual original near-cycle inclusion characterizes the comparison. -/
@[reassoc]
theorem nearCycleMap_ι (p : ℤ) (r : ℕ) (n : ℤ) :
    nearCycleMap H F p r n ≫ ι (mappedDiagram H F) p r n = H.map (ι F p r n) := by
  simp only [nearCycleMap, ι, Category.assoc, kernel.map, kernel.lift_ι,
    Category.comp_id, kernelComparison_comp_ι]

/-- Inverse transport retains the same original inclusion. -/
@[reassoc]
theorem nearCycleIso_inv_ι (p : ℤ) (r : ℕ) (n : ℤ) :
    (nearCycleIso H F p r n).inv ≫ H.map (ι F p r n) =
      ι (mappedDiagram H F) p r n := by
  rw [← nearCycleMap_ι H F p r n, ← Category.assoc]
  change ((nearCycleIso H F p r n).inv ≫ (nearCycleIso H F p r n).hom) ≫ _ = _
  rw [Iso.inv_hom_id, Category.id_comp]

/-- Native cochain cokernel preservation gives the original finite interval comparison. -/
def quotientComplexIso (p : ℤ) (r : ℕ) :
    (H.mapHomologicalComplex (.up ℤ)).obj (QuotientModel.complex F p r) ≅
      QuotientModel.complex (mappedDiagram H F) p r :=
  PreservesCokernel.iso (H.mapHomologicalComplex (.up ℤ))
    (inclusion F p (p + (r : ℤ)) (by omega))

/-- The cochain comparison retains the original natural quotient projection. -/
@[reassoc]
theorem quotientComplexIso_π (p : ℤ) (r : ℕ) :
    (H.mapHomologicalComplex (.up ℤ)).map (QuotientModel.projection F p r) ≫
        (quotientComplexIso H F p r).hom =
      QuotientModel.projection (mappedDiagram H F) p r :=
  PreservesCokernel.π_iso_hom (H.mapHomologicalComplex (.up ℤ)) _

variable {F} {G : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- Arbitrary original diagram coefficients are mapped by native whiskering. -/
abbrev mappedCoefficient (τ : F ⟶ G) : mappedDiagram H F ⟶ mappedDiagram H G :=
  Functor.whiskerRight τ (H.mapHomologicalComplex (.up ℤ))

/-- Exact target transport preserves arbitrary original near-cycle coefficients. -/
@[reassoc]
theorem nearCycleMap_coefficient (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    H.map (coefficientMap τ p r n) ≫ nearCycleMap H G p r n =
      nearCycleMap H F p r n ≫ coefficientMap (mappedCoefficient H τ) p r n := by
  apply (cancel_mono (ι (mappedDiagram H G) p r n)).1
  simp only [Category.assoc, nearCycleMap_ι, nearCycleMap_ι_assoc,
    coefficientMap_ι, coefficientMap_ι_assoc]
  change H.map (coefficientMap τ p r n) ≫ H.map (ι G p r n) =
    H.map (ι F p r n) ≫ H.map ((τ.app (op p)).f n)
  rw [← H.map_comp, coefficientMap_ι, H.map_comp]

/-- Both physical cutoffs and natural offsets keep the original finite comparison. -/
@[reassoc]
theorem nearCycleMap_transition (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    H.map (map F p q r s hpq hcut n) ≫ nearCycleMap H F p r n =
      nearCycleMap H F q s n ≫ map (mappedDiagram H F) p q r s hpq hcut n := by
  apply (cancel_mono (ι (mappedDiagram H F) p r n)).1
  simp only [Category.assoc, nearCycleMap_ι, nearCycleMap_ι_assoc, map_ι, map_ι_assoc]
  change H.map (map F p q r s hpq hcut n) ≫ H.map (ι F p r n) =
    H.map (ι F q s n) ≫ H.map ((inclusion F p q hpq).f n)
  rw [← H.map_comp, map_ι, H.map_comp]

/-- The actual cochain quotient comparison preserves every original coefficient map. -/
@[reassoc]
theorem quotientComplexIso_coefficient (τ : F ⟶ G) (p : ℤ) (r : ℕ) :
    (H.mapHomologicalComplex (.up ℤ)).map
        (AdjacentQuotient.quotientComplexMap τ p r) ≫ (quotientComplexIso H G p r).hom =
      (quotientComplexIso H F p r).hom ≫
        AdjacentQuotient.quotientComplexMap (mappedCoefficient H τ) p r := by
  apply (cancel_epi ((H.mapHomologicalComplex (.up ℤ)).map
    (QuotientModel.projection F p r))).1
  simp only [← Functor.map_comp, Category.assoc, quotientComplexIso_π,
    quotientComplexIso_π_assoc, AdjacentQuotient.projection_quotientComplexMap,
    Functor.map_comp] <;> rfl

variable (F)

/-- Finite near-cycle comparisons form a map of the same original inverse towers. -/
def towerMap (p n : ℤ) : tower F p n ⋙ H ⟶ tower (mappedDiagram H F) p n where
  app r := nearCycleMap H F p r.unop n
  naturality i j f := by
    simpa only [Functor.comp_map, tower] using
      nearCycleMap_transition H (F := F) p p j.unop i.unop le_rfl
        (by have h := leOfHom f.unop; omega) n

/-- The positive-offset towers retain the same finite near-cycle components. -/
def successorTowerMap (p n : ℤ) :
    sequentialSuccessorTower (tower F p n) ⋙ H ⟶
      sequentialSuccessorTower (tower (mappedDiagram H F) p n) where
  app r := nearCycleMap H F p (r.unop + 1) n
  naturality i j f := by
    simpa only [Functor.comp_map, sequentialSuccessorTower, tower] using
      nearCycleMap_transition H (F := F) p p (j.unop + 1) (i.unop + 1) le_rfl
        (by have h := leOfHom f.unop; omega) n

/-- The tower comparison is an objectwise finite isomorphism; no product is exchanged. -/
def towerIso (p n : ℤ) : tower F p n ⋙ H ≅ tower (mappedDiagram H F) p n :=
  NatIso.ofComponents (fun r => nearCycleIso H F p r.unop n) (by
    intro i j f
    exact (towerMap H F p n).naturality f)

/-- Its forward natural transformation is the original finite tower map. -/
@[simp]
theorem towerIso_hom (p n : ℤ) : (towerIso H F p n).hom = towerMap H F p n := by
  apply NatTrans.ext
  funext r
  rfl

/-- The positive-offset tower comparison is also objectwise finite. -/
def successorTowerIso (p n : ℤ) :
    sequentialSuccessorTower (tower F p n) ⋙ H ≅
      sequentialSuccessorTower (tower (mappedDiagram H F) p n) :=
  NatIso.ofComponents (fun r => nearCycleIso H F p (r.unop + 1) n) (by
    intro i j f
    exact (successorTowerMap H F p n).naturality f)

/-- The positive-offset isomorphism retains the original natural transformation. -/
@[simp]
theorem successorTowerIso_hom (p n : ℤ) :
    (successorTowerIso H F p n).hom = successorTowerMap H F p n := by
  apply NatTrans.ext
  funext r
  rfl

instance towerMap_isIso (p n : ℤ) : IsIso (towerMap H F p n) := by
  rw [← towerIso_hom]
  infer_instance

instance successorTowerMap_isIso (p n : ℤ) : IsIso (successorTowerMap H F p n) := by
  rw [← successorTowerIso_hom]
  infer_instance

/-- The actual adjacent map commutes with exact target transport. -/
@[reassoc]
theorem towerMap_adjacent (p n : ℤ) :
    Functor.whiskerRight (towerAdjacentMap F p n) H ≫ successorTowerMap H F p n =
      towerMap H F (p + 1) n ≫ towerAdjacentMap (mappedDiagram H F) p n := by
  apply NatTrans.ext
  funext r
  change H.map (adjacentStep F p r.unop n) ≫ nearCycleMap H F p (r.unop + 1) n =
    nearCycleMap H F (p + 1) r.unop n ≫ adjacentStep (mappedDiagram H F) p r.unop n
  exact nearCycleMap_transition H (F := F) p (p + 1) (r.unop + 1) r.unop
    (by omega) (by omega) n

variable {F} {G : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- Exact tower transport preserves the original diagram coefficient transformation. -/
@[reassoc]
theorem towerMap_coefficient (τ : F ⟶ G) (p n : ℤ) :
    Functor.whiskerRight (towerCoefficientMap τ p n) H ≫ towerMap H G p n =
      towerMap H F p n ≫ towerCoefficientMap (mappedCoefficient H τ) p n := by
  apply NatTrans.ext
  funext r
  exact nearCycleMap_coefficient H τ p r.unop n

/-- Positive-offset tower transport preserves the same original coefficients. -/
@[reassoc]
theorem successorTowerMap_coefficient (τ : F ⟶ G) (p n : ℤ) :
    Functor.whiskerRight (sequentialSuccessorMap (towerCoefficientMap τ p n)) H ≫
        successorTowerMap H G p n =
      successorTowerMap H F p n ≫
        sequentialSuccessorMap (towerCoefficientMap (mappedCoefficient H τ) p n) := by
  apply NatTrans.ext
  funext r
  exact nearCycleMap_coefficient H τ p (r.unop + 1) n

end CochainComplex.DecreasingDiagram.ExactTarget
