/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleAdjacentKernel
public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleAdjacentTower
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
meta import Lean.Elab.Tactic.Omega

/-!
# Adjacent-quotient readers of an arbitrary decreasing cochain diagram

Let `F` be a decreasing integer diagram of cochain complexes in an abelian
category. Its original adjacent near-cycle map has a native cokernel in the
category of inverse sequences. This quotient sequence maps naturally to the
cohomology of the adjacent cochain quotient `F(p)/F(p+1)`.

The reader is the native cokernel descent of the original near-cycle homology
map. Its projection formula holds at every offset. Arbitrary natural
transformations of the original cochain diagrams preserve the reader, through
the native interval-quotient maps and cohomology maps. No products, inverse
limits, monicity of coefficient maps, or completeness condition is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CochainComplex.DecreasingDiagram.AdjacentQuotient

variable {C : Type u} [Category.{v} C] [Abelian C]
    (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The original positive-offset near-cycles map naturally to adjacent quotient cohomology. -/
def homologyTowerMap (p n : ℤ) :
    sequentialSuccessorTower (tower F p n) ⟶
      (Functor.const ℕᵒᵖ).obj (QuotientModel.complex F p 1).homology n where
  app r := AdjacentProjection.homologyProjection F p (r.unop + 1) n (by omega)
  naturality i j f := by
    have hij : j.unop + 1 ≤ i.unop + 1 := by
      have h := leOfHom f.unop
      omega
    simpa only [sequentialSuccessorTower, tower, Functor.const_obj_map,
      Category.comp_id] using AdjacentProjection.homologyProjection_transition F p
        (j.unop + 1) (i.unop + 1) n (by omega) (by omega) hij

/-- The actual adjacent tower map is killed by its original homology reader. -/
theorem adjacentMap_homologyTowerMap_zero (p n : ℤ) :
    towerAdjacentMap F p n ≫ homologyTowerMap F p n = 0 := by
  ext r
  change adjacentStep F p r.unop n ≫
    AdjacentProjection.homologyProjection F p (r.unop + 1) n (by omega) = 0
  simp only [AdjacentProjection.homologyProjection, ← Category.assoc,
    AdjacentProjection.adjacentStep_cyclesMap_eq_zero, zero_comp]

/-- The reader of the native adjacent cokernel sequence retains the original homology map. -/
def homologyReader (p n : ℤ) :
    cokernel (towerAdjacentMap F p n) ⟶
      (Functor.const ℕᵒᵖ).obj (QuotientModel.complex F p 1).homology n :=
  cokernel.desc (towerAdjacentMap F p n) (homologyTowerMap F p n)
    (adjacentMap_homologyTowerMap_zero F p n)

/-- The native quotient projection followed by the reader is the original near-cycle map. -/
@[reassoc (attr := simp)]
theorem π_homologyReader (p n : ℤ) :
    cokernel.π (towerAdjacentMap F p n) ≫ homologyReader F p n =
      homologyTowerMap F p n :=
  cokernel.π_desc _ _ _

/-- The original projection equation is retained at every natural offset. -/
@[reassoc]
theorem π_homologyReader_app (p n : ℤ) (r : ℕ) :
    (cokernel.π (towerAdjacentMap F p n)).app (op r) ≫
      (homologyReader F p n).app (op r) =
        AdjacentProjection.homologyProjection F p (r + 1) n (by omega) := by
  exact congrArg (fun a => a.app (op r)) (π_homologyReader F p n)

/-- Depth transitions preserve the same adjacent cohomology reader. -/
@[reassoc]
theorem homologyReader_depth (p n : ℤ) (r s : ℕ) (hrs : r ≤ s) :
    (cokernel (towerAdjacentMap F p n)).map (homOfLE hrs).op ≫
      (homologyReader F p n).app (op r) =
        (homologyReader F p n).app (op s) := by
  simpa only [Functor.const_obj_map, Category.comp_id] using
    (homologyReader F p n).naturality (homOfLE hrs).op

/-- At offset zero the reader is the original adjacent quotient's cycles-to-homology map. -/
theorem homologyTowerMap_zero (p n : ℤ) :
    (homologyTowerMap F p n).app (op 0) = QuotientModel.homologyProjection F p 1 n := by
  change AdjacentProjection.cyclesMap F p 1 n (by omega) ≫
    (QuotientModel.complex F p 1).homologyπ n = _
  rw [AdjacentProjection.cyclesMap_one]

variable {F} {G H : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- The native cokernel map gives the original cochain quotient coefficient. -/
abbrev quotientComplexMap (τ : F ⟶ G) (p : ℤ) (r : ℕ) :
    QuotientModel.complex F p r ⟶ QuotientModel.complex G p r :=
  cokernel.map (inclusion F p (p + (r : ℤ)) (by omega))
    (inclusion G p (p + (r : ℤ)) (by omega))
    (τ.app (op (p + (r : ℤ)))) (τ.app (op p)) (by
      simpa only [inclusion] using
        τ.naturality ((homOfLE (show p ≤ p + (r : ℤ) by omega)).op))

/-- The quotient coefficient map retains the original upper-piece map after projection. -/
@[reassoc (attr := simp)]
theorem projection_quotientComplexMap (τ : F ⟶ G) (p : ℤ) (r : ℕ) :
    QuotientModel.projection F p r ≫ quotientComplexMap τ p r =
      τ.app (op p) ≫ QuotientModel.projection G p r :=
  cokernel.π_desc _ _ _

/-- Arbitrary original coefficients preserve the adjacent quotient-cycle projection. -/
@[reassoc]
theorem cyclesMap_coefficient (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) (hr : 1 ≤ r) :
    coefficientMap τ p r n ≫ AdjacentProjection.cyclesMap G p r n hr =
      AdjacentProjection.cyclesMap F p r n hr ≫
        HomologicalComplex.cyclesMap (quotientComplexMap τ p 1) n := by
  apply (cancel_mono ((QuotientModel.complex G p 1).iCycles n)).1
  simp only [Category.assoc, AdjacentProjection.cyclesMap_i,
    HomologicalComplex.cyclesMap_i, coefficientMap_ι_assoc]
  have h := HomologicalComplex.congr_hom (projection_quotientComplexMap τ p 1) n
  simpa only [HomologicalComplex.comp_f, Category.assoc] using congrArg
    (fun a => CochainComplex.DecreasingDiagram.ι F p r n ≫ a) h.symm

/-- Coefficients preserve the original adjacent cohomology projection. -/
@[reassoc]
theorem homologyProjection_coefficient (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ)
    (hr : 1 ≤ r) :
    coefficientMap τ p r n ≫ AdjacentProjection.homologyProjection G p r n hr =
      AdjacentProjection.homologyProjection F p r n hr ≫
        HomologicalComplex.homologyMap (quotientComplexMap τ p 1) n := by
  calc
    _ = (coefficientMap τ p r n ≫ AdjacentProjection.cyclesMap G p r n hr) ≫
        (QuotientModel.complex G p 1).homologyπ n := by
      simp only [AdjacentProjection.homologyProjection, Category.assoc]
    _ = (AdjacentProjection.cyclesMap F p r n hr ≫
        HomologicalComplex.cyclesMap (quotientComplexMap τ p 1) n) ≫
        (QuotientModel.complex G p 1).homologyπ n := by rw [cyclesMap_coefficient]
    _ = _ := by
      simp only [AdjacentProjection.homologyProjection, Category.assoc]
      rw [← HomologicalComplex.homologyπ_naturality]

/-- The original adjacent-map square gives the native coefficient map of quotient sequences. -/
abbrev quotientCoefficientMap (τ : F ⟶ G) (p n : ℤ) :
    cokernel (towerAdjacentMap F p n) ⟶ cokernel (towerAdjacentMap G p n) :=
  cokernel.map (towerAdjacentMap F p n) (towerAdjacentMap G p n)
    (towerCoefficientMap τ (p + 1) n) (sequentialSuccessorMap (towerCoefficientMap τ p n))
    (towerAdjacentMap_coefficient τ p n).symm

/-- Its native projection characteristic uses the same original successor coefficients. -/
@[reassoc (attr := simp)]
theorem π_quotientCoefficientMap (τ : F ⟶ G) (p n : ℤ) :
    cokernel.π (towerAdjacentMap F p n) ≫ quotientCoefficientMap τ p n =
      sequentialSuccessorMap (towerCoefficientMap τ p n) ≫
        cokernel.π (towerAdjacentMap G p n) :=
  cokernel.π_desc _ _ _

/-- The original cochain coefficients preserve the natural adjacent homology reader. -/
@[reassoc]
theorem homologyTowerMap_coefficient (τ : F ⟶ G) (p n : ℤ) :
    sequentialSuccessorMap (towerCoefficientMap τ p n) ≫ homologyTowerMap G p n =
      homologyTowerMap F p n ≫
        (Functor.const ℕᵒᵖ).map
          (HomologicalComplex.homologyMap (quotientComplexMap τ p 1) n) := by
  ext r
  exact homologyProjection_coefficient τ p (r.unop + 1) n (by omega)

/-- The native quotient reader is natural for arbitrary diagram coefficients. -/
@[reassoc]
theorem homologyReader_coefficient (τ : F ⟶ G) (p n : ℤ) :
    quotientCoefficientMap τ p n ≫ homologyReader G p n =
      homologyReader F p n ≫
        (Functor.const ℕᵒᵖ).map
          (HomologicalComplex.homologyMap (quotientComplexMap τ p 1) n) := by
  apply (cancel_epi (cokernel.π (towerAdjacentMap F p n))).1
  calc
    _ = (cokernel.π (towerAdjacentMap F p n) ≫ quotientCoefficientMap τ p n) ≫
        homologyReader G p n := by rw [Category.assoc]
    _ = sequentialSuccessorMap (towerCoefficientMap τ p n) ≫
        (cokernel.π (towerAdjacentMap G p n) ≫ homologyReader G p n) := by
      rw [π_quotientCoefficientMap, Category.assoc]
    _ = sequentialSuccessorMap (towerCoefficientMap τ p n) ≫
        homologyTowerMap G p n := by rw [π_homologyReader]
    _ = homologyTowerMap F p n ≫
        (Functor.const ℕᵒᵖ).map
          (HomologicalComplex.homologyMap (quotientComplexMap τ p 1) n) :=
      homologyTowerMap_coefficient τ p n
    _ = _ := by rw [← Category.assoc, π_homologyReader]

/-- The native coefficient quotient preserves identity transformations. -/
@[simp]
theorem quotientCoefficientMap_id (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) :
    quotientCoefficientMap (𝟙 F) p n = 𝟙 _ := by
  have hs : sequentialSuccessorMap (𝟙 (tower F p n)) = 𝟙 _ := by
    ext i
    rfl
  apply (cancel_epi (cokernel.π (towerAdjacentMap F p n))).1
  simp only [π_quotientCoefficientMap, towerCoefficientMap_id,
    hs, Category.id_comp, Category.comp_id]

/-- Native quotient coefficients preserve composition on the same original towers. -/
@[reassoc]
theorem quotientCoefficientMap_comp (τ : F ⟶ G) (σ : G ⟶ H) (p n : ℤ) :
    quotientCoefficientMap τ p n ≫ quotientCoefficientMap σ p n =
      quotientCoefficientMap (τ ≫ σ) p n := by
  have hs : sequentialSuccessorMap
      (towerCoefficientMap τ p n ≫ towerCoefficientMap σ p n) =
        sequentialSuccessorMap (towerCoefficientMap τ p n) ≫
          sequentialSuccessorMap (towerCoefficientMap σ p n) := by
    ext i
    rfl
  apply (cancel_epi (cokernel.π (towerAdjacentMap F p n))).1
  simp only [← Category.assoc, π_quotientCoefficientMap]
  rw [Category.assoc, π_quotientCoefficientMap, ← Category.assoc,
    towerCoefficientMap_comp, hs]

end CochainComplex.DecreasingDiagram.AdjacentQuotient
