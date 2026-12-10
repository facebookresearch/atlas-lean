/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailFirstPage
public import MathlibExt.Algebra.Homology.ActualDiagonalProductsTotal
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# An actual integer product-tail first page in every original degree

The bicomplex has Z in resolution degree zero in every original integer
degree, with zero differentials. The native adjacent-tail quotient and
single-layer row comparisons compute its actual unflipped first page.
The terms `(0,q)` are Z for every integer q, while every other resolution
coordinate is zero.

Adding the native page identities gives an actual spectral-sequence map.
In the earned first-page coefficient chart it sends one to two and misses
one. This detects the signed integer coordinates and a noninvertible map
on the genuine first page, without an original cohomological bound or a
graded-total comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.IntegerResolutionProductTailFirstPage

abbrev C := ModuleCat.{0} ℤ
abbrev V : C := ModuleCat.of ℤ ℤ

/-- The native single resolution row, with its actual zero-degree coefficient. -/
def resolutionRow : ChainComplex Cᵒᵖ ℤ :=
  (HomologicalComplex.single Cᵒᵖ (ComplexShape.down ℤ) 0).obj (Opposite.op V)

/-- Every original integer degree retains that same actual resolution row. -/
def K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ) where
  X := fun _ => resolutionRow
  d := fun _ _ => 0
  shape := by intros; rfl
  d_comp_d' := by intros; simp

/-- Actual diagonal products in the native module category earn the chosen total. -/
instance actualProductTotalExists : K.HasTotal (ComplexShape.down ℤ) :=
  K.hasTotal_of_actualDiagonalProducts (fun _ => inferInstance)

abbrev sequence := K.dualResolutionTailSpectralSequence
abbrev originalRow := (K.flip.X (0 : ℤ)).unop

private theorem originalRow_d_zero (i j : ℤ) : originalRow.d i j = 0 := by
  change ((0 : resolutionRow ⟶ resolutionRow).f (0 : ℤ)).unop = 0
  simp only [HomologicalComplex.zero_f, unop_zero]

/-- The row chart is the native single-complex coordinate, retaining every original degree. -/
def originalRowCellIso (q : ℤ) : originalRow.X q ≅ V :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (Opposite.op V)).unop.symm

/-- Native zero-differential homology identifies the actual original row cohomology. -/
def originalRowHomologyIso (q : ℤ) : originalRow.homology q ≅ V :=
  (ShortComplex.LeftHomologyData.ofZeros (originalRow.sc q)
    (originalRow_d_zero _ _) (originalRow_d_zero _ _)).homologyIso ≪≫ originalRowCellIso q

/-- The chart uses the actual adjacent quotient, layer total and original integer row. -/
def firstPageChart (q : ℤ) : (sequence.page 1).X (0, q) ≅ V :=
  K.dualResolutionTailSpectralSequenceE1RowIso 0 q ≪≫ originalRowHomologyIso q

private theorem coefficient_not_isZero : ¬ IsZero V := by
  intro h
  have hv := congrArg (fun f : V ⟶ V => f.hom (1 : ℤ)) (h.eq_of_src (𝟙 V) 0)
  change (1 : ℤ) = 0 at hv
  exact one_ne_zero hv

/-- Every original integer cohomology degree is nonzero. -/
theorem originalRow_cohomology_nonzero (q : ℤ) : ¬ IsZero (originalRow.homology q) := by
  intro h
  exact coefficient_not_isZero (h.of_iso (originalRowHomologyIso q).symm)

/-- Neither direction of the original cohomology has a bound. -/
theorem originalRow_cohomology_unbounded :
    (¬ ∃ a : ℤ, ∀ q : ℤ, q < a → IsZero (originalRow.homology q)) ∧
      (¬ ∃ b : ℤ, ∀ q : ℤ, b < q → IsZero (originalRow.homology q)) := by
  constructor
  · rintro ⟨a, ha⟩
    exact originalRow_cohomology_nonzero (a - 1) (ha (a - 1) (by omega))
  · rintro ⟨b, hb⟩
    exact originalRow_cohomology_nonzero (b + 1) (hb (b + 1) (by omega))

/-- The actual first-page term is nonzero in every integer second coordinate. -/
theorem firstPage_nonzero (q : ℤ) : ¬ IsZero ((sequence.page 1).X (0, q)) := by
  intro h
  exact coefficient_not_isZero (h.of_iso (firstPageChart q).symm)

/-- The zero is in the resolution coordinate p, with q still an arbitrary integer. -/
theorem firstPage_zero_other_resolution (p q : ℤ) (hp : p ≠ 0) :
    IsZero ((sequence.page 1).X (p, q)) :=
  K.dualResolutionTailSpectralSequenceE1_isZero p
    (fun _ => HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ)
      0 (Opposite.op V) p hp) q

/-- The original physical quotient projection is retained by the layer comparison. -/
theorem actual_quotient_projection :
    cokernel.π (K.dualResolutionTailMap 0 1 (by omega)) ≫
        (K.dualResolutionAdjacentQuotientIsoLayer 0).hom =
      (K.resolutionLayerTotalShortComplex 0).unop.g :=
  K.dualResolutionAdjacentQuotientIsoLayer_π_hom 0

/-- An actual native spectral-sequence map, defined on all pages by adding identities. -/
def doubling : sequence ⟶ sequence where
  hom r hr := 𝟙 (sequence.page r hr) + 𝟙 (sequence.page r hr)
  comm r s i hrs hr := by
    simp only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id,
      HomologicalComplex.add_f, HomologicalComplex.id_f,
      Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id]

/-- Every integer coefficient is doubled in the earned native first-page chart. -/
theorem doubling_value (q : ℤ) (x : ℤ) :
    (firstPageChart q).hom.hom
      (((doubling.hom 1).f (0, q)).hom ((firstPageChart q).inv.hom x)) = x + x := by
  let e := firstPageChart q
  change e.hom.hom (e.inv.hom x + e.inv.hom x) = x + x
  have hx : e.hom.hom (e.inv.hom x) = x := Iso.inv_hom_id_apply e x
  rw [map_add, hx]

/-- The actual map sends the class one in a negative original degree to two. -/
theorem negative_degree_one_to_two :
    (firstPageChart (-3)).hom.hom
      (((doubling.hom 1).f (0, -3)).hom ((firstPageChart (-3)).inv.hom (1 : ℤ))) = 2 := by
  simpa only [one_add_one_eq_two] using doubling_value (-3) 1

/-- The actual first-page coefficient map misses one over the integers. -/
theorem doubling_firstPage_not_surjective :
    ¬ Function.Surjective (((doubling.hom 1).f (0, 0)).hom) := by
  intro h
  let e := firstPageChart 0
  obtain ⟨y, hy⟩ := h (e.inv.hom (1 : ℤ))
  have hv := congrArg e.hom.hom hy
  let x : ℤ := e.hom.hom y
  have hx : e.inv.hom x = y := Iso.hom_inv_id_apply e y
  have h1 : e.hom.hom (e.inv.hom (1 : ℤ)) = 1 := Iso.inv_hom_id_apply e 1
  rw [← hx, doubling_value, h1] at hv
  have htwo : (2 : ℤ) * x = 1 := by rw [two_mul]; exact hv
  exact (by decide : ¬ (2 : ℤ) ∣ 1) ⟨x, htwo.symm⟩

/-- This genuine spectral-sequence map is noninvertible, detected by its actual first page. -/
theorem doubling_not_isIso : ¬ IsIso doubling := by
  intro h
  letI : IsIso doubling := h
  let P := SpectralSequence.pageFunctor C
    (fun r : ℤ => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 1 le_rfl
  have hp : IsIso (P.map doubling) := inferInstance
  letI : IsIso (doubling.hom 1) := hp
  let E := HomologicalComplex.eval C
    (ComplexShape.up' ((1, 0) : ℤ × ℤ)) (0, 0)
  have he : IsIso (E.map (doubling.hom 1)) := inferInstance
  letI : IsIso ((doubling.hom 1).f (0, 0)) := he
  exact doubling_firstPage_not_surjective
    ((ModuleCat.epi_iff_surjective ((doubling.hom 1).f (0, 0))).mp inferInstance)

end MathlibExtTest.IntegerResolutionProductTailFirstPage
