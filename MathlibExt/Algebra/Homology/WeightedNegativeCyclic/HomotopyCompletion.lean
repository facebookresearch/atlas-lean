/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnDifference
public import MathlibExt.Algebra.Homology.SequentialLimitHomotopyLimitComparison

/-!
# Negative-cyclic chains and their actual truncation homotopy limit

The strict product-limit comparison and the canonical limit-to-holim map
give the comparison from the full negative product to the shifted cone of
its actual finite-column difference. The degreewise finite-column sections
earn its quasi-isomorphism. Both native cone coordinates and every finite
projection retain the original source maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.HomotopyCompletion

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
  (M : NegativeCyclicModel G p)

/-- The native shifted-cone homotopy limit of the actual finite negative columns. -/
def holim : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.sequentialHomotopyLimit (ColumnTower.tower M)

/-- The canonical negative-product to truncation-holim map. -/
def comparison : M.complex ⟶ holim M :=
  (ColumnLimit.productLimitIso M).hom ≫
    CochainComplex.sequentialLimitToHomotopyLimit (ColumnTower.tower M)

/-- The actual degreewise sections earn the comparison's quasi-isomorphism. -/
instance comparison_quasiIso : QuasiIso (comparison M) := by
  letI := CochainComplex.sequentialLimitToHomotopyLimit_quasiIso
    (ColumnTower.tower M) (ColumnDifference.difference_epi M)
  infer_instance

/-- The comparison retains the original limit-to-product first coordinate. -/
@[reassoc]
theorem comparison_first (n : ℤ) :
    (comparison M).f n ≫
        CochainComplex.sequentialHomotopyLimitFirst (ColumnTower.tower M) n =
      (ColumnLimit.productLimitIso M).hom.f n ≫
        (sequentialLimitToProduct (ColumnTower.tower M)).f n := by
  simp only [comparison, HomologicalComplex.comp_f, Category.assoc,
    CochainComplex.sequentialLimitToHomotopyLimit_first]

/-- The other native homotopy-limit coordinate is zero. -/
@[reassoc]
theorem comparison_second (n : ℤ) :
    (comparison M).f n ≫
        CochainComplex.sequentialHomotopyLimitSecond (ColumnTower.tower M) n = 0 := by
  simp only [comparison, HomologicalComplex.comp_f, Category.assoc,
    CochainComplex.sequentialLimitToHomotopyLimit_second, comp_zero]

/-- The first native coordinate recovers every actual finite-column quotient. -/
@[reassoc]
theorem comparison_first_projection (n : ℤ) (k : ℕ) :
    (comparison M).f n ≫
        CochainComplex.sequentialHomotopyLimitFirst (ColumnTower.tower M) n ≫
        (Pi.π (fun k : ℕ => (ColumnTower.tower M).obj (op k)) k).f n =
      (FiniteColumns.projection M k).f n := by
  rw [← Category.assoc, comparison_first, Category.assoc]
  have h := congrArg (fun φ => φ.f n)
    (sequentialLimitToProduct_π (ColumnTower.tower M) k)
  rw [← HomologicalComplex.comp_f, h, ← HomologicalComplex.comp_f,
    ColumnLimit.productLimitIso_hom_π]
  rfl

/-- The actual full-product homology agrees with the native truncation-holim homology. -/
def homologyIso (n : ℤ) : M.complex.homology n ≅ (holim M).homology n :=
  asIso (homologyMap (comparison M) n)

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
  (f : MixedMap G H) (g : M.complex ⟶ N.complex)
  (hg : IsNegativeCyclicMap f p M N g)

/-- Actual normalized mixed maps induce the original native homotopy-limit map. -/
def map : holim M ⟶ holim N :=
  CochainComplex.sequentialHomotopyLimitMap (ColumnTower.map M N f g hg)

/-- The canonical completion map preserves actual normalized mixed/coefficient maps. -/
@[reassoc]
theorem comparison_naturality :
    comparison M ≫ map M N f g hg = g ≫ comparison N := by
  simp only [comparison, map, Category.assoc]
  rw [CochainComplex.sequentialLimitToHomotopyLimit_naturality,
    ← Category.assoc, ColumnLimit.productLimitIso_naturality, Category.assoc]

/-- Forward homology naturality uses the actual completion maps. -/
@[reassoc]
theorem homologyIso_hom_naturality (n : ℤ) :
    homologyMap g n ≫ (homologyIso N n).hom =
      (homologyIso M n).hom ≫ homologyMap (map M N f g hg) n := by
  simpa only [homologyIso, asIso_hom, ← homologyMap_comp] using
    congrArg (fun φ => homologyMap φ n) (comparison_naturality M N f g hg).symm

/-- The inverse comparison preserves the same actual mixed/coefficient maps. -/
@[reassoc]
theorem homologyIso_inv_naturality (n : ℤ) :
    homologyMap (map M N f g hg) n ≫ (homologyIso N n).inv =
      (homologyIso M n).inv ≫ homologyMap g n := by
  apply (cancel_epi (homologyIso M n).hom).1
  rw [← Category.assoc, ← homologyIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.HomotopyCompletion
