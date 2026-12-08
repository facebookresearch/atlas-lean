/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialTailDerivedAgreement
public import MathlibExt.Algebra.Homology.SequentialHolimOneMaps

/-!
# First cohomology of finite-tail homotopy-limit maps

For an inverse sequence of objects in an abelian category with countable
products, the homotopy limit of its degree-zero tower has first cohomology
equal to the cokernel of the sequential difference map.

The tail map selects coordinates n + k in the degree-one product chart.
It descends to the same selection map on difference cokernels, compatibly
with the first-cohomology quotient projections.

With enough injectives and exact countable products, the tail homotopy-limit
map is a quasi-isomorphism, so its induced map on difference cokernels
is an isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialTailNativeOne

universe u v

variable (k : ℕ) {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (A : ℕᵒᵖ ⥤ C)

abbrev tail := SequentialTailDifference.tail k A
abbrev map : NativeSequentialHolimOne.object A ⟶ NativeSequentialHolimOne.object (tail k A) :=
  SequentialTailNativeHolim.map k (degreeZeroTower A)

@[reassoc]
theorem zero_product_selection :
    (SequentialTailDifference.selection k (degreeZeroTower A)).f 0 ≫
        SequentialSingleProductCharts.map (tail k A) =
      SequentialSingleProductCharts.map A ≫ SequentialTailDifference.selection k A := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, SequentialSingleProductCharts.map_π, ← Category.assoc]
  have hp := congrArg (fun f => f.f 0)
    (SequentialTailDifference.selection_π k (degreeZeroTower A) n)
  simp only [HomologicalComplex.comp_f] at hp
  rw [hp, Category.assoc, SequentialTailDifference.selection_π,
    SequentialSingleProductCharts.map_π]
  rfl

@[reassoc]
theorem one_chart : (map k A).f 1 ≫ (NativeSequentialHolimOne.oneIso (tail k A)).hom =
    (NativeSequentialHolimOne.oneIso A).hom ≫ SequentialTailDifference.selection k A := by
  rw [NativeSequentialHolimOne.oneIso_hom_native_projection]
  simp only [Category.assoc]
  rw [SequentialTailNativeHolim.map_second_assoc, zero_product_selection]
  rw [← Category.assoc, ← NativeSequentialHolimOne.oneIso_hom_native_projection]

@[reassoc]
theorem one_inverse_map : (NativeSequentialHolimOne.oneIso A).inv ≫ (map k A).f 1 =
    SequentialTailDifference.selection k A ≫ (NativeSequentialHolimOne.oneIso (tail k A)).inv := by
  apply (cancel_mono (NativeSequentialHolimOne.oneIso (tail k A)).hom).1
  simp only [Category.assoc]
  rw [one_chart, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The first-cohomology quotient projection intertwines the tail map
with product-coordinate selection. -/
@[reassoc]
theorem quotient_value : NativeSequentialHolimOne.π A ≫ homologyMap (map k A) 1 =
    SequentialTailDifference.selection k A ≫ NativeSequentialHolimOne.π (tail k A) := by
  rw [NativeSequentialHolimOne.π_native_degree_one, Category.assoc,
    NativeHomologyOne.π_naturality (NativeSequentialHolimOne.next_zero A)
      (NativeSequentialHolimOne.next_zero (tail k A)) (map k A),
    ← Category.assoc, one_inverse_map, Category.assoc,
    ← NativeSequentialHolimOne.π_native_degree_one]

@[reassoc]
theorem concreteIso_value : homologyMap (map k A) 1 ≫
    (degreeZeroTowerHolimHomologyOneIso (tail k A)).hom =
      (degreeZeroTowerHolimHomologyOneIso A).hom ≫ SequentialTailDifference.limOneMap k A := by
  apply (cancel_epi (NativeSequentialHolimOne.π A)).1
  rw [quotient_value_assoc, NativeSequentialHolimOne.π_concreteIso,
    NativeSequentialHolimOne.π_concreteIso_assoc, SequentialTailDifference.limOneMap_projection]

section Derived

variable [EnoughInjectives C] [CountableAB4Star C]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

/-- Finite-tail restriction is invertible on difference cokernels because the
corresponding homotopy-limit map is a quasi-isomorphism. -/
instance limOneMap_isIso : IsIso (SequentialTailDifference.limOneMap k A) := by
  haveI := SequentialTailDerivedAgreement.map_quasiIso_tower k (degreeZeroTower A)
  exact IsIso.of_isIso_fac_left (concreteIso_value k A).symm

end Derived

end CochainComplex.SequentialTailNativeOne
