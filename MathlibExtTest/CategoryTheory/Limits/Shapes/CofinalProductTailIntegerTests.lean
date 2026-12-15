/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.CofinalIntegerProductTailRoos
public import Mathlib.Algebra.Category.Grp.AB
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.NormNum

/-!
# Nonidentity integral coordinates at repeated tail cutoffs

The cutoffs `0,0,1,1,2,2,...` are monotone and cofinal without being
strictly increasing. At integer factor `1`, the actual inverse reads four
product contributions. For the constant integer family, the product of
identity maps evaluates to `4` after the inverse, while its original
coordinate evaluates to `1`. The difference round trip is also computed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

namespace CofinalProductTailIntegerTests

abbrev Z : AddCommGrpCat := AddCommGrpCat.of ℤ
abbrev A (_ : ℤ) : AddCommGrpCat := Z

def cutoff (N : ℕ) : ℤ := (N / 2 : ℕ)

theorem cutoff_monotone : Monotone cutoff := by
  intro i j hij
  dsimp only [cutoff]
  omega

theorem cutoff_cofinal (s : ℤ) : ∃ N : ℕ, s < cutoff N := by
  refine ⟨2 * s.toNat + 2, ?_⟩
  dsimp only [cutoff]
  omega

local notation "T" => cofinalIntegerProductTailTower A cutoff cutoff_monotone
local notation "I" => cofinalIntegerProductTailRoosInverse A cutoff cutoff_monotone cutoff_cofinal
local notation "P" => sequentialProduct T
local notation "π" N => Pi.π (fun N : ℕ => T.obj (op N)) N
local notation "μ" N s => integerProductTailCoordinate A (cutoff N) s

/-- The cutoff bound at factor `1` is `4`, retaining all repeated offsets. -/
theorem cutoff_bound_one : cofinalIntegerTailBound cutoff cutoff_cofinal 1 = 4 := by
  apply (Nat.find_eq_iff (cutoff_cofinal 1)).2
  constructor
  · dsimp only [cutoff]
    omega
  · intro N hN
    dsimp only [cutoff]
    omega

/-- The product of identity maps into the factors of one tail. -/
def unitRow (N : ℕ) : Z ⟶ T.obj (op N) := Pi.lift (fun _ => 𝟙 Z)

/-- The product of all unit rows. -/
def unitProduct : Z ⟶ P := Pi.lift unitRow

/-- At a retained integer factor, the product unit reads the identity. -/
theorem unitProduct_coordinate (N : ℕ) (s : ℤ) (hNs : cutoff N ≤ s) :
    unitProduct ≫ π N ≫ μ N s = 𝟙 Z := by
  rw [← Category.assoc, unitProduct, Pi.lift_comp_π, integerProductTailCoordinate, dif_pos hNs,
    ← Category.assoc, unitRow, Pi.lift_comp_π]
  simp only [eqToHom_refl, Category.id_comp]

/-- At factor `1`, the repeated-cutoff inverse sums four unit contributions. -/
theorem inverse_unit_coordinate_four :
    unitProduct ≫ I ≫ π 0 ≫ μ 0 1 = (4 : ℕ) • (𝟙 Z) := by
  rw [cofinalIntegerProductTailRoosInverse_coordinate, cutoff_bound_one,
    Preadditive.comp_sum]
  have h0 : cutoff 0 ≤ 1 := by dsimp [cutoff]; omega
  have h1 : cutoff 1 ≤ 1 := by dsimp [cutoff]; omega
  have h2 : cutoff 2 ≤ 1 := by dsimp [cutoff]; omega
  have h3 : cutoff 3 ≤ 1 := by dsimp [cutoff]; omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, if_pos (Nat.zero_le _),
    unitProduct_coordinate 0 1 h0, unitProduct_coordinate 1 1 h1,
    unitProduct_coordinate 2 1 h2, unitProduct_coordinate 3 1 h3,
    zero_add, succ_nsmul, zero_nsmul]

/-- The inverse coordinate evaluates to `4` on the integer unit. -/
theorem inverse_unit_read_four : (unitProduct ≫ I ≫ π 0 ≫ μ 0 1) (1 : ℤ) = 4 := by
  rw [inverse_unit_coordinate_four]
  change (4 : ℕ) • (1 : ℤ) = 4
  norm_num

/-- The original product coordinate evaluates to `1`. -/
theorem original_unit_read_one : (unitProduct ≫ π 0 ≫ μ 0 1) (1 : ℤ) = 1 := by
  rw [unitProduct_coordinate 0 1 (by dsimp [cutoff]; omega)]

/-- The finite inverse is nonidentity on the product unit. -/
theorem inverse_unit_nonidentity : unitProduct ≫ I ≠ unitProduct := by
  intro h
  have h' := congrArg (fun f : Z ⟶ P => (f ≫ π 0 ≫ μ 0 1) (1 : ℤ)) h
  simp only [Category.assoc] at h'
  rw [inverse_unit_read_four, original_unit_read_one] at h'
  norm_num at h'

/-- The identity-minus-bonding-map difference gives the exact round trip. -/
theorem inverse_unit_difference_roundtrip :
    unitProduct ≫ I ≫ sequentialDifference T = unitProduct := by
  rw [cofinalIntegerProductTailInverse_difference, Category.comp_id]

end CofinalProductTailIntegerTests
