/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleModuleModels
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Two independent block operators on the original integral module `(ZMod 8)^4`

The first operator doubles the first two-coordinate block; the second
doubles the other block. Their products are zero. The two within-block
matrix coefficients intertwine both operators. Original common-kernel
vectors of value four are read in the actual double kernel through the
earned module chart; the two kernel conditions are independently nontrivial.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ZModEightDoubleOperator

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CommutingOperators

/-- The original carrier has two independent two-coordinate torsion blocks. -/
abbrev Carrier := Fin 2 → Fin 2 → ZMod 8
/-- The same carrier is retained as an integral module. -/
abbrev V := ModuleCat.of ℤ Carrier

/-- The original first-block projection is integral-linear. -/
def block0 : Carrier →ₗ[ℤ] Carrier where
  toFun x := ![x 0, 0]
  map_add' x y := by funext i j; fin_cases i <;> simp
  map_smul' r x := by funext i j; fin_cases i <;> simp

/-- The original second-block projection is integral-linear. -/
def block1 : Carrier →ₗ[ℤ] Carrier where
  toFun x := ![0, x 1]
  map_add' x y := by funext i j; fin_cases i <;> simp
  map_smul' r x := by funext i j; fin_cases i <;> simp

/-- The first operator doubles only the original first block. -/
def b : V ⟶ V := ModuleCat.ofHom ((2 : ℤ) • block0)

/-- The second operator doubles only the original second block. -/
def c : V ⟶ V := ModuleCat.ofHom ((2 : ℤ) • block1)

/-- The two actual block operators commute because their mixed products vanish. -/
theorem operators_commute : b ≫ c = c ≫ b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i j
  fin_cases i <;> simp [b, c, block0, block1]

/-- The original within-block matrix `E01` is integral-linear. -/
def upper : Carrier →ₗ[ℤ] Carrier where
  toFun x i := ![x i 1, 0]
  map_add' x y := by funext i j; fin_cases j <;> simp
  map_smul' r x := by funext i j; fin_cases j <;> simp

/-- The original within-block matrix `E10` is integral-linear. -/
def lower : Carrier →ₗ[ℤ] Carrier where
  toFun x i := ![0, x i 0]
  map_add' x y := by funext i j; fin_cases j <;> simp
  map_smul' r x := by funext i j; fin_cases j <;> simp

/-- The original upper coefficient is the native module morphism of `E01` in each block. -/
def u01 : V ⟶ V := ModuleCat.ofHom upper
/-- The original lower coefficient is the native module morphism of `E10` in each block. -/
def u10 : V ⟶ V := ModuleCat.ofHom lower

/-- `E01` preserves the original first operator square. -/
theorem upper_first : b ≫ u01 = u01 ≫ b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i j
  fin_cases i <;> fin_cases j <;> simp [b, u01, block0, upper]

/-- `E01` preserves the independent second operator square. -/
theorem upper_second : c ≫ u01 = u01 ≫ c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i j
  fin_cases i <;> fin_cases j <;> simp [c, u01, block1, upper]

/-- `E10` preserves the original first operator square. -/
theorem lower_first : b ≫ u10 = u10 ≫ b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i j
  fin_cases i <;> fin_cases j <;> simp [b, u10, block0, lower]

/-- `E10` preserves the independent second operator square. -/
theorem lower_second : c ≫ u10 = u10 ≫ c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i j
  fin_cases i <;> fin_cases j <;> simp [c, u10, block1, lower]

/-- The first original common-kernel vector has value four in its first coordinate. -/
def v0 : Carrier := ![![4, 0], ![0, 0]]
/-- Its within-block companion has value four in the second coordinate. -/
def v1 : Carrier := ![![0, 4], ![0, 0]]
/-- The first original block unit defines a joint-coinvariant test class. -/
def e0 : Carrier := ![![1, 0], ![0, 0]]
/-- The companion block unit defines the second test class. -/
def e1 : Carrier := ![![0, 1], ![0, 0]]

/-- The original value-four vector lies in both independently constrained kernels. -/
theorem v0_common_kernel : v0 ∈ b.hom.ker ⊓ c.hom.ker := by
  constructor <;> change _ = 0
  all_goals
    funext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Its within-block companion also lies in the actual original common kernel. -/
theorem v1_common_kernel : v1 ∈ b.hom.ker ⊓ c.hom.ker := by
  constructor <;> change _ = 0
  all_goals
    funext i j
    fin_cases i <;> fin_cases j <;> decide

/-- The test kernel is the actual native double kernel of the two independent operators. -/
abbrev K := doubleKernel b c operators_commute
/-- The test quotient is their actual native double cokernel. -/
abbrev Q := doubleCokernel b c operators_commute

/-- The original first value-four vector defines an actual native double-kernel element. -/
def k0 : K := (moduleDoubleKernelIso V b c operators_commute).inv ⟨v0, v0_common_kernel⟩

/-- The companion defines its actual native double-kernel element. -/
def k1 : K := (moduleDoubleKernelIso V b c operators_commute).inv ⟨v1, v1_common_kernel⟩

/-- The actual native first kernel element retains its original four-coordinate value. -/
theorem k0_inclusion : doubleKernelι b c operators_commute k0 = v0 :=
  congrArg (fun f : ModuleCat.of ℤ (b.hom.ker ⊓ c.hom.ker) ⟶ V =>
    f ⟨v0, v0_common_kernel⟩) (moduleDoubleKernelIso_inv_ι V b c operators_commute)

/-- The companion retains its original four-coordinate value. -/
theorem k1_inclusion : doubleKernelι b c operators_commute k1 = v1 :=
  congrArg (fun f : ModuleCat.of ℤ (b.hom.ker ⊓ c.hom.ker) ⟶ V =>
    f ⟨v1, v1_common_kernel⟩) (moduleDoubleKernelIso_inv_ι V b c operators_commute)

/-- The actual native double kernel has a genuine nonzero original element. -/
theorem k0_nonzero : k0 ≠ 0 := by
  intro hz
  have h := congrArg (fun x : K => doubleKernelι b c operators_commute x 0 0) hz
  rw [k0_inclusion, map_zero] at h
  exact (by decide : (4 : ZMod 8) ≠ 0) h

/-- The first original kernel condition alone does not imply the second one. -/
theorem first_kernel_not_second :
    (![![0, 0], ![1, 0]] : Carrier) ∈ b.hom.ker ∧
      (![![0, 0], ![1, 0]] : Carrier) ∉ c.hom.ker := by
  constructor
  · change b _ = 0
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro hz
    have h := congrArg (fun x : Carrier => x 1 0) hz
    exact (by decide : (2 : ZMod 8) ≠ 0) h

/-- The second original kernel condition alone does not imply the first one. -/
theorem second_kernel_not_first : e0 ∈ c.hom.ker ∧ e0 ∉ b.hom.ker := by
  constructor
  · change c e0 = 0
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro hz
    have h := congrArg (fun x : Carrier => x 0 0) hz
    exact (by decide : (2 : ZMod 8) ≠ 0) h

end MathlibExtTest.ZModEightDoubleOperator
