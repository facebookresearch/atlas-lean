/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.SemilinearZModFourMatrixControls

/-!
# The actual ℤ/4 source kernel and its scalar-restricted semilinear controls

The original second row lies in the kernel of restriction along the first
coordinate retract. Its native scalar-restricted Ext image is still nonzero.
The actual diagonal source coefficient \(D=2E_{00}+E_{11}\) commutes with the
original projector and fixes this kernel class. The off-diagonal `B` does not
preserve the kernel, exposing the required coefficient-source square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace MathlibExtTest.SemilinearZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (C := ModuleCat.{0} R)
local instance : HasExt.{0} (ModuleCat.{0} ℤ) :=
  CategoryTheory.hasExt_of_enoughProjectives (C := ModuleCat.{0} ℤ)

/-- **The actual original second row belongs to the original first-coordinate kernel.**
For the actual `V = R²`, \(R([\pi_1])=0\).

Source: derived here.
-/
theorem row_one_kernel : Ext.sourceRestriction firstRetract 0 W (rowClass 1) = 0 := by
  change (Ext.mk₀ (column 0)).comp (Ext.mk₀ (row 1)) (zero_add 0) = 0
  have hz : column 0 ≫ row 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (if (1 : Fin 2) = 0 then x else 0) = 0
    simp
  rw [Ext.mk₀_comp_mk₀, hz, Ext.mk₀_zero]

/-- **The original kernel element is the actual native Ext second-row class.**
Use \(k_1=([\pi_1],R[\pi_1]=0)\in\ker R\).

Source: derived here.
-/
def kernelRow : Ext.sourceKernel firstRetract 0 W := ⟨rowClass 1, row_one_kernel⟩

/-- **The original kernel row is nonzero as a native Ext class.**
Its actual coefficient value at \(s_{1,1}\) is one in `R = ZMod 4`.

Source: derived here.
-/
theorem kernelRow_nonzero : kernelRow ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  have hm := Ext.mk₀_eq_zero_iff.mp hv
  have hx := congrArg (fun f : V ⟶ W => f (sample 1 1)) hm
  have h1 : (1 : R) = 0 := by simpa [row, sample] using hx
  exact one_ne_zero h1

/-- **The actual restricted kernel image has nonzero original value.**
After native base restriction, the original kernel row still reads as one on \(s_{1,1}\).

Source: derived here.
-/
theorem restricted_kernel_value :
    readRestricted (Ext.sourceKernelMapExactFunctor F firstRetract 0 kernelRow).val
      (sample 1 1) = 1 := by
  exact (readRestricted_mk₀ (row 1) (sample 1 1)).trans (by simp [row, sample])

/-- **The actual kernel image under native scalar restriction is nonzero.**
The claimed nonzero class is the unchanged native kernel map, witnessed by its actual value one.

Source: derived here.
-/
theorem restricted_kernel_nonzero :
    Ext.sourceKernelMapExactFunctor F firstRetract 0 kernelRow ≠ 0 := by
  intro h
  have hv := congrArg (fun k : Ext.sourceKernel (firstRetract.map F) 0 (F.obj W) =>
    readRestricted k.val (sample 1 1)) h
  rw [restricted_kernel_value, readRestricted_zero] at hv
  exact one_ne_zero hv

/-- **The actual diagonal source coefficient retains the original coefficient two.**
On original `V`, use \(D=2E_{00}+E_{11}\), so \(D(x_0,x_1)=(2x_0,x_1)\).

Source: derived here.
-/
def D : End V := End.of ((2 : R) • (unit 0 0).asHom + (unit 1 1).asHom)

/-- **The actual diagonal coefficient commutes with the original retract projector.**
For original `firstRetract`, \(D\in C(p)\).

Source: derived here.
-/
theorem D_centralizer :
    D ∈ Subring.centralizer ({retractEndProjector firstRetract} : Set (End V)) := by
  apply Subring.mem_centralizer_iff.mpr
  intro a ha
  obtain rfl := Set.mem_singleton_iff.mp ha
  apply End.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext k
  fin_cases k <;> simp [D, unit, row, column, firstRetract, retractEndProjector]

/-- **The actual diagonal source coefficient fixes the original kernel class.**
For the original second row, \(D^*[\pi_1]=[\pi_1]\).

Source: derived here.
-/
theorem D_kernel_action :
    Ext.SourceEnd.act V W 0 (MulOpposite.op D) kernelRow.val = kernelRow.val := by
  change Ext.SourceEnd.act V W 0 (MulOpposite.op D) (Ext.mk₀ (row 1)) = Ext.mk₀ (row 1)
  rw [Ext.SourceEnd.act_mk₀]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp [D, unit, row, column]

/-- **The semilinear coefficient image fixes the actual scalar-restricted kernel class.**
For the existing native coefficient map `χ`, \(\chi(D)^*F_*k_1=F_*k_1\).

Source: derived here.
-/
theorem restricted_D_kernel_action :
    Ext.SourceEnd.act (F.obj V) (F.obj W) 0 (χ.op (MulOpposite.op D))
      kernelRow.val.mapExactFunctor F = kernelRow.val.mapExactFunctor F := by
  have h := actual_all_degree_semilinearity 0 (MulOpposite.op D)
    (show Ext.SourceEnd.object V 0 W from kernelRow.val)
  change (Ext.SourceEnd.act V W 0 (MulOpposite.op D) kernelRow.val).mapExactFunctor F =
    Ext.SourceEnd.act (F.obj V) (F.obj W) 0 (χ.op (MulOpposite.op D))
      kernelRow.val.mapExactFunctor F at h
  rw [D_kernel_action] at h
  exact h.symm

/-- **The original off-diagonal operator moves the kernel class outside the kernel.**
On the actual `V`, \(B^*[\pi_1]=[\pi_0]\), whose first-coordinate restriction is identity.

Source: derived here.
-/
theorem B_kernel_action :
    Ext.SourceEnd.act V W 0 (MulOpposite.op B) kernelRow.val = rowClass 0 := by
  change Ext.SourceEnd.act V W 0 (MulOpposite.op B) (Ext.mk₀ (row 1)) = Ext.mk₀ (row 0)
  rw [Ext.SourceEnd.act_mk₀]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp [B, unit, row, column]

/-- **The original kernel-preserving source condition is necessary.**
The actual kernel element `k₁` has \(R(B^*k_1)\ne0\), not a prescribed nonzero map premise.

Source: derived here.
-/
theorem B_not_kernel_preserving :
    Ext.sourceRestriction firstRetract 0 W
      (Ext.SourceEnd.act V W 0 (MulOpposite.op B) kernelRow.val) ≠ 0 := by
  rw [B_kernel_action]
  change (Ext.mk₀ (column 0)).comp (Ext.mk₀ (row 0)) (zero_add 0) ≠ 0
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff]
  intro h
  have hv := congrArg (fun f : W ⟶ W => f (1 : R)) h
  have h1 : (1 : R) = 0 := by simpa [row, column] using hv
  exact one_ne_zero h1

end MathlibExtTest.SemilinearZModFour
