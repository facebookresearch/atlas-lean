/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.SemilinearZModFourKernelControls

/-!
# A noninvertible actual target coefficient and semilinear kernel interchange

The original \(R=\mathbb Z/4\) target coefficient is multiplication by two.
Its native base-scalar restriction is still an actual target morphism.
It kills a nonzero scalar-restricted Ext⁰ row and a nonzero original source-kernel
class. The all-degree native change nevertheless satisfies its semilinear law.

This uses exact scalar restriction and an arbitrary noninvertible coefficient
morphism. It does not map Ext using nonexact tensor extension.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace MathlibExtTest.SemilinearZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (C := ModuleCat.{0} R)
local instance : HasExt.{0} (ModuleCat.{0} ℤ) :=
  CategoryTheory.hasExt_of_enoughProjectives (C := ModuleCat.{0} ℤ)

/-- **The original target coefficient is actual multiplication by two.**
On the regular target `W = R`, use \(g_2=2\,1_W\).

Source: derived here.
-/
def doubleTarget : W ⟶ W := (2 : R) • 𝟙 W

/-- **The original doubled coordinate is an actual module row.**
For `j : Fin 2`, use \(2\pi_j:V\to W\).

Source: derived here.
-/
def doubleRow (j : Fin 2) : V ⟶ W := (2 : R) • row j

/-- **The actual doubled row has its native Ext⁰ class.**
For `j`, use \([2\pi_j]\in Ext_R^0(V,W)\).

Source: derived here.
-/
def doubleRowClass (j : Fin 2) : Ext.{0} V W 0 := Ext.mk₀ (doubleRow j)

/-- **The actual doubled row is nonzero.**
For `j`, its original value on \(s_{j,1}\) is the nonzero coefficient two in `R`.

Source: derived here.
-/
theorem doubleRow_nonzero (j : Fin 2) : doubleRow j ≠ 0 := by
  intro h
  have hv := congrArg (fun f : V ⟶ W => f (sample j 1)) h
  have h2 : (2 : R) = 0 := by simpa [doubleRow, row, sample] using hv
  exact two_ne_zero h2

/-- **The original doubled native Ext row is nonzero.**
For `j`, the native degree-zero/Hom comparison preserves \([2\pi_j]\ne0\).

Source: derived here.
-/
theorem doubleRowClass_nonzero (j : Fin 2) : doubleRowClass j ≠ 0 := by
  intro h
  exact doubleRow_nonzero j (Ext.mk₀_eq_zero_iff.mp h)

/-- **The native restricted doubled row still has actual nonzero value two.**
For `j`, its native scalar-restricted class reads on \(s_{j,1}\) as two.

Source: derived here.
-/
theorem restricted_doubleRow_value (j : Fin 2) :
    readRestricted ((doubleRowClass j).mapExactFunctor F) (sample j 1) = 2 := by
  exact (readRestricted_mk₀ (doubleRow j) (sample j 1)).trans
    (by simp [doubleRow, row, sample])

/-- **The actual restricted doubled Ext class is nonzero.**
For `j`, the same original coefficient two witnesses nonzero native Ext after restriction.

Source: derived here.
-/
theorem restricted_doubleRow_nonzero (j : Fin 2) :
    (doubleRowClass j).mapExactFunctor F ≠ 0 := by
  intro h
  have hv := congrArg (fun ξ => readRestricted ξ (sample j 1)) h
  rw [restricted_doubleRow_value, readRestricted_zero] at hv
  exact two_ne_zero hv

/-- **The original target coefficient kills the actual doubled row.**
For `j`, \(g_2\circ(2\pi_j)=0\), by the actual equation \(2^2=0\) in `R`.

Source: derived here.
-/
theorem doubleRow_doubleTarget (j : Fin 2) : doubleRow j ≫ doubleTarget = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : R) * ((2 : R) * x j) = 0
  rw [← mul_assoc, two_square_zero, zero_mul]

/-- **The actual noninvertible restricted coefficient kills the nonzero native Ext row.**
For `j`, \(F_*[2\pi_j]\smile[Fg_2]=0\), while \(F_*[2\pi_j]\ne0\).

Source: derived here.
-/
theorem restricted_doubleRow_killed (j : Fin 2) :
    ((doubleRowClass j).mapExactFunctor F).comp (Ext.mk₀ (F.map doubleTarget))
      (add_zero 0) = 0 := by
  change ((Ext.mk₀ (doubleRow j)).mapExactFunctor F).comp
    (Ext.mk₀ (F.map doubleTarget)) (add_zero 0) = 0
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, ← F.map_comp,
    doubleRow_doubleTarget, F.map_zero, Ext.mk₀_zero]

/-- **The original doubled second row remains in the original source kernel.**
The actual first-coordinate restriction of \([2\pi_1]\) is zero.

Source: derived here.
-/
theorem doubleRow_one_kernel : Ext.sourceRestriction firstRetract 0 W (doubleRowClass 1) = 0 := by
  change (Ext.mk₀ (column 0)).comp (Ext.mk₀ (doubleRow 1)) (zero_add 0) = 0
  have hz : column 0 ≫ doubleRow 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : R) * (if (1 : Fin 2) = 0 then x else 0) = 0
    simp
  rw [Ext.mk₀_comp_mk₀, hz, Ext.mk₀_zero]

/-- **The actual doubled source-kernel class retains its original larger row.**
Use \(k_2=([2\pi_1],R[2\pi_1]=0)\).

Source: derived here.
-/
def doubleKernelRow : Ext.sourceKernel firstRetract 0 W :=
  ⟨doubleRowClass 1, doubleRow_one_kernel⟩

/-- **The original doubled kernel has a nonzero native scalar-restricted image.**
The actual larger class remains nonzero, witnessed by coefficient two on \(s_{1,1}\).

Source: derived here.
-/
theorem restricted_doubleKernel_nonzero :
    Ext.sourceKernelMapExactFunctor F firstRetract 0 doubleKernelRow ≠ 0 := by
  intro h
  exact restricted_doubleRow_nonzero 1 (congrArg Subtype.val h)

/-- **The actual target coefficient kills that nonzero restricted source-kernel image.**
Native coefficient postcomposition by `F g₂` sends the original kernel image to zero.

Source: derived here.
-/
theorem restricted_doubleKernel_killed :
    Ext.sourceKernelCoefficient (firstRetract.map F) 0 (F.map doubleTarget)
      (Ext.sourceKernelMapExactFunctor F firstRetract 0 doubleKernelRow) = 0 := by
  apply Subtype.ext
  exact restricted_doubleRow_killed 1

/-- **The actual target coefficient map on the original kernel is noninjective.**
It kills the proved nonzero native restricted kernel class; no expected kernel defect is input.

Source: derived here.
-/
theorem restricted_kernel_coefficient_noninjective :
    ¬ Function.Injective (Ext.sourceKernelCoefficient (firstRetract.map F) 0
      (F.map doubleTarget)) := by
  intro h
  apply restricted_doubleKernel_nonzero
  apply h
  rw [restricted_doubleKernel_killed, map_zero]

/-- **The same actual noninvertible target change is semilinear in every Ext degree.**
For source coefficient `a` and any actual class `ξ`, the canonical exact/source/target
change has scalar \(\chi^{op}(a)\), even though the target map is noninjective.

Source: derived here.
-/
theorem actual_noninvertible_change_semilinear (n : ℕ) (a : (End V)ᵐᵒᵖ)
    (ξ : Ext.SourceEnd.object V n W) :
    (show Ext.SourceEnd.object (F.obj V) n (F.obj W) from
      ((show Ext.{0} V W n from a • ξ).mapExactFunctor F).comp
        (Ext.mk₀ (F.map doubleTarget)) (add_zero n)) =
      χ.op a • (show Ext.SourceEnd.object (F.obj V) n (F.obj W) from
        ((show Ext.{0} V W n from ξ).mapExactFunctor F).comp
          (Ext.mk₀ (F.map doubleTarget)) (add_zero n)) := by
  have hu (b : End V) : (χ b).asHom ≫ 𝟙 (F.obj V) =
      𝟙 (F.obj V) ≫ F.map b.asHom := by
    rw [Category.comp_id, Category.id_comp] <;> rfl
  have h := Ext.CoefficientInterchange.native_change_semilinear F
    (RingHom.id (End V)) (RingHom.id (End (F.obj V))) χ
    (𝟙 (F.obj V)) (F.map doubleTarget) hu n a ξ
  change (show Ext.SourceEnd.object (F.obj V) n (F.obj W) from
    ((Ext.mk₀ (𝟙 (F.obj V))).comp
      (show Ext.{0} V W n from a • ξ).mapExactFunctor F (zero_add n)).comp
      (Ext.mk₀ (F.map doubleTarget)) (add_zero n)) = _ at h
  simpa only [Ext.mk₀_id_comp] using h

end MathlibExtTest.SemilinearZModFour
