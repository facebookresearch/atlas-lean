/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua, Avocado
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutIdeal
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Constructor
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The actual kernel of coefficient pushout

The quotient map sends the ambient projection kernel onto the quotient projection kernel.
It kills exactly the kernel of the total coordinate φ(m)+n. The two native additive
first-isomorphism comparisons therefore identify the quotient kernel with N. Multiplication
by quotient elements acts on this framing through the projection to S.

Products in the quotient kernel vanish after lifting to the ambient kernel. The native
cotangent constructor then gives the canonical S-action and the S-linear kernel framing.
No flatness or S-algebra structure on the original extending algebra is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
variable {M N : ModuleCat.{u} ↥S}

/-- The ambient kernel maps additively to the actual quotient projection kernel. -/
def pushoutKernelMap (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    ↥(projectionKernel (e.pushoutAmbientProj N)) →+
      ↥(projectionKernel (e.pushoutQuotientProj φ)) where
  toFun x :=
    ⟨(e.pushoutQuotientMk φ).hom x.val, by
      change (e.pushoutQuotientProj φ).hom ((e.pushoutQuotientMk φ).hom x.val) = 0
      rw [e.pushoutQuotientProj_mk]
      exact x.property⟩
  map_zero' := Subtype.ext ((e.pushoutQuotientMk φ).hom.map_zero)
  map_add' x y := Subtype.ext ((e.pushoutQuotientMk φ).hom.map_add x.val y.val)

/-- The kernel map has the literal quotient representative as its underlying value. -/
@[simp]
theorem pushoutKernelMap_val (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier)
    (x : ↥(projectionKernel (e.pushoutAmbientProj N))) :
    (e.pushoutKernelMap φ x).val = (e.pushoutQuotientMk φ).hom x.val := rfl

/-- Every quotient-kernel element has an actual ambient-kernel lift. -/
theorem pushoutKernelMap_surjective (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    Function.Surjective (e.pushoutKernelMap φ) := by
  intro y
  obtain ⟨x, hx⟩ := e.pushoutQuotientMk_surjective φ y.val
  have hx0 : (e.pushoutAmbientProj N).hom x = 0 := by
    calc
      _ = (e.pushoutQuotientProj φ).hom ((e.pushoutQuotientMk φ).hom x) :=
        (e.pushoutQuotientProj_mk φ x).symm
      _ = (e.pushoutQuotientProj φ).hom y.val :=
        congrArg (e.pushoutQuotientProj φ).hom hx
      _ = 0 := y.property
  exact ⟨⟨x, hx0⟩, Subtype.ext hx⟩

/-- The quotient kernel map kills exactly the total-zero coefficient coordinates. -/
theorem pushoutKernelMap_eq_zero_iff (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier)
    (x : ↥(projectionKernel (e.pushoutAmbientProj N))) :
    e.pushoutKernelMap φ x = 0 ↔ e.pushoutAmbientKernelSum φ x = 0 := by
  constructor
  · intro hx
    have hval : (e.pushoutQuotientMk φ).hom x.val = 0 := congrArg Subtype.val hx
    have hmem := (e.pushoutQuotientMk_eq_zero_iff φ x.val).mp hval
    obtain ⟨hx0, hsum⟩ := (e.mem_pushoutIdeal φ x.val).mp hmem
    exact hsum
  · intro hx
    apply Subtype.ext
    change (e.pushoutQuotientMk φ).hom x.val = 0
    exact (e.pushoutQuotientMk_eq_zero_iff φ x.val).mpr
      ((e.mem_pushoutIdeal φ x.val).mpr ⟨x.property, hx⟩)

/-- Both actual ambient-kernel maps have the same additive kernel. -/
theorem pushoutKernelMap_ker (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    (e.pushoutKernelMap φ).ker = (e.pushoutAmbientKernelSum φ).ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  exact e.pushoutKernelMap_eq_zero_iff φ x

/-- Native additive first-isomorphism maps identify the literal quotient kernel with N. -/
def pushoutKernelAddEquiv (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    ↥(projectionKernel (e.pushoutQuotientProj φ)) ≃+ N.carrier := by
  let β := e.pushoutKernelMap φ
  let σ := e.pushoutAmbientKernelSum φ
  let eβ := QuotientAddGroup.quotientKerEquivOfSurjective β
    (e.pushoutKernelMap_surjective φ)
  let eσ := QuotientAddGroup.quotientKerEquivOfSurjective σ
    (e.pushoutAmbientKernelSum_surjective φ)
  exact eβ.symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (e.pushoutKernelMap_ker φ)).trans eσ)

/-- The actual quotient framing reads the ambient total coordinate φ(m)+n. -/
@[simp]
theorem pushoutKernelAddEquiv_map (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier)
    (x : ↥(projectionKernel (e.pushoutAmbientProj N))) :
    e.pushoutKernelAddEquiv φ (e.pushoutKernelMap φ x) =
      e.pushoutAmbientKernelSum φ x := by
  let β := e.pushoutKernelMap φ
  let σ := e.pushoutAmbientKernelSum φ
  let eβ := QuotientAddGroup.quotientKerEquivOfSurjective β
    (e.pushoutKernelMap_surjective φ)
  let eσ := QuotientAddGroup.quotientKerEquivOfSurjective σ
    (e.pushoutAmbientKernelSum_surjective φ)
  change eσ (QuotientAddGroup.quotientAddEquivOfEq
    (e.pushoutKernelMap_ker φ) (eβ.symm (β x))) = σ x
  have hx : eβ (QuotientAddGroup.mk x) = β x := rfl
  rw [← hx, eβ.symm_apply_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

/-- Pure coefficients read as themselves in the earned quotient-kernel framing. -/
@[simp]
theorem pushoutKernelAddEquiv_inr (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (n : N.carrier) :
    e.pushoutKernelAddEquiv φ
        (e.pushoutKernelMap φ (e.pushoutAmbientKernelInr N n)) = n := by
  rw [e.pushoutKernelAddEquiv_map, e.pushoutAmbientKernelSum_inr]

/-- Products of quotient-kernel elements vanish after lifting them to the ambient kernel. -/
theorem pushoutQuotientKernel_mul_eq_zero (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier)
    (x y : ↥(projectionKernel (e.pushoutQuotientProj φ))) : x.val * y.val = 0 := by
  obtain ⟨x, rfl⟩ := e.pushoutKernelMap_surjective φ x
  obtain ⟨y, rfl⟩ := e.pushoutKernelMap_surjective φ y
  change (e.pushoutQuotientMk φ).hom x.val * (e.pushoutQuotientMk φ).hom y.val = 0
  rw [← map_mul, e.pushoutAmbientKernel_mul_eq_zero N x y, map_zero]

/-- The actual quotient projection has square-zero kernel. -/
theorem pushoutQuotientKernel_sqZero (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    projectionKernel (e.pushoutQuotientProj φ) *
        projectionKernel (e.pushoutQuotientProj φ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  refine Ideal.mul_le.mpr ?_
  intro x hx y hy
  exact Ideal.mem_bot.mpr (e.pushoutQuotientKernel_mul_eq_zero φ ⟨x, hx⟩ ⟨y, hy⟩)

/-- Multiplication in the quotient acts on the actual framing through its base projection. -/
theorem pushoutKernelAddEquiv_mul (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (a : ↥(e.pushoutQuotient φ))
    (x : ↥(projectionKernel (e.pushoutQuotientProj φ)))
    (h : a * x.val ∈ projectionKernel (e.pushoutQuotientProj φ)) :
    e.pushoutKernelAddEquiv φ ⟨a * x.val, h⟩ =
      (e.pushoutQuotientProj φ).hom a • e.pushoutKernelAddEquiv φ x := by
  obtain ⟨a₀, ha₀⟩ := e.pushoutQuotientMk_surjective φ a
  obtain ⟨x₀, hx₀⟩ := e.pushoutKernelMap_surjective φ x
  let z : ↥(projectionKernel (e.pushoutAmbientProj N)) :=
    ⟨a₀ * x₀.val, e.pushoutAmbient_mul_kernel_mem N a₀ x₀⟩
  have hx₀val : (e.pushoutQuotientMk φ).hom x₀.val = x.val :=
    congrArg Subtype.val hx₀
  have hβ : e.pushoutKernelMap φ z = ⟨a * x.val, h⟩ := by
    apply Subtype.ext
    change (e.pushoutQuotientMk φ).hom (a₀ * x₀.val) = a * x.val
    rw [map_mul, ha₀, hx₀val]
  have ha : (e.pushoutAmbientProj N).hom a₀ = (e.pushoutQuotientProj φ).hom a :=
    (e.pushoutQuotientProj_mk φ a₀).symm.trans
      (congrArg (e.pushoutQuotientProj φ).hom ha₀)
  calc
    _ = e.pushoutKernelAddEquiv φ (e.pushoutKernelMap φ z) :=
      congrArg (e.pushoutKernelAddEquiv φ) hβ.symm
    _ = e.pushoutAmbientKernelSum φ z := e.pushoutKernelAddEquiv_map φ z
    _ = (e.pushoutAmbientProj N).hom a₀ • e.pushoutAmbientKernelSum φ x₀ :=
      e.pushoutAmbientKernelSum_mul φ a₀ x₀
    _ = _ := by rw [ha, ← e.pushoutKernelAddEquiv_map φ x₀, hx₀]

/-- The additive framing intertwines the native quotient-ring action with the S-action on N. -/
theorem pushoutKernelAddEquiv_smul (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (a : ↥(e.pushoutQuotient φ))
    (x : ↥(projectionKernel (e.pushoutQuotientProj φ))) :
    e.pushoutKernelAddEquiv φ (a • x) =
      (e.pushoutQuotientProj φ).hom a • e.pushoutKernelAddEquiv φ x :=
  e.pushoutKernelAddEquiv_mul φ a x (a • x).property

/-- The native cotangent module makes the actual quotient-kernel framing S-linear. -/
def pushoutKernelLinearEquiv (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    letI := kernelModule (e.pushoutQuotientProj φ)
      (e.pushoutQuotientProj_surjective φ) (e.pushoutQuotientKernel_sqZero φ)
    ↥(projectionKernel (e.pushoutQuotientProj φ)) ≃ₗ[↥S] N.carrier :=
  kernelLinearEquivOfLiftCompatible (e.pushoutQuotientProj φ)
    (e.pushoutQuotientProj_surjective φ) (e.pushoutQuotientKernel_sqZero φ)
    (e.pushoutKernelAddEquiv φ) (e.pushoutKernelAddEquiv_smul φ)

/-- The earned S-action is multiplication by every actual lift of a base scalar. -/
theorem pushoutKernel_smul_eq_lift_mul (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    letI := kernelModule (e.pushoutQuotientProj φ)
      (e.pushoutQuotientProj_surjective φ) (e.pushoutQuotientKernel_sqZero φ)
    ∀ (s : ↥S) (x : ↥(projectionKernel (e.pushoutQuotientProj φ)))
      (a : ↥(e.pushoutQuotient φ)),
      (e.pushoutQuotientProj φ).hom a = s →
        ((s • x : ↥(projectionKernel (e.pushoutQuotientProj φ))) :
          ↥(e.pushoutQuotient φ)) = a * x.val :=
  kernelModule_smul_eq_lift_mul (e.pushoutQuotientProj φ)
    (e.pushoutQuotientProj_surjective φ) (e.pushoutQuotientKernel_sqZero φ)

end CommAlgCat.FramedSquareZeroExtension
