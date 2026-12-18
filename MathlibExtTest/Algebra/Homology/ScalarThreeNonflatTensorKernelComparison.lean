/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.ScalarThreeExactCoefficientFunctorControls
public import MathlibExt.Algebra.Homology.ActionSelectedLoopCoefficientFunctorComparisons
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# An actual additive nonflat tensor coefficient functor fails the selected-loop kernel comparison

The source integer selected-loop kernel is zero. The actual tensor
coefficient functor has a target kernel containing the original nonzero
tensor four. Its native parameter-kernel comparison is not epic or invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ScalarThreeAction

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open MathlibExt.ActionCentralLoop MathlibExt.OperatorDiagram

local notation "M" => Multiplicative ℕ
local notation "g" => Multiplicative.ofAdd 1
local notation "U" => Action.forget (ModuleCat.{0} ℤ) M
local notation "θ" => (selectedLoopDefectFamily g : U ⟶ U)

/-- **The actual coefficient functor is tensoring with the original torsion module.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

Let \(H=(\mathbb Z/8)\otimes_{\mathbb Z}-\) be the native module tensor-left functor.
It is additive by native monoidal preadditivity; kernel preservation is not assumed.

Source: derived here.
-/
def H : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorLeft (ModuleCat.of ℤ (ZMod 8))

/-- **The native torsion tensor coefficient functor is actually additive.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

For the original \(H\), its maps preserve addition by the native
\(\mathbb Z\)-module monoidal preadditivity instance.

Source: derived here.
-/
instance H_additive : H.Additive := by dsimp [H]; infer_instance

/-- **The original integer selected-loop parameter kernel is a zero object.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

For \(X\) with \(D_g(X)=2\,\mathrm{id}_{\mathbb Z}\), the actual parameter
kernel chart has zero carrier. Its native source object is therefore zero.

Source: derived here.
-/
theorem integerSelectedKernel_isZero : IsZero ((kernel θ).obj integerAction) := by
  let E := kernelElementChart U θ integerAction
  have hK : IsZero (ModuleCat.of ℤ (θ.app integerAction).hom.ker) := by
    apply IsZero.iff_id_eq_zero.mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply Subtype.ext
    have hq := q.property
    change (θ.app integerAction).hom (q : ℤ) = 0 at hq
    rw [integerAction_defect] at hq
    change (2 : ℤ) * (q : ℤ) = 0 at hq
    have hv : (q : ℤ) = 0 := by omega
    exact hv
  apply IsZero.iff_id_eq_zero.mpr
  apply (cancel_mono E.hom).mp
  simp only [Category.id_comp, zero_comp]
  exact hK.eq_of_tgt _ _

/-- **The actual target tensor contains the original tensor four.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

In \(H(X.V)=(\mathbb Z/8)\otimes\mathbb Z\), put \(w=4\otimes1\).
This is an original tensor of the native coefficient module and the integer carrier.

Source: derived here.
-/
def tensorFour : H.obj integerAction.V := (4 : ZMod 8) ⊗ₜ[ℤ] (1 : ℤ)

/-- **The original target tensor four is nonzero.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

The native right-unit chart sends \(w\) to \(4\ne0\) in \(\mathbb Z/8\),
so \(w\ne0\) in the actual tensor carrier.

Source: derived here.
-/
theorem tensorFour_nonzero : tensorFour ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.rid ℤ (ZMod 8)) h
  simp only [tensorFour, TensorProduct.rid_tmul, one_smul, map_zero] at hv
  exact (by decide : (4 : ZMod 8) ≠ 0) hv

/-- **The actual mapped selected-loop defect kills the original tensor four.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

For \(H(D_g(X))=1\otimes2\), the actual tensor satisfies \(H(D_g(X))(w)=0\),
because the original right-unit value is \(2\cdot4=0\) in \(\mathbb Z/8\).

Source: derived here.
-/
theorem mappedDefect_tensorFour_zero : H.map (θ.app integerAction) tensorFour = 0 := by
  rw [integerAction_defect]
  apply (TensorProduct.rid ℤ (ZMod 8)).injective
  change (TensorProduct.rid ℤ (ZMod 8))
    ((((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor (ZMod 8)) tensorFour) =
      (TensorProduct.rid ℤ (ZMod 8)) 0
  simp only [tensorFour, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero]
  change (2 : ℤ) • (4 : ZMod 8) = 0
  decide

/-- **The original killed tensor defines an actual target parameter-kernel element.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

The native target kernel chart for the mapped defect gives the element
\(q_4=\kappa^{-1}(w)\) in \(\ker(H(D_g))_X\), retaining the original tensor witness.

Source: derived here.
-/
def tensorKernelFour : (kernel (whiskerRight θ H)).obj integerAction :=
  (kernelElementChart (U ⋙ H) (whiskerRight θ H) integerAction).inv
    ⟨tensorFour, by
      change H.map (θ.app integerAction) tensorFour = 0
      exact mappedDefect_tensorFour_zero⟩

/-- **The native target inclusion retains the original tensor four.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

For \(q_4\) above, the actual inclusion reads
\((\iota_{H(D_g)})_X(q_4)=w\), on the original native tensor carrier.

Source: derived here.
-/
theorem tensorKernelFour_value :
    (kernel.ι (whiskerRight θ H)).app integerAction tensorKernelFour = tensorFour :=
  kernelElementChart_inverse_value (U ⋙ H) (whiskerRight θ H) integerAction _

/-- **The actual target parameter-kernel element is nonzero.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

The original value equation and \(w\ne0\) give \(q_4\ne0\) in the actual
native kernel object, without an abstract dimension or support assumption.

Source: derived here.
-/
theorem tensorKernelFour_nonzero : tensorKernelFour ≠ 0 := by
  intro h
  have hv := congrArg ((kernel.ι (whiskerRight θ H)).app integerAction) h
  rw [tensorKernelFour_value, map_zero] at hv
  exact tensorFour_nonzero hv

/-- **The actual additive coefficient kernel comparison is not surjective.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

Its source \(H((\ker D_g)_X)\) is zero by the native additive functor law,
but the target has the retained \(q_4\ne0\). Thus the original comparison misses that element.

Source: derived here.
-/
theorem tensorKernelComparison_not_surjective :
    ¬ Function.Surjective ((actionSelectedLoopKernelComparison H g).app integerAction) := by
  intro h
  obtain ⟨q, hq⟩ := h tensorKernelFour
  have hZ : IsZero (H.obj ((kernel θ).obj integerAction)) := H.map_isZero
      integerSelectedKernel_isZero
  have hq0 : q = 0 := congrArg (fun f : H.obj ((kernel θ).obj integerAction) ⟶
    H.obj ((kernel θ).obj integerAction) => f q) (hZ.eq_of_src (𝟙 _) 0)
  rw [hq0, map_zero] at hq
  exact tensorKernelFour_nonzero hq.symm

/-- **The actual coefficient kernel comparison fails to be an isomorphism.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

An isomorphism of the native comparison families would make its original
integer-action component epic and surjective, contrary to the retained \(q_4\) obstruction.

Source: derived here.
-/
theorem tensorKernelComparison_not_isIso : ¬ IsIso (actionSelectedLoopKernelComparison H g) := by
  intro h
  letI := h
  exact tensorKernelComparison_not_surjective
    ((ModuleCat.epi_iff_surjective ((actionSelectedLoopKernelComparison H g).app integerAction)).mp
      inferInstance)

end MathlibExtTest.ScalarThreeAction
