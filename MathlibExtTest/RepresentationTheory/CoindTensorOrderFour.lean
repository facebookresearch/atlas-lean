/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Tactic.NormNum
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CorestrictionCupProjection
public import MathlibExtTest.RepresentationTheory.SchreierOrderFourTransfer

/-!
# **Original nonzero coinduction tensor norm and a zero-divisor coefficient square**

Keep the published \(C_4\), order-two subgroup \(H\), and right transversal \(T=\{1,u\}\).
Over \(k=\mathbf Z/4\mathbf Z\), use the original trivial representation \(A=k\).
The native restriction/coinduction unit gives the constant coinduced vector \(1\),
whose original finite-index trace is \(2\). The actual tensor norm projection of
\(1\otimes1\) is \(1\otimes2\), detected as nonzero by the existing tensor unitor.
The nonidentity coefficient map \(2\,1_A\) gives two equal original routes, both
detected as zero, with the same group, coefficients, maps, and norm.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep groupCohomology SchreierOrderFour
open scoped TensorProduct

namespace CoindTensorOrderFour

local instance : DecidableRel (QuotientGroup.rightRel H) := Classical.decRel _

/-- **The original modular trivial coefficient object.**
The actual \(C_4\)-representation is \(A=\mathbf Z/4\mathbf Z\) with its trivial action.

Source: derived here. -/
abbrev A : Rep (ZMod 4) G := Rep.trivial (ZMod 4) G (ZMod 4)

/-- **The original unit supplies a coinduced vector of one.**
This is the actual \(\eta_A(1)\in\operatorname{Coind}_H^{C_4}\operatorname{Res}_H A\).

Source: derived here. -/
def unitOne : coind H.subtype (res H.subtype A) :=
  ((resCoindAdjunction.{0} (ZMod 4) H.subtype).unit.app A).hom (1 : ZMod 4)

/-- **The actual unit coinduced vector is constant.**
For every \(g\in C_4\), its original coefficient value is \(1\).

Source: derived here. -/
theorem unitOne_apply (g : G) : unitOne.val g = (1 : ZMod 4) := by
  change A.ρ g 1 = 1
  rfl

/-- **The original finite-index trace of the actual unit vector is two.**
The two original transversal terms give \(\nu_A(\eta_A(1))=2\in\mathbf Z/4\mathbf Z\).

Source: derived here. -/
theorem norm_unitOne : ((coindResAdjunction (ZMod 4) H).counit.app A).hom unitOne = 2 := by
  classical
  letI : Fintype (T : Set G) := @Fintype.ofFinite (T : Set G) T.2.finite_right
  rw [coindResCounit_apply_rightTransversal A T, SchreierOrderFourTransfer.transversal_univ]
  simp [unitOne_apply, A, Rep.trivial, Representation.trivial_apply,
    tOne, tU, u]

/-- **The actual tensor trace map uses the original projection and norm.**
The map \(A\otimes\operatorname{Coind}\operatorname{Res}A\to A\otimes A\)
is the original tensor projection, tensor restriction and finite-index counit.

Source: derived here. -/
def tensorTrace : A ⊗ coind H.subtype (res H.subtype A) ⟶ A ⊗ A :=
  coindTensorProjection H A (res H.subtype A) ≫
    coindMap H.subtype (resTensorIso H.subtype A A).hom ≫
    (coindResAdjunction (ZMod 4) H).counit.app (A ⊗ A)

/-- **The actual tensor trace has its original nonzero tensor value.**
The given source vector satisfies \(\operatorname{tensorTrace}(1\otimes\eta(1))=1\otimes2\).

Source: derived here. -/
theorem tensorTrace_one : tensorTrace.hom ((1 : ZMod 4) ⊗ₜ[ZMod 4] unitOne) =
    (1 : ZMod 4) ⊗ₜ[ZMod 4] (2 : ZMod 4) := by
  rw [tensorTrace, coindTensorProjection_norm_tmul H A A T, norm_unitOne]

/-- **The original tensor unitor detects the trace value as nonzero.**
The actual value \(1\otimes2\) is sent to \(2\ne0\) by the existing \(k\otimes_k k\cong k\).

Source: derived here. -/
theorem tensorTrace_one_detect :
    TensorProduct.lid (ZMod 4) (ZMod 4)
      (tensorTrace.hom ((1 : ZMod 4) ⊗ₜ[ZMod 4] unitOne)) = 2 := by
  rw [tensorTrace_one, TensorProduct.lid_tmul]
  norm_num

/-- **The original tensor trace is a nonzero coefficient morphism.**
The displayed source vector has the nonzero unitor image \(2\).

Source: derived here. -/
theorem tensorTrace_ne_zero : tensorTrace ≠ 0 := by
  intro h
  have ht := congrArg (fun m => TensorProduct.lid (ZMod 4) (ZMod 4)
    (m.hom ((1 : ZMod 4) ⊗ₜ[ZMod 4] unitOne))) h
  rw [tensorTrace_one_detect] at ht
  norm_num at ht

/-- **The actual nonidentity modular coefficient morphism.**
The original coefficient map is \(f=2\,1_A\).

Source: derived here. -/
def coefficientTwo : A ⟶ A := (2 : ZMod 4) • 𝟙 A

/-- **The original coefficient map sends one to two.**
The given coefficient morphism satisfies \(f(1)=2\).

Source: derived here. -/
theorem coefficientTwo_one : coefficientTwo.hom (1 : ZMod 4) = 2 := by
  change (2 : ZMod 4) • (1 : ZMod 4) = 2
  norm_num

/-- **The original coefficient map is nonidentity.**
Its actual value on \(1\) is \(2\), distinct from \(1\) in \(\mathbf Z/4\mathbf Z\).

Source: derived here. -/
theorem coefficientTwo_ne_identity : coefficientTwo ≠ 𝟙 A := by
  intro h
  have ht := congrArg (fun m => m.hom (1 : ZMod 4)) h
  rw [coefficientTwo_one] at ht
  norm_num at ht

/-- **The original two coefficient routes through tensor trace agree.**
The actual maps satisfy \((f\otimes1)\gg\operatorname{tensorTrace}=
\operatorname{tensorTrace}\gg(f\otimes1)\).

Source: derived here. -/
theorem tensorTrace_coefficient_square :
    (coefficientTwo ⊗ₘ 𝟙 (coind H.subtype (res H.subtype A))) ≫ tensorTrace =
      tensorTrace ≫ (coefficientTwo ⊗ₘ 𝟙 A) := by
  simpa only [tensorTrace, Rep.coindMap, Rep.hom_id] using
    coindTensorProjection_norm_naturality H T coefficientTwo (𝟙 A)

/-- **Both original coefficient routes are detected as zero on the displayed vector.**
After either route, the original unitor reads \(2\cdot2=0\) in \(\mathbf Z/4\mathbf Z\).

Source: derived here. -/
theorem tensorTrace_coefficient_route_detect :
    TensorProduct.lid (ZMod 4) (ZMod 4)
      (((coefficientTwo ⊗ₘ 𝟙 (coind H.subtype (res H.subtype A))) ≫ tensorTrace).hom
        ((1 : ZMod 4) ⊗ₜ[ZMod 4] unitOne)) = 0 := by
  rw [tensorTrace_coefficient_square]
  change TensorProduct.lid (ZMod 4) (ZMod 4)
    ((coefficientTwo ⊗ₘ 𝟙 A).hom (tensorTrace.hom
      ((1 : ZMod 4) ⊗ₜ[ZMod 4] unitOne))) = 0
  rw [tensorTrace_one]
  change TensorProduct.lid (ZMod 4) (ZMod 4)
    (coefficientTwo.hom (1 : ZMod 4) ⊗ₜ[ZMod 4] (2 : ZMod 4)) = 0
  rw [coefficientTwo_one, TensorProduct.lid_tmul]
  norm_num

end CoindTensorOrderFour
