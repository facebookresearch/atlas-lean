/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.ModSixTwoActionBridgeData
public import MathlibExt.Algebra.Homology.NativeBridgeCoefficientVanishing

/-!
# The invertible native bridge retains actual residue-three and unit classes

The original native kernel element has residue three and the quotient
unit class is nonzero. The bridge takes the former to the latter.
The original scalar-two coefficient is still nonzero and nonmonic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ModSixTwoActionBridge

open CategoryTheory CategoryTheory.Limits
open MathlibExt.KernelCokernelBridge MathlibExt.ProductActionScalar

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)

/-- **The original residue three is a native kernel element.**
For the preceding \(X=\mathbb Z/6\), selected generator \(g\), and actual
\(d(x)=2x\), the original module kernel chart carries \(3\) to \(k_3\in\ker d\).
Membership is proved by the actual equation \(2\cdot3=0\).

Source: derived here.
-/
def kernelThree : (kernel d).V :=
  (productActionKernelModuleChart g (fun m => mul_comm _ _) X).inv
    ⟨(3 : ZMod 6), by change d.hom (3 : ZMod 6) = 0; rw [d_value]; decide⟩

/-- **The native kernel element retains the original residue three.**
The actual native inclusion satisfies \(\iota_d(k_3)=3\in\mathbb Z/6\),
with the original kernel object and residue representative unchanged.

Source: derived here.
-/
theorem kernelThree_value : (kernel.ι d).hom kernelThree = (3 : ZMod 6) :=
  productActionKernelModuleChart_inverse_value g (fun m => mul_comm _ _) X _

/-- **The original native kernel element is nonzero.**
Since its actual inclusion value is \(3\ne0\) in \(\mathbb Z/6\),
the original element \(k_3\) is nonzero in the native kernel object.

Source: derived here.
-/
theorem kernelThree_nonzero : kernelThree ≠ 0 := by
  intro h
  have hx : (3 : ZMod 6) = 0 := by rw [← kernelThree_value, h]; simp
  exact (by decide : (3 : ZMod 6) ≠ 0) hx

/-- **The original unit residue defines its actual native quotient class.**
For the original selected defect \(d\), let \(q_1=\pi_d(1)\) in its actual
native cokernel. The original class map and unit representative are retained.

Source: derived here.
-/
def quotientOne : (cokernel d).V := (cokernel.π d).hom (1 : ZMod 6)

/-- **Scalar two never maps an original residue to the unit.**
For every \(x\in\mathbb Z/6\), the actual equation \(d(x)=2x\) gives
\(d(x)\ne1\). This is the original range obstruction, checked on its six residues.

Source: derived here.
-/
theorem unit_not_in_range : (1 : ZMod 6) ∉ d.hom.hom.range := by
  rintro ⟨x, hx⟩
  change d.hom x = (1 : ZMod 6) at hx
  rw [d_value] at hx
  have hn : (2 : ZMod 6) * x ≠ 1 := by fin_cases x <;> decide
  exact hn hx

/-- **The original native quotient unit is nonzero.**
The actual cokernel chart sends \(q_1\) to the original class \([1]\),
which is nonzero because \(1\notin\mathrm{range}\,d\).

Source: derived here.
-/
theorem quotientOne_nonzero : quotientOne ≠ 0 := by
  intro h
  have hv := congrArg
    (fun q => (productActionCokernelModuleChart g (fun m => mul_comm _ _) X).hom q) h
  change (productActionCokernelModuleChart g (fun m => mul_comm _ _) X).hom
    ((cokernel.π d).hom (1 : ZMod 6)) = 0 at hv
  rw [productActionCokernelModuleChart_value] at hv
  exact unit_not_in_range (Submodule.Quotient.mk_eq_zero.mp hv)

/-- **The actual native bridge carries residue three to the original unit class.**
For \(k_3,q_1\) above, \(\beta_d(k_3)=q_1\). The original representatives
agree modulo the actual range because \(3-1=2=d(1)\).

Source: derived here.
-/
theorem bridge_kernelThree : (nativeBridge d).hom kernelThree = quotientOne := by
  change (cokernel.π d).hom ((kernel.ι d).hom kernelThree) = (cokernel.π d).hom 1
  rw [kernelThree_value]
  have hd1 : (cokernel.π d).hom (2 : ZMod 6) = 0 := by
    have hc := congrArg (fun f : X ⟶ cokernel d => f.hom (1 : ZMod 6))
      (cokernel.condition d)
    change (cokernel.π d).hom (d.hom (1 : ZMod 6)) = 0 at hc
    simpa only [d_value, mul_one] using hc
  have hthree : (3 : ZMod 6) = 2 + 1 := by decide
  rw [hthree, map_add, hd1, zero_add]

/-- **The constructed native inverse returns the original residue-three kernel element.**
For the earned original bridge isomorphism, its inverse satisfies
\(\gamma_d(q_1)=k_3\). This follows from the actual value \(\beta_d(k_3)=q_1\)
and the native inverse identity, retaining both original objects.

Source: derived here.
-/
theorem inverse_quotientOne : actualBridgeIso.inv.hom quotientOne = kernelThree := by
  have hs := congrArg (fun f : kernel d ⟶ kernel d => f.hom kernelThree)
    actualBridgeIso.hom_inv_id
  change actualBridgeIso.inv.hom (actualBridgeIso.hom.hom kernelThree) = kernelThree at hs
  rw [actualBridgeIso_hom, bridge_kernelThree] at hs
  exact hs

/-- **The original nonzero coefficient is invisible on both native boundary objects.**
For this actual \(d\ne0\), the native induced maps \(K(d),Q(d)\) are zero
by the original kernel and quotient equations, even though \(\beta_d\) is an isomorphism.
This tests faithfulness on actual ambient coefficients, rather than assuming it.

Source: derived here.
-/
theorem original_coefficient_boundary_failure :
    d ≠ 0 ∧ kernel.map d d d d (by rfl) = 0 ∧ cokernel.map d d d d (by rfl) = 0 :=
  ⟨d_nonzero, nativeKernel_defectCoefficient_zero d, nativeCokernel_defectCoefficient_zero d⟩

/-- **The invertible original bridge has a nonzero concrete value.**
The actual value \(\beta_d(k_3)=q_1\ne0\) witnesses that the original
kernel-to-cokernel morphism is nonzero, independently of the inverse construction.

Source: derived here.
-/
theorem bridge_nonzero : nativeBridge d ≠ 0 := by
  intro h
  have hx := congrArg (fun f : kernel d ⟶ cokernel d => f.hom kernelThree) h
  change (nativeBridge d).hom kernelThree = 0 at hx
  rw [bridge_kernelThree] at hx
  exact quotientOne_nonzero hx

/-- **The independent second action remains nontrivial on the original ambient module.**
The original second generator acts by scalar five, which is not identity
since \(5\cdot1\ne1\). The inequality uses the actual original residue value.

Source: derived here.
-/
theorem second_action_ambient_nontrivial :
    (X.ρ (1, g)).asHom (1 : ZMod 6) ≠ (1 : ZMod 6) := by
  rw [second_generator]
  change (5 : ℕ) • (1 : ZMod 6) ≠ 1
  decide

end MathlibExtTest.ModSixTwoActionBridge
