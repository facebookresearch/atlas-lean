/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionKernelCokernelBridgeCharts
public import MathlibExt.Algebra.Homology.NativeKernelCokernelPolynomialInverse
public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
# A genuine nonflat integral two-action module has an invertible original bridge

The module ZMod6 carries scalar-three and scalar-five actions.
Its original selected defect is scalar two, which satisfies d²+d=0.
The native bridge inverse is therefore earned on a nonflat integral module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ModSixTwoActionBridge

open CategoryTheory CategoryTheory.Limits
open MathlibExt.KernelCokernelBridge MathlibExt.ProductActionScalar

local notation "P" => Multiplicative ℕ × Multiplicative ℕ
local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)

/-- **Natural scalar powers give the original pair-action homomorphism.**
For \(V=\mathbb Z/6\) as an integral module, the actual action coefficient is
\(\rho(m,n)=(3^m5^n)\mathrm{id}_V\), using native powers and the native endomorphism ring.
This construction assumes no additive coefficient-assignment law.

Source: derived here.
-/
def scalarPower : P →* End (ModuleCat.of ℤ (ZMod 6)) :=
  (Nat.castRingHom (End (ModuleCat.of ℤ (ZMod 6)))).toMonoidHom.comp
    ((powersHom ℕ 3).coprod (powersHom ℕ 5))

/-- **The original two-action integral module is the actual scalar-power representation.**
Let \(X\) have underlying module \(\mathbb Z/6\) and original action
\(\rho(m,n)=3^m5^n\). The first and second monoid actions are both retained.

Source: derived here.
-/
def X : Action (ModuleCat ℤ) P where
  V := ModuleCat.of ℤ (ZMod 6)
  ρ := scalarPower

/-- **The selected first generator acts by actual scalar three.**
For \(g=1\in\mathbb N\), one has \(\rho(g,1)=3\mathrm{id}_X\) in the native
endomorphism ring of the original module \(X.V=\mathbb Z/6\).

Source: derived here.
-/
theorem first_generator : X.ρ (g, 1) = 3 := by
  simp [X, scalarPower, powersHom_apply, MonoidHom.coprod_apply]

/-- **The independent second generator acts by actual scalar five.**
For the same original \(X\), \(\rho(1,g)=5\mathrm{id}_X\), preserving the
second action independently of the selected scalar-three defect.

Source: derived here.
-/
theorem second_generator : X.ρ (1, g) = 5 := by
  simp [X, scalarPower, powersHom_apply, MonoidHom.coprod_apply]

/-- **The original selected action defect is a native action morphism.**
For the central generator \(g\) of \(\mathbb N\), define \(d=\rho(g,1)-1\)
on the original two-action module. Its underlying map is scalar two.

Source: derived here.
-/
def d : X ⟶ X := firstLoopActionDefect g (fun m => mul_comm _ _) X

/-- **Every original defect value is twice its original residue.**
For \(x\in\mathbb Z/6\), the actual native underlying map satisfies
\(d(x)=2x\). The statement uses the original residue and scalar action.

Source: derived here.
-/
theorem d_value (x : ZMod 6) : d.hom x = 2 * x := by
  rw [d, firstLoopActionDefect_hom, first_generator]
  change (3 : ℕ) • x - x = 2 * x
  fin_cases x <;> decide

/-- **The actual selected defect satisfies the original polynomial relation.**
On the original \(X\), \(d^2+d=0\), since \(4x+2x=6x=0\) for every
\(x\in\mathbb Z/6\). The relation is proved on the actual action morphism.

Source: derived here.
-/
theorem d_polynomial : d ≫ d + d = 0 := by
  apply Action.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change d.hom (d.hom x) + d.hom x = 0
  rw [d_value, d_value]
  fin_cases x <;> decide

/-- **The native bridge is invertible on this actual nonflat integral module.**
The verified relation \(d^2+d=0\) gives the original native isomorphism
\(\ker d\simeq\mathrm{coker}\,d\), with forward map \(\iota_d\pi_d\).
Neither flatness nor a desired-isomorphism premise is assumed.

Source: derived here.
-/
def actualBridgeIso : kernel d ≅ cokernel d := polynomialBridgeIso d d_polynomial

/-- **The earned isomorphism retains the original bridge map.**
For the preceding original \(d\), its actual forward map is
\(\beta_d=\iota_d\pi_d\), rather than a different carrier-level equivalence.

Source: derived here.
-/
theorem actualBridgeIso_hom : actualBridgeIso.hom = nativeBridge d := rfl

/-- **The original scalar-two defect is nonzero.**
At the original unit \(1\in\mathbb Z/6\), one has \(d(1)=2\ne0\).
Thus the original action morphism \(d\) is nonzero.

Source: derived here.
-/
theorem d_nonzero : d ≠ 0 := by
  intro h
  have hx := congrArg (fun f : X ⟶ X => f.hom (1 : ZMod 6)) h
  change d.hom (1 : ZMod 6) = 0 at hx
  rw [d_value] at hx
  exact (by decide : (2 : ZMod 6) ≠ 0) (by simpa using hx)

/-- **The original scalar-two coefficient is not monic.**
The actual original residue \(3\ne0\) satisfies \(d(3)=d(0)=0\).
This witnesses nonmonicity of \(d\), even though its kernel-to-cokernel bridge is invertible.

Source: derived here.
-/
theorem d_not_mono : ¬ Mono d := by
  intro h
  letI := h
  have hm : Mono d.hom := inferInstance
  have hi := (ModuleCat.mono_iff_injective d.hom).mp hm
  have hx : d.hom (3 : ZMod 6) = d.hom 0 := by rw [d_value, d_value]; decide
  exact (by decide : (3 : ZMod 6) ≠ 0) (hi hx)

end MathlibExtTest.ModSixTwoActionBridge
