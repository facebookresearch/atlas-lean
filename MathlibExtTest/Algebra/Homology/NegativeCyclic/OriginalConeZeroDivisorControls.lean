/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConeTriangle
public import
  MathlibExtTest.Algebra.Homology.NegativeCyclic.OriginalConnectingCochainIntegerAndModSix

/-!
# Actual cone-coordinate zero-divisor controls

For the original two-term mixed complex over $\mathbb Z/6$, the actual
native shifted B morphism sends the upper coefficient three to the
nonzero leading completed element. The original cone coordinate chart
keeps that element in its $A$ coordinate. Scalar two kills it, while the
original B cochain and the element are nonzero.

The controls use the actual cone terms and the original B cochain. They
do not supply a cone comparison or a desired homology isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open CochainComplex.NegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open NegativeCyclicIntegerAndModSix OriginalConnectingCochainIntegerAndModSix

namespace OriginalConeZeroDivisorControls

local notation "k" => ZMod 6
local notation "G" => coefficientMixed k
local notation "S" => negativeColumnSequence G.weight 0 G.epsilon G.closed G.square
local notation "A" => S.X₁
local notation "C₋" => originalConnectingConeShift G.weight 0 G.epsilon G.closed G.square
local notation "e" n => originalConnectingConeShiftTermIso G.weight 0 G.epsilon G.closed G.square n

/-- **Original nonzero tail element in the actual cone coordinates.**

For the original two-term mixed complex over $k=\mathbb Z/6$, let
$\ell_3\in A^0$ be the original leading element. The actual shifted cone
element $z_3\in C_B[-1]^0$ is the inverse native term chart applied to
$(0,\ell_3)\in Q^0\oplus A^0$.

Source: derived here. -/
def coneThree : C₋.X 0 :=
  (e 0).inv (biprod.inr (leadingElement k 3))

/-- **Actual native first-coordinate readout of the cone element.**

For the original actual cone element $z_3$, the native unsigned term chart
satisfies $\pi_Qe_0(z_3)=0$, retaining its zero quotient coordinate.

Source: derived here. -/
theorem coneThree_fst : biprod.fst ((e 0).hom coneThree) = 0 := by
  have h := congrArg (fun f => f (biprod.inr (leadingElement k 3))) (e 0).inv_hom_id
  change (e 0).hom coneThree = biprod.inr (leadingElement k 3) at h
  rw [h]
  exact congrArg (fun f => f (leadingElement k 3)) (biprod.inr_fst)

/-- **Actual native tail-coordinate readout of the cone element.**

For the original actual cone element $z_3$, the native unsigned term chart
satisfies $\pi_Ae_0(z_3)=\ell_3$, retaining its original leading tail element.

Source: derived here. -/
theorem coneThree_snd : biprod.snd ((e 0).hom coneThree) = leadingElement k 3 := by
  have h := congrArg (fun f => f (biprod.inr (leadingElement k 3))) (e 0).inv_hom_id
  change (e 0).hom coneThree = biprod.inr (leadingElement k 3) at h
  rw [h]
  exact congrArg (fun f => f (leadingElement k 3)) (biprod.inr_snd)

/-- **Nonzero original leading tail element.**

For the original mixed complex over $\mathbb Z/6$, the leading element
$\ell_3\in A^0$ is nonzero, detected by its original column-zero coefficient.

Source: derived here. -/
theorem leadingThree_ne_zero : leadingElement k 3 ≠ 0 := by
  intro hzero
  have h := congrArg (fun y => (negativeCyclicTermIso G 0 0).hom y 0) hzero
  rw [leadingElement_term, map_zero] at h
  have h3 : (3 : k) ≠ 0 := by decide
  apply h3
  simpa [leadingCoefficients] using h

/-- **Nonzero actual original cone element.**

For the actual native cone element $z_3$, the exact tail-coordinate readout
is $\ell_3\ne0$. Therefore $z_3\ne0$ in the original cone term.

Source: derived here. -/
theorem coneThree_ne_zero : coneThree ≠ 0 := by
  intro hzero
  have h := coneThree_snd
  rw [hzero, map_zero, map_zero] at h
  exact leadingThree_ne_zero h.symm

/-- **Original leading tail element killed by the zero divisor two.**

For the original mixed complex over $\mathbb Z/6$, the actual leading
element satisfies $2\ell_3=\ell_{2\cdot3}=\ell_0=0$.

Source: derived here. -/
theorem leadingThree_two_killed : (2 : ℤ) • leadingElement k 3 = 0 := by
  rw [← leadingElement_zsmul]
  have hzero : (2 : ℤ) • (3 : k) = 0 := by norm_num
  rw [hzero, leadingElement_zero]

/-- **Actual original cone element killed by the zero divisor two.**

For the same nonzero native cone element $z_3$, the original inverse chart
and biproduct inclusion are linear, so $2z_3=0$ follows from $2\ell_3=0$.

Source: derived here. -/
theorem coneThree_two_killed : (2 : ℤ) • coneThree = 0 := by
  change (2 : ℤ) • (e 0).inv (biprod.inr (leadingElement k 3)) = 0
  rw [← map_zsmul, ← map_zsmul, leadingThree_two_killed, map_zero, map_zero]

/-- **Actual original B-cochain zero-divisor control.**

For the original two-term mixed complex over $\mathbb Z/6$, the actual
B cochain is nonzero, $z_3\ne0$, and scalar two kills $z_3$ in the
actual native cone coordinates. These are the original model and maps.

Source: derived here. -/
theorem originalConeZeroDivisorControl :
    coefficientBMorphism k ≠ 0 ∧ coneThree ≠ 0 ∧ (2 : ℤ) • coneThree = 0 :=
  ⟨modSixBMorphismControl, coneThree_ne_zero, coneThree_two_killed⟩

end OriginalConeZeroDivisorControls
