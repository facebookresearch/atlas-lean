/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftCompletionClass
public import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Genuine nonzero two-annihilated class of the completed direct-sum shift

Over $k=\mathbb Z/6$, the original direct-sum shift completion has the
actual native degree-zero class of the constant upper vector $(3e_0)_N$.
Finite support proves this class is nonzero, while multiplication by two
kills it because $2\cdot3=0$ in the coefficient ring.

These are the original completed cochain and canonical homology class.
Their later identification with the graded-mixed negative-cyclic model
and the original raw-kernel sequence is a separate comparison theorem.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CochainComplex.NegativeCyclic

/-- **Actual original nonzero coefficient in the six-element ring.**

The coefficient $3$ is nonzero in $\mathbb Z/6$. This is the original
coefficient used in the completed upper vector, rather than a nonzero
homology assumption.

Source: derived here. -/
theorem directSumShiftCompletionModSix_three_ne_zero : (3 : ZMod 6) ≠ 0 := by
  norm_num

/-- **Genuine nonzero completed direct-sum shift homology class.**

The canonical native degree-zero class of $(3e_0)_N$ is nonzero.
Its nonvanishing follows from the actual finite-support obstruction to
an incoming completed-differential preimage.

Source: derived here. -/
theorem directSumShiftCompletionModSix_class_three_ne_zero :
    directSumShiftCompletionCoefficientClass (ZMod 6) 3 ≠ 0 :=
  directSumShiftCompletionCoefficientClass_ne_zero (ZMod 6) 3
    directSumShiftCompletionModSix_three_ne_zero

/-- **Original scalar two kills the genuine completed coefficient class.**

Multiplication by two annihilates the actual nonzero class because
$2\cdot3=0$ in $\mathbb Z/6$ and the canonical native class map is
linear on the original completed coefficient vectors.

Source: derived here. -/
theorem directSumShiftCompletionModSix_two_class_three :
    (2 : ℤ) • directSumShiftCompletionCoefficientClass (ZMod 6) 3 = 0 := by
  rw [directSumShiftCompletionCoefficientClass_zsmul]
  have h : (2 : ℤ) • (3 : ZMod 6) = 0 := by norm_num
  rw [h, directSumShiftCompletionCoefficientClass_zero]

/-- **Original scalar-two endomorphism has a nonzero kernel element.**

The actual completed homology module contains the nonzero coefficient
class $c_3$ and satisfies $2c_3=0$. Thus the original scalar-two action
is not injective, with an explicit element in its kernel.

Source: derived here. -/
theorem directSumShiftCompletionModSix_two_not_injective :
    ¬ Function.Injective (fun x : (directSumShiftCompletionComplex (ZMod 6)).homology 0 =>
      (2 : ℤ) • x) := by
  intro h
  apply directSumShiftCompletionModSix_class_three_ne_zero
  exact h (directSumShiftCompletionModSix_two_class_three.trans (smul_zero _).symm)

end CochainComplex.NegativeCyclic
