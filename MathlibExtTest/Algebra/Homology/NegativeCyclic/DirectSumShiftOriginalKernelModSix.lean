/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftOriginalKernelClass
public import MathlibExtTest.Algebra.Homology.NegativeCyclic.DirectSumShiftCompletionModSix

/-!
# Genuine nonzero scalar-two kernel class of the original mixed model

Over $\mathbb Z/6$, the actual original graded mixed negative-cyclic
model contains the nonzero comparison-kernel element with coefficient
three. Every finite-prefix $H^0$ is zero, while the earned completed
class is nonzero by the finite-support recurrence. Scalar two kills the
original kernel element because $2\cdot3=0$.

All comparisons are the earned original cochain maps and degree charts.
No nonzero kernel class, expected model, or derived-limit vanishing is
provided as an assumption.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CochainComplex.NegativeCyclic

/-- **Genuine nonzero kernel element of the actual original mixed model.**

The original native comparison kernel contains the actual class with
coefficient three, which is nonzero in the six-element coefficient ring.

Source: derived here. -/
theorem directSumShiftOriginalKernelModSix_three_ne_zero :
    directSumShiftOriginalKernelClass (ZMod 6) 3 ≠ 0 :=
  directSumShiftOriginalKernelClass_ne_zero (ZMod 6) 3
    directSumShiftCompletionModSix_three_ne_zero

/-- **Original scalar two kills the genuine nonzero comparison-kernel class.**

The actual original kernel class satisfies $2z_3=0$, retaining the same
mixed model, original finite-prefix comparison, and canonical kernel map.

Source: derived here. -/
theorem directSumShiftOriginalKernelModSix_two_three :
    (2 : ℤ) • directSumShiftOriginalKernelClass (ZMod 6) 3 = 0 := by
  rw [directSumShiftOriginalKernelClass_zsmul]
  have h : (2 : ℤ) • (3 : ZMod 6) = 0 := by norm_num
  rw [h, directSumShiftOriginalKernelClass_zero]

end CochainComplex.NegativeCyclic
