/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PiOperatorExactSequenceMaps
public import Mathlib.Data.ZMod.Basic

/-!
# Actual mod-eight scalar operator exact-sequence controls

Scalar two on the original ZMod8 module has a nonzero kernel element, nonzero
range elements and a nonzero unit cokernel class. Its native exact-sequence
self-map has the actual values two and four, while its cokernel map kills the
original unit class. The operator square is nonzero and its cube is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.PiOperatorZModEightExact

open CategoryTheory MathlibExt.PiOperatorExact

/-- **Actual original mod-eight coefficient module.**
The module is \(C=\mathbb Z/8\mathbb Z\) over \(\mathbb Z\), with its original
scalar action. The control uses this concrete carrier and no exactness premise.

Source: derived here.
-/
abbrev C := ZMod 8

/-- **Original scalar-two operator.**
The native linear map is \(b=2\,\mathrm{id}_C\), so \(b(x)=2x\) in the original
mod-eight module. Its powers are the ordinary native End powers.

Source: derived here.
-/
def b : Module.End ℤ C := (2 : ℤ) • LinearMap.id

/-- **Actual nonzero original kernel element.**
The original residue \(4\ne0\) satisfies \(b(4)=0\), giving a kernel element
with its actual scalar-two vanishing witness.

Source: derived here.
-/
def k : b.ker := ⟨(4 : C), by decide⟩

/-- **The actual original kernel element is nonzero.**
The underlying residue of \(k\) is \(4\in\mathbb Z/8\mathbb Z\), so \(k\ne0\).

Source: derived here.
-/
theorem k_nonzero : k ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  exact (by decide : (4 : C) ≠ 0) hv

/-- **The original scalar operator square has a nonzero value.**
The actual power satisfies \(b^2(1)=4\ne0\) in \(C\), distinguishing a genuine
second layer from the zero operator.

Source: derived here.
-/
theorem square_value_nonzero : (b ^ 2) (1 : C) = 4 ∧ (4 : C) ≠ 0 := by decide

/-- **The original scalar operator cube is zero.**
The native ordinary End power satisfies \(b^3=0\), since the actual scalar
eight kills every element of the original \(C=\mathbb Z/8\mathbb Z\) carrier.

Source: derived here.
-/
theorem cubed_zero : b ^ 3 = 0 := by
  apply LinearMap.ext
  intro x
  exact (by decide : ∀ x : C, (b ^ 3) x = 0) x

/-- **Actual original cokernel unit class.**
Let \(Q=C/\operatorname{range}b\). The class \(q=[1]\) is the original unit
residue modulo the actual scalar-two range.

Source: derived here.
-/
def q : C ⧸ LinearMap.range b := Submodule.Quotient.mk 1

/-- **The original mod-eight cokernel unit class is nonzero.**
No residue \(x\in C\) satisfies \(b(x)=1\), so \(q\ne0\) in the actual
original quotient by \(\operatorname{range}b\).

Source: derived here.
-/
theorem q_nonzero : q ≠ 0 := by
  intro h
  have hr : (1 : C) ∈ LinearMap.range b := (Submodule.Quotient.mk_eq_zero).mp h
  rcases hr with ⟨x, hx⟩
  exact (by decide : ∀ x : C, b x ≠ 1) x hx

/-- **Actual native kernel/range self-map of the original scalar operator.**
The original coefficient map is \(g=b\), with the native square \(gb=bg\).
The resulting morphism \(S_b\to S_b\) is the canonical map of the native
kernel/range short exact sequence.

Source: derived here.
-/
def kernelRangeSelfMap : b.rangeRestrict.shortComplexKer ⟶
    b.rangeRestrict.shortComplexKer := operatorKernelRangeSequenceMap b b b rfl

/-- **The actual exact-sequence carrier map reads the original value two.**
The middle component of kernelRangeSelfMap is exactly the original scalar map,
so its value at \(1\in C\) is \(2\).

Source: derived here.
-/
theorem kernelRange_middle_value : kernelRangeSelfMap.τ₂.hom (1 : C) = 2 := by
  decide

/-- **The actual original range component reads four.**
For the original range element \(b.\mathrm{rangeRestrict}(1)\), the range
component of the native sequence self-map is \(b.\mathrm{rangeRestrict}(2)\),
whose underlying original residue is \(4\ne0\).

Source: derived here.
-/
theorem kernelRange_range_value :
    kernelRangeSelfMap.τ₃.hom (b.rangeRestrict (1 : C)) = b.rangeRestrict (2 : C) := by
  apply Subtype.ext
  decide

/-- **Actual native range/cokernel self-map of the original scalar operator.**
The same original operator square produces the canonical self-map of the
native exact sequence \(\operatorname{range}b\to C\to Q\), retaining \(g=b\).

Source: derived here.
-/
def rangeCokernelSelfMap : b.range.mkQ.shortComplexKer ⟶
    b.range.mkQ.shortComplexKer := operatorRangeCokernelSequenceMap b b b rfl

/-- **The actual cokernel component kills its original nonzero unit class.**
The native cokernel map sends \(q=[1]\) to \([b(1)]=[2]=0\), while \(q\ne0\).
The vanishing uses the original image witness \(2=b(1)\).

Source: derived here.
-/
theorem rangeCokernel_unit_killed : rangeCokernelSelfMap.τ₃.hom q = 0 := by
  change (Submodule.Quotient.mk (b (1 : C)) : C ⧸ LinearMap.range b) = 0
  exact (Submodule.Quotient.mk_eq_zero).mpr ⟨1, rfl⟩

/-- **Both original mod-eight operator sequences are natively short exact.**
The native kernel/range and range/cokernel sequences of the actual scalar-two
operator are short exact, with the original kernel and range identifications.

Source: derived here.
-/
theorem actual_sequences_shortExact :
    b.rangeRestrict.shortComplexKer.ShortExact ∧ b.range.mkQ.shortComplexKer.ShortExact :=
  ⟨operatorKernelRange_shortExact b, operatorRangeCokernel_shortExact b⟩

end MathlibExtTest.PiOperatorZModEightExact
