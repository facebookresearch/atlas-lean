/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NonflatZ8ExactDiagramCoefficientData
public import MathlibExt.Algebra.Homology.OperatorExactDiagramCentralizerUnits

/-!
# Faithful full exact diagrams retain original ZMod8 nilpotent coefficients and units

The native represented coefficient two has exact nilpotence index three.
The actual coefficient-three unit gives a nontrivial native automorphism.
Both original exact rows retain these middle coefficient values.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatZ8ExactDiagram

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

/-- **The full native kernel/range coefficient two is nonzero.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For the actual \(F,b,u_2\) over \(\mathbb Z/8\), faithfulness of
\(\rho_{\mathrm{KR}}\) retains \(u_2\ne0\) as a native sequence endomorphism.

Source: derived here.
-/
theorem kernelRange_u2_nonzero : kernelRangeCentralizerRepresentation b u2 ≠ 0 := by
  intro h
  apply u2_nonzero
  apply kernelRangeCentralizerRepresentation_injective b
  simpa only [map_zero] using h

/-- **The full native range/cokernel coefficient two is nonzero.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For the same original \(F,b,u_2\), the native quotient-row representation
retains the actual nonzero coefficient, including its original middle component.

Source: derived here.
-/
theorem rangeCokernel_u2_nonzero : rangeCokernelCentralizerRepresentation b u2 ≠ 0 := by
  intro h
  apply u2_nonzero
  apply rangeCokernelCentralizerRepresentation_injective b
  simpa only [map_zero] using h

/-- **The native kernel/range coefficient has nonzero square.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(u_2=2\,\mathrm{id}\), the faithful full diagram detects its original
square \(u_2^2\ne0\), with original value four on the unit.

Source: derived here.
-/
theorem kernelRange_u2_square_nonzero : (kernelRangeCentralizerRepresentation b u2) ^ 2 ≠ 0 := by
  intro h
  exact u2_sq_nonzero ((kernelRangeCentralizerRepresentation_pow_zero_iff b u2 2).mp h)

/-- **The native range/cokernel coefficient has nonzero square.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

The actual quotient-row representation likewise retains \(u_2^2\ne0\);
its middle coefficient is the original scalar-four map.

Source: derived here.
-/
theorem rangeCokernel_u2_square_nonzero : (rangeCokernelCentralizerRepresentation b u2) ^ 2 ≠ 0 :=
    by
  intro h
  exact u2_sq_nonzero ((rangeCokernelCentralizerRepresentation_pow_zero_iff b u2 2).mp h)

/-- **The native kernel/range coefficient cube is zero.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

The original \(u_2^3=0\) on \(\mathbb Z/8\) gives
\(\rho_{\mathrm{KR}}(u_2)^3=0\), with its nonzero square retained.

Source: derived here.
-/
theorem kernelRange_u2_cube_zero : (kernelRangeCentralizerRepresentation b u2) ^ 3 = 0 :=
  (kernelRangeCentralizerRepresentation_pow_zero_iff b u2 3).mpr u2_cube_zero

/-- **The native range/cokernel coefficient cube is zero.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

The same actual coefficient yields \(\rho_{\mathrm{RC}}(u_2)^3=0\)
on the native quotient row, again without a nilpotence outcome premise.

Source: derived here.
-/
theorem rangeCokernel_u2_cube_zero : (rangeCokernelCentralizerRepresentation b u2) ^ 3 = 0 :=
  (rangeCokernelCentralizerRepresentation_pow_zero_iff b u2 3).mpr u2_cube_zero

/-- **The full kernel/range middle component reads the original nonzero value two.**
At the actual zero object and original unit, the represented native middle map
is \(2\in\mathbb Z/8\), retaining the original coefficient value.

Source: derived here.
-/
theorem kernelRange_u2_middle_unit_value :
    (((kernelRangeCentralizerRepresentation b u2).asHom).app WalkingParallelPair.zero).τ₂
      (1 : ZMod 8) = (2 : ZMod 8) := by
  rw [kernelRangeCentralizerRepresentation_middle]
  exact atUnit_u2

/-- **The full range/cokernel middle component reads the original value two.**
The quotient-row representation retains the same original middle value
\(2\in\mathbb Z/8\), alongside its native range and quotient components.

Source: derived here.
-/
theorem rangeCokernel_u2_middle_unit_value :
    (((rangeCokernelCentralizerRepresentation b u2).asHom).app WalkingParallelPair.zero).τ₂
      (1 : ZMod 8) = (2 : ZMod 8) := by
  rw [rangeCokernelCentralizerRepresentation_middle]
  exact atUnit_u2

/-- **The actual kernel/range coefficient-three unit is not identity.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For the earned unit \(u_3\), faithfulness retains \(u_3\ne1\), so its
actual native diagram automorphism has nonidentity forward map.

Source: derived here.
-/
theorem kernelRange_u3Unit_hom_ne_id :
    (kernelRangeCentralizerUnitIso b u3Unit).hom ≠ 𝟙 (kernelRangeSequenceDiagram F b.asHom) := by
  intro h
  apply u3_ne_one
  apply kernelRangeCentralizerRepresentation_injective b
  apply End.homEquiv.injective
  exact h

/-- **The actual range/cokernel coefficient-three unit is not identity.**
The same original earned unit gives a native quotient-row automorphism whose
forward map is nonidentity, despite the separate partial endpoint actions below.

Source: derived here.
-/
theorem rangeCokernel_u3Unit_hom_ne_id :
    (rangeCokernelCentralizerUnitIso b u3Unit).hom ≠
      𝟙 (rangeCokernelSequenceDiagram F b.asHom) := by
  intro h
  apply u3_ne_one
  apply rangeCokernelCentralizerRepresentation_injective b
  apply End.homEquiv.injective
  exact h

end MathlibExtTest.NonflatZ8ExactDiagram
