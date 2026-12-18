/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroInvisibleUnitConjugationCoherence

/-!
# Actual crossed ideal coefficients reconstruct original unit-group lifts

The native invisible-kernel equivalence constructs an actual unit lift
from its original crossed coefficients and recovers original lifts from
their actual ideal differences. All unit orders and reductions are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **Actual crossed coefficients reconstruct an original unit-group lift.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Unit-group maps and ideal coefficients are
original native maps; every quotient reduction and inverse retains its actual value.

For original \(v:G\to R^\times\), \(a:G\to I\) with \(a(1)=0\) and
\(a(xy)=a(x)+v(x)a(y)v(x)^{-1}\), define \(m(x)=(1+a(x))v(x)\).
The native kernel-unit equivalence and original crossed law prove multiplicativity.

Source: derived here.
-/
def actualCrossedCoefficientUnitLift (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (a : G → I) (h1 : a 1 = 0)
    (hmul : ∀ x y : G, a (x * y) = a x + unitIdealConjugation I (v x) (a y)) : G →* Rˣ where
  toFun x := (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a x))).val * v x
  map_one' := by
    rw [h1, v.map_one]
    change (squareZeroIdealKernelUnitsEquiv I hI (1 : Multiplicative I)).val * 1 = 1
    rw [(squareZeroIdealKernelUnitsEquiv I hI).map_one]
    exact mul_one _
  map_mul' x y := by
    have hadd : (squareZeroIdealKernelUnitsEquiv I hI
        (Multiplicative.ofAdd (a x + unitIdealConjugation I (v x) (a y)))).val =
        (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a x))).val *
          (squareZeroIdealKernelUnitsEquiv I hI
            (Multiplicative.ofAdd (unitIdealConjugation I (v x) (a y)))).val :=
      congrArg Subtype.val ((squareZeroIdealKernelUnitsEquiv I hI).map_mul
        (Multiplicative.ofAdd (a x))
        (Multiplicative.ofAdd (unitIdealConjugation I (v x) (a y))))
    have hconj := squareZeroKernelUnits_conjugation_value I hI (v x) (a y)
    change (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a (x * y)))).val *
        v (x * y) =
      ((squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a x))).val * v x) *
        ((squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a y))).val * v y)
    rw [hmul, v.map_mul, hadd, hconj]
    simp [mul_assoc]

/-- **The reconstructed actual lift retains the original quotient-unit reduction.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Unit-group maps and ideal coefficients are
original native maps; every quotient reduction and inverse retains its actual value.

The original invisible factor \(1+a(x)\) reduces to identity. Thus the
native unit reduction of \(m(x)\) is the original reduction of \(v(x)\), for every \(x\).

Source: derived here.
-/
theorem actualCrossedCoefficientUnitLift_reduction (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (a : G → I) (h1 : a 1 = 0)
    (hmul : ∀ x y : G, a (x * y) = a x + unitIdealConjugation I (v x) (a y)) (x : G) :
    idealUnitReduction I (actualCrossedCoefficientUnitLift I hI v a h1 hmul x) =
      idealUnitReduction I (v x) := by
  rw [actualCrossedCoefficientUnitLift, map_mul]
  have hker := (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a x))).property
  change idealUnitReduction I
    (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a x))).val = 1 at hker
  rw [hker, one_mul]

/-- **An actual original unit lift has its native invisible-unit difference.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Unit-group maps and ideal coefficients are
original native maps; every quotient reduction and inverse retains its actual value.

For original \(m,v:G\to R^\times\) with equal native reductions,
the actual unit \(m(x)v(x)^{-1}\) lies in the reduction kernel.
The original unit images and inverse order are retained.

Source: derived here.
-/
def actualUnitLiftKernelDifference (I : Ideal R) [I.IsTwoSided]
    (m v : G →* Rˣ) (h : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x))
    (x : G) : (idealUnitReduction I).ker := ⟨m x * (v x)⁻¹, by
      change idealUnitReduction I (m x * (v x)⁻¹) = 1
      rw [map_mul, map_inv, h, mul_inv_cancel]⟩

/-- **The actual original lift difference gives its native ideal coefficient.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Unit-group maps and ideal coefficients are
original native maps; every quotient reduction and inverse retains its actual value.

The inverse kernel-unit equivalence sends the original
\(m(x)v(x)^{-1}\) to \(b(x)\in I\), with actual original difference value retained.

Source: derived here.
-/
def actualUnitLiftIdealCoefficient (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ) (h : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x))
    (x : G) : I :=
  ((squareZeroIdealKernelUnitsEquiv I hI).symm (actualUnitLiftKernelDifference I m v h x)).toAdd

/-- **The actual invisible coefficient recovers the original unit lift.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Unit-group maps and ideal coefficients are
original native maps; every quotient reduction and inverse retains its actual value.

For original \(m,v\) with equal reductions, the native coefficient
\(b(x)\) satisfies \((1+b(x))v(x)=m(x)\), using the original unit difference and inverse.
No reconstruction-outcome assumption is introduced.

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_recovers (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ) (h : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x))
    (x : G) :
    (squareZeroIdealKernelUnitsEquiv I hI
      (Multiplicative.ofAdd (actualUnitLiftIdealCoefficient I hI m v h x))).val * v x = m x := by
  change ((squareZeroIdealKernelUnitsEquiv I hI)
    ((squareZeroIdealKernelUnitsEquiv I hI).symm
      (actualUnitLiftKernelDifference I m v h x))).val * v x = m x
  rw [(squareZeroIdealKernelUnitsEquiv I hI).apply_symm_apply]
  change (m x * (v x)⁻¹) * v x = m x
  simp [mul_assoc]

/-- **The actual ideal-coefficient differences detect original unit-group lift equality.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Unit-group maps and ideal coefficients are
original native maps; every quotient reduction and inverse retains its actual value.

For original \(m,n\) reducing to the same original \(v\), equality
of their native ideal-coefficient differences implies \(m=n\), by original unit recovery.

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_detects_equality (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m n v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x))
    (hn : ∀ x : G, idealUnitReduction I (n x) = idealUnitReduction I (v x))
    (hcoeff : ∀ x : G, actualUnitLiftIdealCoefficient I hI m v hm x =
      actualUnitLiftIdealCoefficient I hI n v hn x) : m = n := by
  apply MonoidHom.ext
  intro x
  calc
    m x = (squareZeroIdealKernelUnitsEquiv I hI
        (Multiplicative.ofAdd (actualUnitLiftIdealCoefficient I hI m v hm x))).val * v x :=
      (actualUnitLiftIdealCoefficient_recovers I hI m v hm x).symm
    _ = (squareZeroIdealKernelUnitsEquiv I hI
        (Multiplicative.ofAdd (actualUnitLiftIdealCoefficient I hI n v hn x))).val * v x := by
      rw [hcoeff]
    _ = n x := actualUnitLiftIdealCoefficient_recovers I hI n v hn x

end MathlibExt.UnitGroupLiftReconstruction
