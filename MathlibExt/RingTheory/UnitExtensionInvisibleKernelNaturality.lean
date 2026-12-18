/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.UnitExtensionIdealCoefficientMaps

/-!
# Original coefficient ring maps retain the actual invisible-unit kernel extension

The actual unit reduction square maps original kernel units to
target kernel units. Under zero ideal products, the coefficient
map commutes with the native additive-ideal-to-kernel-unit equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.UnitExtensionCoefficients

open MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The actual coefficient ring map retains original invisible-kernel units.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For original \(u\) reducing to identity, the actual reduction square
shows that its native coefficient image also reduces to identity.
The group map retains original units.

Source: derived here.
-/
def invisibleKernelUnitCoefficientMap (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) :
    (idealUnitReduction I).ker →* (idealUnitReduction J).ker where
  toFun u := ⟨Units.map f.toMonoidHom u.val, by
    change idealUnitReduction J (Units.map f.toMonoidHom u.val) = 1
    rw [unitReduction_coefficient_square, u.property, map_one]⟩
  map_one' := by apply Subtype.ext; exact (Units.map f.toMonoidHom).map_one
  map_mul' u v := by apply Subtype.ext; exact (Units.map f.toMonoidHom).map_mul u.val v.val

/-- **The actual invisible-kernel coefficient retains its original unit image.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For original \(u\), the target kernel-unit value is exactly the native
\(\mathrm{Units.map}(f)(u)\), with original ring value \(f(u)\) retained.

Source: derived here.
-/
theorem invisibleKernelUnitCoefficientMap_value (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (u : (idealUnitReduction I).ker) :
    (invisibleKernelUnitCoefficientMap I J f h u).val = Units.map f.toMonoidHom u.val := rfl

/-- **Original coefficient maps commute with the actual additive ideal-kernel unit equivalence.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For zero original products in \(I,J\), the actual native map of
\(1+a\) is \(1+f(a)\). Hence the kernel-unit equivalence and original ideal coefficient map commute.
No extension-splitting or expected-isomorphism assumption is introduced.

Source: derived here.
-/
theorem kernelUnitEquivalence_coefficient_naturality (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0) (a : I) :
    invisibleKernelUnitCoefficientMap I J f h
      (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd a)) =
    squareZeroIdealKernelUnitsEquiv J hJ
      (Multiplicative.ofAdd (idealCoefficientAddMap I J f h a)) := by
  apply Subtype.ext
  apply Units.ext
  change f (1 + a.val) = 1 + f a.val
  rw [f.map_add, f.map_one]

/-- **The actual coefficient ring map retains the original inverse ideal difference.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For original kernel unit \(u\), the target difference is
\(f(u)-1=f(u-1)\), so the inverse coefficient of the native kernel equivalence is preserved.

Source: derived here.
-/
theorem invisibleKernelUnitCoefficient_difference (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (u : (idealUnitReduction I).ker) :
    (invisibleKernelUnitCoefficientMap I J f h u).val.val - 1 = f (u.val.val - 1) := by
  change f u.val.val - 1 = f (u.val.val - 1)
  rw [f.map_sub, f.map_one]

end MathlibExt.UnitExtensionCoefficients
