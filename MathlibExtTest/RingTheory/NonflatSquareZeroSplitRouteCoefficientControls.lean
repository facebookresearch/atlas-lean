/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroCrossedUnitCoefficientDifference
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Original nonflat square-zero ring routes have a detected derivation and crossed unit difference

The native trivial square-zero extension of ZMod2 by ZMod2 has
identity and split-projection routes congruent modulo the square-zero ideal.
Their original difference and unit discrepancy are nonzero, while a
genuine original integer tensor coefficient kills a nonzero tensor unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatSplitRouteCoefficients

open MathlibExt.UnitExtensionCoefficients MathlibExt.SquareZeroBoundary
open scoped TensorProduct

local notation "T" => TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- **The original square-zero ring has its native first-coordinate coefficient map.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

Let \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\). The native first projection
\(p:T\to\mathbb Z/2\) retains the original ring coordinates.

Source: derived here.
-/
def firstProjection : T →+* ZMod 2 :=
  (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom

/-- **The original first-projection kernel is its actual square-zero ideal.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

Let \(J=\ker p\subset T\), using the native ring-homomorphism kernel
and original second-coordinate coefficients.

Source: derived here.
-/
def squareZeroIdeal : Ideal T := RingHom.ker firstProjection

/-- **The native projection kernel is an actual two-sided ideal.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

The original \(J\) is a native ring-map kernel, so its two-sided
property is inherited without an additional commutativity hypothesis.

Source: derived here.
-/
instance squareZeroIdeal_isTwoSided : squareZeroIdeal.IsTwoSided :=
  inferInstanceAs (RingHom.ker firstProjection).IsTwoSided

/-- **Every original pair of ideal coefficients has zero product.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

For original \(a,b\in J\), their first coordinates vanish. The actual
trivial-square-zero multiplication then gives \(ab=0\), retaining the original ring coefficients.

Source: derived here.
-/
theorem squareZeroIdeal_products : ∀ a : T, a ∈ squareZeroIdeal →
    ∀ b : T, b ∈ squareZeroIdeal → a * b = 0 := by
  intro a ha b hb
  have hfa : a.fst = 0 := RingHom.mem_ker.mp ha
  have hfb : b.fst = 0 := RingHom.mem_ker.mp hb
  apply TrivSqZeroExt.ext
  · change a.fst * b.fst = 0
    rw [hfa, zero_mul]
  · change a.fst * b.snd + a.snd * b.fst = 0
    rw [hfa, hfb, zero_mul, mul_zero, zero_add]

/-- **The original ring has its actual split-projection coefficient route.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

The native ring map \(v=\mathrm{inl}\circ p:T\to T\) retains the
original first coordinate and sets only the original square-zero coefficient to zero.

Source: derived here.
-/
def splitRoute : T →+* T :=
  (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2)).comp firstProjection

/-- **The original identity and split routes are congruent modulo the actual ideal.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

For original \(x\in T\), the coefficient difference \(x-v(x)\)
lies in \(J\), because the original first coordinate is retained by both routes.

Source: derived here.
-/
theorem original_routes_congruent (x : T) : (RingHom.id T) x - splitRoute x ∈ squareZeroIdeal := by
  change (x - splitRoute x).fst = 0
  simp [splitRoute, firstProjection]

/-- **The original square-zero coefficient is a nonzero ideal element.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

Let \(e=(0,1)\in T\). Its original second coordinate is nonzero,
while its first coordinate vanishes, so \(e\in J\) and \(e\ne0\).

Source: derived here.
-/
def epsilon : squareZeroIdeal := ⟨TrivSqZeroExt.inr (1 : ZMod 2), by
  change (TrivSqZeroExt.inr (1 : ZMod 2) : T).fst = 0
  rfl⟩

/-- **The original coefficient epsilon is nonzero.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

Applying the original second projection gives \(1\ne0\) in \(\mathbb Z/2\),
so the actual ideal element \(e\) is nonzero.

Source: derived here.
-/
theorem epsilon_nonzero : epsilon ≠ 0 := by
  intro h
  have hv := congrArg (fun a : squareZeroIdeal => a.val.snd) h
  change (1 : ZMod 2) = 0 at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

/-- **The actual original derivation difference detects epsilon.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

For the identity and split routes, the original target ideal difference
is \(\delta(e)=e\ne0\), retaining the actual original second coordinate.

Source: derived here.
-/
theorem original_difference_epsilon :
    congruentRingCoefficientDifference squareZeroIdeal (RingHom.id T) splitRoute
      original_routes_congruent epsilon.val = epsilon := by
  apply Subtype.ext
  change epsilon.val - splitRoute epsilon.val = epsilon.val
  simp [epsilon, splitRoute, firstProjection]

/-- **The original ideal coefficient gives an actual native invisible unit.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

The native coefficient-to-kernel-unit equivalence gives \(x=1+e\),
with its original inverse \(1-e\) and actual reduction-kernel membership retained.

Source: derived here.
-/
def epsilonUnit : Tˣ :=
  (squareZeroIdealKernelUnitsEquiv squareZeroIdeal squareZeroIdeal_products
    (Multiplicative.ofAdd epsilon)).val

/-- **The actual crossed unit difference detects the original invisible coefficient.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

For original \(x=1+e\), identity and split routes give
\(\kappa(x)=(x-v(x))v(x^{-1})=e\ne0\), in the actual square-zero ideal.

Source: derived here.
-/
theorem original_crossed_unit_epsilon :
    crossedUnitCoefficientDifference squareZeroIdeal (RingHom.id T) splitRoute
      original_routes_congruent epsilonUnit = epsilon := by
  apply Subtype.ext
  change ((1 + epsilon.val) - splitRoute (1 + epsilon.val)) *
    splitRoute (1 - epsilon.val) = epsilon.val
  simp [epsilon, splitRoute, firstProjection]

/-- **The original nonzero ideal coefficient gives a nonzero tensor unit.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

Let \(t=e\otimes1\in T\otimes_{\mathbb Z}\mathbb Z\). The native
right-unit tensor isomorphism retains its original nonzero coefficient \(e\).

Source: derived here.
-/
def epsilonTensor : T ⊗[ℤ] ℤ := epsilon.val ⊗ₜ[ℤ] (1 : ℤ)

/-- **The original tensor coefficient is nonzero.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

The actual native right-unit isomorphism sends \(e\otimes1\) to
\(e\ne0\), so the original tensor unit is nonzero.

Source: derived here.
-/
theorem epsilonTensor_nonzero : epsilonTensor ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.rid ℤ T) h
  have he : epsilon.val = 0 := by simpa [epsilonTensor] using hv
  exact epsilon_nonzero (Subtype.ext he)

/-- **The original injective integer-two coefficient kills the actual nonzero tensor.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

Integer multiplication by two is injective, but its native tensor map
with original \(T\) kills \(e\otimes1\), since the actual coefficient satisfies \(2e=0\).

Source: derived here.
-/
theorem integerTwo_epsilonTensor_zero :
    (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) epsilonTensor = 0 := by
  change epsilon.val ⊗ₜ[ℤ] (2 : ℤ) = 0
  have he : (2 : ℤ) • epsilon.val = 0 := by
    apply TrivSqZeroExt.ext <;> decide
  calc
    epsilon.val ⊗ₜ[ℤ] (2 : ℤ) = ((2 : ℤ) • epsilon.val) ⊗ₜ[ℤ] (1 : ℤ) := by
      simpa using (TensorProduct.smul_tmul (2 : ℤ) epsilon.val (1 : ℤ)).symm
    _ = 0 := by rw [he, TensorProduct.zero_tmul]

/-- **The actual original tensor coefficient is not injective.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

The original nonzero tensor \(e\otimes1\) and zero have the same
native image under integer-two tensoring, giving a genuine nonflat coefficient control.

Source: derived here.
-/
theorem integerTwo_tensor_not_injective :
    ¬ Function.Injective (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) := by
  intro h
  exact epsilonTensor_nonzero (h (by rw [integerTwo_epsilonTensor_zero, map_zero]))

/-- **The original integer-two map is injective before tensoring.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

For original \(x,y\in\mathbb Z\), \(2x=2y\) implies \(x=y\).
The source coefficient is the original integer multiplication map, not a tensor outcome assumption.

Source: derived here.
-/
theorem integerTwo_original_injective :
    Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  exact (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)) h

/-- **The genuine nonflat control retains the detected original coefficient difference.**
Use the native original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\),
its first-projection ideal \(J\), and original identity/split routes.
All coefficient, unit and tensor values retain their original nonflat integral carriers.

The original integer-two map is injective and its native tensor map with \(T\) is not.
The same original square-zero ring routes have actual nonzero derivation difference at \(e\)
and nonzero crossed unit difference at the original unit \(1+e\).

Source: derived here.
-/
theorem original_nonflat_route_difference_control :
    Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) ∧
      congruentRingCoefficientDifference squareZeroIdeal (RingHom.id T) splitRoute
        original_routes_congruent epsilon.val ≠ 0 ∧
      crossedUnitCoefficientDifference squareZeroIdeal (RingHom.id T) splitRoute
        original_routes_congruent epsilonUnit ≠ 0 := by
  refine ⟨integerTwo_original_injective, integerTwo_tensor_not_injective, ?_, ?_⟩
  · rw [original_difference_epsilon]
    exact epsilon_nonzero
  · rw [original_crossed_unit_epsilon]
    exact epsilon_nonzero

end MathlibExtTest.NonflatSplitRouteCoefficients
