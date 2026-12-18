/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroCrossedUnitKernelInterpretation
public import MathlibExtTest.Algebra.Homology.RegularMatrixTwoActionData
public import MathlibExtTest.Algebra.Homology.NoncommMatrixBoundaryInvisibleUnit
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# Noncommutative matrix routes have detected square-zero derivation and crossed unit differences

Entrywise reduction modulo two has the actual even-matrix
square-zero kernel. Original conjugation by1+2E12 is identity
modulo that ideal but differs on E21 and on its original unipotent unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NoncommutativeRouteDifference

open MathlibExt.UnitExtensionCoefficients MathlibExt.SquareZeroBoundary
open MathlibExtTest.RegularMatrixTwoAction

/-- **The original coefficient reduction is the native ZMod4-to-ZMod2 ring map.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

Let \(\pi:\mathbb Z/4\to\mathbb Z/2\) be the native cast ring map,
retaining the original residue coefficients.

Source: derived here.
-/
def residueReduction : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- **The original matrix ring has its actual entrywise reduction.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

The native matrix ring map sends each original entry through \(\pi\),
retaining multiplication order in the noncommutative ring \(S=M_2(\mathbb Z/4)\).

Source: derived here.
-/
def matrixReduction : S →+* Matrix (Fin 2) (Fin 2) (ZMod 2) := residueReduction.mapMatrix

/-- **The actual even-matrix coefficients form the native reduction kernel ideal.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

Let \(J=\ker(\pi_{\mathrm{Mat}})\). Original matrix entries and
the native two-sided ring-map kernel are retained.

Source: derived here.
-/
def evenMatrixIdeal : Ideal S := RingHom.ker matrixReduction

/-- **The native even-matrix ideal is two-sided.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

The actual kernel ideal inherits its two-sided property from the
original matrix reduction ring homomorphism, without scalar commutativity of \(S\).

Source: derived here.
-/
instance evenMatrixIdeal_isTwoSided : evenMatrixIdeal.IsTwoSided :=
  inferInstanceAs (RingHom.ker matrixReduction).IsTwoSided

/-- **Every original pair of even-matrix coefficients has zero product.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

Original entries in the coefficient-reduction kernel are0or2, whose
products vanish in \(\mathbb Z/4\). Native matrix multiplication then gives \(J^2=0\).

Source: derived here.
-/
theorem evenMatrixIdeal_products : ∀ a : S, a ∈ evenMatrixIdeal →
    ∀ b : S, b ∈ evenMatrixIdeal → a * b = 0 := by
  have hres : ∀ x y : ZMod 4, residueReduction x = 0 → residueReduction y = 0 → x * y = 0 :=
    by decide
  intro a ha b hb
  have hma := RingHom.mem_ker.mp ha
  have hmb := RingHom.mem_ker.mp hb
  have hentrya : ∀ i j : Fin 2, residueReduction (a i j) = 0 :=
    fun i j => congrArg (fun m : Matrix (Fin 2) (Fin 2) (ZMod 2) => m i j) hma
  have hentryb : ∀ i j : Fin 2, residueReduction (b i j) = 0 :=
    fun i j => congrArg (fun m : Matrix (Fin 2) (Fin 2) (ZMod 2) => m i j) hmb
  apply Matrix.ext
  intro i j
  change ∑ k : Fin 2, a i k * b k j = 0
  apply Finset.sum_eq_zero
  intro k hk
  exact hres (a i k) (b k j) (hentrya i k) (hentryb k j)

/-- **The original coefficient2E12 lies in the actual even-matrix ideal.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

The native entrywise reduction kills each original entry of \(p=2E_{12}\),
so the original nonzero coefficient lies in \(J\).

Source: derived here.
-/
theorem original_p_even : p ∈ evenMatrixIdeal := by
  apply RingHom.mem_ker.mpr
  decide

/-- **The original coefficient2E12 is square-zero in the original matrix ring.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

Its published action-endomorphism square-zero equation evaluated at the
original matrix unit gives \(p^2=0\), retaining the original coefficient value.

Source: derived here.
-/
theorem original_p_square_zero : p * p = 0 := by
  have hs := MathlibExtTest.NoncommMatrixBoundaryUnit.alpha_square_zero
  rw [pow_two] at hs
  have hv := congrArg (fun a : CategoryTheory.End X => a.asHom.hom (1 : S)) hs
  change (1 * p) * p = 0 at hv
  simpa only [one_mul] using hv

/-- **The original matrix1+2E12 is an actual unit with its original inverse.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

The native unit has value \(1+p\) and inverse \(1-p\), using the
proven actual \(p^2=0\), without a unit outcome assumption.

Source: derived here.
-/
def originalUnit : Sˣ :=
  ⟨1 + p, 1 - p,
    by
      calc
        (1 + p) * (1 - p) = 1 - p * p := by noncomm_ring
        _ = 1 := by rw [original_p_square_zero, sub_zero],
    by
      calc
        (1 - p) * (1 + p) = 1 - p * p := by noncomm_ring
        _ = 1 := by rw [original_p_square_zero, sub_zero]⟩

/-- **The original unit conjugation is an actual noncommutative ring route.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

Let \(u(r)=(1+p)r(1-p)\). Native unit identities and distributivity
make this original coefficient route a ring homomorphism on \(S\).

Source: derived here.
-/
def conjugateRoute : S →+* S where
  toFun r := (originalUnit.val * r) * originalUnit.inv
  map_one' := by simp [mul_assoc]
  map_zero' := by simp
  map_add' r s := by rw [mul_add, add_mul]
  map_mul' r s := by
    symm
    calc
      ((originalUnit.val * r) * originalUnit.inv) *
          ((originalUnit.val * s) * originalUnit.inv) =
          ((originalUnit.val * r) * (originalUnit.inv * originalUnit.val) * s) *
            originalUnit.inv := by noncomm_ring
      _ = (originalUnit.val * (r * s)) * originalUnit.inv := by
        rw [originalUnit.inv_val, mul_one]
        noncomm_ring

/-- **The original conjugation and identity routes agree modulo the actual square-zero ideal.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

Entrywise reduction sends original unit values \(1\pm p\) to identity,
so \(u(r)-r\in J\) for every original matrix \(r\).
The native coefficient congruence retains noncommutative multiplication order.

Source: derived here.
-/
theorem original_routes_congruent (r : S) : conjugateRoute r - (RingHom.id S) r ∈ evenMatrixIdeal :=
  by
    have hp : matrixReduction p = 0 := RingHom.mem_ker.mp original_p_even
    apply RingHom.mem_ker.mpr
    change matrixReduction (((1 + p) * r) * (1 - p) - r) = 0
    rw [map_sub, map_mul, map_mul, map_add, map_sub, map_one, hp, add_zero, sub_zero,
      one_mul, mul_one, sub_self]

/-- **The original coefficient routes have a nonzero actual derivation difference.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

At original \(E_{21}\), the actual difference
\((1+p)E_{21}(1-p)-E_{21}\) is nonzero in \(J\), with original matrix values retained.

Source: derived here.
-/
theorem original_derivation_difference_nonzero :
    congruentRingCoefficientDifference evenMatrixIdeal conjugateRoute (RingHom.id S)
      original_routes_congruent (Matrix.stdBasisMatrix 1 0 1) ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  change ((1 + p) * (Matrix.stdBasisMatrix 1 0 1 : S)) * (1 - p) -
    Matrix.stdBasisMatrix 1 0 1 = 0 at hv
  exact (by decide : ((1 + p) * (Matrix.stdBasisMatrix 1 0 1 : S)) * (1 - p) -
    Matrix.stdBasisMatrix 1 0 1 ≠ 0) hv

/-- **The original lower-unipotent coefficient is an actual matrix unit.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

The native unit has value \(1+E_{21}\) and inverse \(1-E_{21}\),
using the actual square-zero original matrix unit.

Source: derived here.
-/
def lowerUnipotentUnit : Sˣ :=
  ⟨1 + Matrix.stdBasisMatrix 1 0 1, 1 - Matrix.stdBasisMatrix 1 0 1,
    by decide, by decide⟩

/-- **The actual crossed original unit-route difference is nonzero.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its coefficient \(p=2E_{12}\), and native entrywise reduction modulo two.
All original ring routes, ideal coefficients and unit inverses retain their actual matrix values.

For original \(x=1+E_{21}\), the native crossed coefficient
\((u(x)-x)x^{-1}\in J\) is nonzero, retaining the actual original unit inverse.

Source: derived here.
-/
theorem original_crossed_unit_difference_nonzero :
    crossedUnitCoefficientDifference evenMatrixIdeal conjugateRoute (RingHom.id S)
      original_routes_congruent lowerUnipotentUnit ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  change ((((1 + p) * (1 + (Matrix.stdBasisMatrix 1 0 1 : S))) * (1 - p) -
    (1 + Matrix.stdBasisMatrix 1 0 1)) * (1 - Matrix.stdBasisMatrix 1 0 1)) = 0 at hv
  exact (by decide : ((((1 + p) * (1 + (Matrix.stdBasisMatrix 1 0 1 : S))) * (1 - p) -
    (1 + Matrix.stdBasisMatrix 1 0 1)) * (1 - Matrix.stdBasisMatrix 1 0 1)) ≠ 0) hv

end MathlibExtTest.NoncommutativeRouteDifference
