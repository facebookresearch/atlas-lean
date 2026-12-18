/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.QuotientUnitIdealActionCoefficientNaturality
public import Mathlib.Tactic.NoncommRing

/-!
# Congruent original coefficient maps have an actual square-zero ideal derivation difference

The original coefficient difference lands in the target ideal.
Its additive and product laws retain noncommutative factors;
original unit inverses give the actual inverse-difference formula.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.UnitExtensionCoefficients

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Original congruent coefficient maps have an actual additive ideal difference.**
Fix arbitrary rings \(R,S\), an actual target ideal \(J\), original
ring coefficient maps \(u,v:R\to S\), and their displayed congruence
modulo \(J\). All differences and inverse formulas retain original ring elements.

For original \(u,v:R\to S\) with \(u(r)-v(r)\in J\), the native
additive coefficient is \(\delta(r)=u(r)-v(r)\), with its original target ideal membership retained.

Source: derived here.
-/
def congruentRingCoefficientDifference (J : Ideal S) (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J) : R →+ J where
  toFun r := ⟨u r - v r, h r⟩
  map_zero' := by apply Subtype.ext; rw [u.map_zero, v.map_zero, sub_zero]
  map_add' r s := by
    apply Subtype.ext
    rw [u.map_add, v.map_add]
    noncomm_ring

/-- **The actual difference retains its original coefficient value.**
Fix arbitrary rings \(R,S\), an actual target ideal \(J\), original
ring coefficient maps \(u,v:R\to S\), and their displayed congruence
modulo \(J\). All differences and inverse formulas retain original ring elements.

For original \(r\in R\), the native target ideal carrier is exactly
\(\delta(r)=u(r)-v(r)\), with both original ring maps retained.

Source: derived here.
-/
theorem congruentRingCoefficientDifference_value (J : Ideal S) (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J) (r : R) :
    (congruentRingCoefficientDifference J u v h r).val = u r - v r := rfl

/-- **The original difference kills the actual ring unit.**
Fix arbitrary rings \(R,S\), an actual target ideal \(J\), original
ring coefficient maps \(u,v:R\to S\), and their displayed congruence
modulo \(J\). All differences and inverse formulas retain original ring elements.

The original ring maps both send one to one, so their actual target
ideal difference satisfies \(\delta(1)=0\).

Source: derived here.
-/
theorem congruentRingCoefficientDifference_one (J : Ideal S) (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J) : congruentRingCoefficientDifference J u v h 1 = 0 := by
  apply Subtype.ext
  rw [u.map_one, v.map_one, sub_self]

/-- **The actual difference has the original noncommutative derivation product rule.**
Fix arbitrary rings \(R,S\), an actual target ideal \(J\), original
ring coefficient maps \(u,v:R\to S\), and their displayed congruence
modulo \(J\). All differences and inverse formulas retain original ring elements.

For zero original products in \(J\), the native formula is
\(\delta(rs)=v(r)\delta(s)+\delta(r)v(s)\).
The vanishing product \(\delta(r)\delta(s)\) comes from the actual square-zero ideal.

Source: derived here.
-/
theorem congruentRingCoefficientDifference_mul (J : Ideal S) (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0) (r s : R) :
    (congruentRingCoefficientDifference J u v h (r * s)).val =
      v r * (congruentRingCoefficientDifference J u v h s).val +
        (congruentRingCoefficientDifference J u v h r).val * v s := by
  have hz := hJ (u r - v r) (h r) (u s - v s) (h s)
  change u (r * s) - v (r * s) = v r * (u s - v s) + (u r - v r) * v s
  calc
    u (r * s) - v (r * s) = v r * (u s - v s) + (u r - v r) * v s +
        (u r - v r) * (u s - v s) := by rw [u.map_mul, v.map_mul]; noncomm_ring
    _ = v r * (u s - v s) + (u r - v r) * v s := by rw [hz, add_zero]

/-- **Original unit inverses retain the actual ideal derivation formula.**
Fix arbitrary rings \(R,S\), an actual target ideal \(J\), original
ring coefficient maps \(u,v:R\to S\), and their displayed congruence
modulo \(J\). All differences and inverse formulas retain original ring elements.

For original \(x\in R^\times\), one has
\(\delta(x^{-1})=-v(x^{-1})\delta(x)v(x^{-1})\).
The formula uses the actual original inverse and target unit-map multiplication order.

Source: derived here.
-/
theorem congruentRingCoefficientDifference_inv (J : Ideal S) (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0) (x : Rˣ) :
    (congruentRingCoefficientDifference J u v h x.inv).val =
      -((v x.inv * (congruentRingCoefficientDifference J u v h x.val).val) * v x.inv) := by
  let d := congruentRingCoefficientDifference J u v h
  have hp := congruentRingCoefficientDifference_mul J u v h hJ x.val x.inv
  have hone : (d 1).val = 0 := congrArg Subtype.val
    (congruentRingCoefficientDifference_one J u v h)
  have he : v x.val * (d x.inv).val + (d x.val).val * v x.inv = 0 := by
    rw [x.val_inv] at hp
    simpa only [hone] using hp.symm
  have hs : v x.val * (d x.inv).val = -((d x.val).val * v x.inv) := by
    calc
      v x.val * (d x.inv).val =
          (v x.val * (d x.inv).val + (d x.val).val * v x.inv) -
            (d x.val).val * v x.inv := by noncomm_ring
      _ = -((d x.val).val * v x.inv) := by rw [he, zero_sub]
  have hv : v x.inv * v x.val = 1 := by rw [← v.map_mul, x.inv_val, v.map_one]
  calc
    (d x.inv).val = (v x.inv * v x.val) * (d x.inv).val := by rw [hv, one_mul]
    _ = v x.inv * (v x.val * (d x.inv).val) := mul_assoc _ _ _
    _ = -((v x.inv * (d x.val).val) * v x.inv) := by rw [hs]; noncomm_ring

end MathlibExt.UnitExtensionCoefficients
