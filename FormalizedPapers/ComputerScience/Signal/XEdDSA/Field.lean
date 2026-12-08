/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.Signal.XEdDSA.Bytes

/-!
# The field GF(2^255 - 19) and the group order

Field elements are natural numbers below `p`; every operation returns the
canonical representative. Negation is multiplication by `p - 1`, which has the
value of `-a` modulo `p`. Inversion is `a^(p-2)`, so `0` inverts to `0`, as the
XEdDSA specification's `inv` does (§2.1). `euler a = a^((p-1)/2)` is Euler's criterion: `p - 1` exactly when `a`
is a non-zero non-square.
-/

namespace Xeddsa

/-- The field prime `2^255 - 19`. -/
def p : Nat := 2 ^ 255 - 19

/-- The prime order of the Ed25519 base point. -/
def q : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- The Montgomery coefficient of Curve25519. -/
def A : Nat := 486662

/-- Field addition. -/
def fadd (a b : Nat) : Nat := (a + b) % p

/-- Field multiplication. -/
def fmul (a b : Nat) : Nat := a * b % p

/-- Field negation, as multiplication by `p - 1`. -/
def fneg (a : Nat) : Nat := (p - 1) * a % p

/-- Field subtraction. -/
def fsub (a b : Nat) : Nat := fadd a (fneg b)

/-- Field inversion `a ^ (p - 2) mod p` (XEdDSA §2.1 `inv`), by core's `Nat.powMod`; `0` inverts
to `0`. -/
def finv (a : Nat) : Nat := Nat.powMod a (p - 2) p

/-- Euler's criterion value `a ^ ((p - 1) / 2) mod p`, by core's `Nat.powMod`. -/
def euler (a : Nat) : Nat := Nat.powMod a ((p - 1) / 2) p

/-- `a` is a non-zero non-square (the Legendre symbol is `-1`). -/
def isNonsquare (a : Nat) : Bool := euler a == p - 1

/-- The birational map from Montgomery `u` to Edwards `y`, `(u - 1) / (u + 1)`
(XEdDSA §2.2 names `u_to_y`; §5 gives this formula; RFC 7748 §4.1). `u = -1` maps to `0`. -/
def uToY (u : Nat) : Nat :=
  fmul (fsub u 1) (finv (fadd u 1))

/-- On Edwards25519, the point with y-coordinate `y` has `x = 0` exactly when
`y² = 1`, since `x² = (y² - 1)/(d y² + 1)`. -/
def xZero (y : Nat) : Bool :=
  fmul y y == 1

/-- Inversion is the modular power `a ^ (p - 2) mod p` (core's `Nat.powMod_def`). -/
theorem finv_eq (a : Nat) : finv a = a ^ (p - 2) % p := Nat.powMod_def _ _ _

/-- Euler's criterion value is the modular power `a ^ ((p - 1) / 2) mod p`. -/
theorem euler_eq (a : Nat) : euler a = a ^ ((p - 1) / 2) % p := Nat.powMod_def _ _ _

/-- Sums are canonical. -/
theorem fadd_lt (a b : Nat) : fadd a b < p := Nat.mod_lt _ (by decide)

/-- Products are canonical. -/
theorem fmul_lt (a b : Nat) : fmul a b < p := Nat.mod_lt _ (by decide)

/-- The value of `u = p - 1` (that is, `-1`) under `uToY`. -/
theorem uToY_minus_one : uToY (p - 1) = 0 := by decide +kernel

/-- `u = 0` maps to `y = -1`, the point of order 2 with `x = 0`. -/
theorem uToY_zero : uToY 0 = p - 1 := by decide +kernel

/-- `y = -1` is a y-coordinate with `x = 0`. -/
theorem xZero_minus_one : xZero (p - 1) = true := by decide +kernel

/-- `u = 1` maps to `y = 0`, the y-coordinate of the points of order 4. -/
theorem uToY_one : uToY 1 = 0 := by decide +kernel

end Xeddsa
