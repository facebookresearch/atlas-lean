/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.Signal.XEdDSA.Field

/-!
# RFC 9381 ECVRF-EDWARDS25519-SHA512-TAI: the candidate-decoding step

RFC 9381 §5.5 instantiates `interpret_hash_value_as_a_point(s)` of the try-and-increment
loop (§5.4.1.1) for edwards25519 as `string_to_point(s[0]...s[31])`, which is RFC 8032
§5.1.3 decoding. This module states that decision on 32-octet strings and computes, for the
19 non-canonical y values `p ≤ y < 2^255` that RFC 8032 step 1 rejects, which of them would
decode if `y` were read modulo `p`, and the order of the points that do so with `y = 0`,
`y = 1` and `y = p - 1`.

The field, inversion and Euler's criterion are the merged XEdDSA development's
(`Xeddsa.p`, `Xeddsa.fmul`, `Xeddsa.finv`, `Xeddsa.euler`, `Xeddsa.le32`, `Xeddsa.toLE`).
Points are affine `(x, y)` pairs of residues; the curve law is RFC 8032 §5.1.4's addition,
evaluated on these points only, with no group law proved.
-/

namespace Rfc9381

open Xeddsa

/-- RFC 8032 §5.1: `d = -121665 / 121666 (mod p)`. -/
def d : Nat := fmul (p - 121665) (finv 121666)

/-- RFC 8032 §5.1.3 step 2: `u / v` with `u = y² - 1`, `v = d y² + 1`, the value of `x²`. -/
def xSquared (y : Nat) : Nat :=
  fmul ((y * y + p - 1) % p) (finv ((d * (y * y) + 1) % p))

/-- Euler's criterion: `a` is a square modulo `p` (zero included). -/
def isSquare (a : Nat) : Bool := a % p == 0 || euler a == 1

/-- RFC 8032 §5.1.3 step 1: the little-endian integer of 32 octets, split into `y` (bits
0-254) and `x_0` (bit 255). -/
def splitY (b : List UInt8) : Nat × Bool :=
  (le32 b 0 % 2 ^ 255, le32 b 0 / 2 ^ 255 % 2 == 1)

/-- RFC 8032 §5.1.3, as a decision: 32 octets decode when `y < p` (step 1), `u / v` has a
square root (step 3), and not both `x = 0` and `x_0 = 1` (step 4). By RFC 9381 §5.5 this is
when `interpret_hash_value_as_a_point` returns a point rather than "INVALID". -/
def decodes (b : List UInt8) : Bool :=
  let (y, x0) := splitY b
  b.length == 32 && y < p && isSquare (xSquared y) && !(xSquared y == 0 && x0)

/-- The same decision with step 1's `y ≥ p` failure replaced by reading `y` modulo `p`.
This is not RFC 8032; it is the relaxed reading of decoders that accept non-canonical
encodings. -/
def decodesModP (b : List UInt8) : Bool :=
  let (y, x0) := splitY b
  let y := y % p
  b.length == 32 && isSquare (xSquared y) && !(xSquared y == 0 && x0)

/-- The 32-octet encoding of `y` with sign bit `x0` (RFC 8032 §5.1.2), for `y < 2^255`. -/
def enc (y : Nat) (x0 : Bool) : List UInt8 := toLE (y + if x0 then 2 ^ 255 else 0) 32

/-- RFC 8032 step 1 rejects every non-canonical encoding, with either sign bit, so RFC 9381's
loop treats each as "INVALID" and moves to the next counter. -/
theorem decodes_noncanonical : ∀ k < 19, ∀ s : Bool, decodes (enc (p + k) s) = false := by
  decide +kernel

/-- The non-canonical values whose residue `k = y - p` is the y-coordinate of a curve point:
twelve of the nineteen. -/
theorem squares_noncanonical :
    (List.range 19).filter (fun k => isSquare (xSquared k)) = [0, 1, 3, 4, 5, 6, 9, 10, 14, 15, 16, 18] := by
  decide +kernel

/-- `decodesModP` on a non-canonical encoding is the decision for its residue, except that
`y = 1` (`x = 0`) with the sign bit set still fails step 4. -/
theorem decodesModP_noncanonical : ∀ k < 19, ∀ s : Bool,
    decodesModP (enc (p + k) s) = (isSquare (xSquared k) && !(k == 1 && s)) := by
  decide +kernel

/-! ## Small-order points

RFC 8032 §5.1.4 addition for `a = -1`, used only to multiply three points by the cofactor 8. -/

/-- RFC 8032 §5.1.4 affine addition on edwards25519. -/
def add (P Q : Nat × Nat) : Nat × Nat :=
  let t := fmul (fmul (fmul (fmul d P.1) Q.1) P.2) Q.2
  (fmul ((P.1 * Q.2 + P.2 * Q.1) % p) (finv ((1 + t) % p)),
   fmul ((P.2 * Q.2 + P.1 * Q.1) % p) (finv ((1 + p - t) % p)))

/-- `[8]P` by three doublings. -/
def times8 (P : Nat × Nat) : Nat × Nat := let P2 := add P P; let P4 := add P2 P2; add P4 P4

/-- RFC 8032 §5.1.3 step 3: `sqrt(-1) = 2^((p-1)/4)`. -/
def sqrtm1 : Nat := Nat.powMod 2 ((p - 1) / 4) p

/-- The points with `y = 0`, `y = 1` and `y = p - 1` have order dividing 8: `[8]P` is the
identity `(0, 1)`. RFC 9381 §5.4.1.1 step 5 multiplies a decoded candidate by the cofactor
and continues the loop on the identity, so such a candidate never ends the loop. -/
theorem small_order :
    xSquared 0 = fmul sqrtm1 sqrtm1 ∧
    times8 (sqrtm1, 0) = (0, 1) ∧ times8 (p - sqrtm1, 0) = (0, 1) ∧
    xSquared 1 = 0 ∧ times8 (0, 1) = (0, 1) ∧
    xSquared (p - 1) = 0 ∧ times8 (0, p - 1) = (0, 1) := by
  decide +kernel

/-! ## Point-valued decoding

RFC 8032 §5.1.3 steps 2-4 returning the point, so that the cofactor multiplication of RFC 9381
§5.4.1.1 step 5d applies to what the decoder returned. -/

/-- Steps 2-4 for a residue `y < p` and sign bit `x0`: the candidate root
`x = u v^3 (u v^7)^((p-5)/8)`, corrected by `sqrt(-1)` when `v x² = -u`, `none` when neither
holds or when `x = 0` with `x0 = 1`, and the root of parity `x0` otherwise. -/
def recoverX (y : Nat) (x0 : Bool) : Option Nat :=
  let u := (y * y + p - 1) % p
  let v := (d * (y * y) + 1) % p
  let x := fmul (fmul u (Nat.powMod v 3 p)) (Nat.powMod (fmul u (Nat.powMod v 7 p)) ((p - 5) / 8) p)
  let vx2 := fmul v (fmul x x)
  let x? : Option Nat :=
    if vx2 == u then some x
    else if vx2 == (p - u) % p then some (fmul x sqrtm1)
    else none
  match x? with
  | none => none
  | some x =>
    if x == 0 && x0 then none
    else some (if (x % 2 == 1) != x0 then (p - x) % p else x)

/-- RFC 8032 §5.1.3 decoding of 32 octets to an affine point `(x, y)`. -/
def decode (b : List UInt8) : Option (Nat × Nat) :=
  let (y, x0) := splitY b
  if b.length == 32 && y < p then (recoverX y x0).map (fun x => (x, y)) else none

/-- Decoding with `y` read modulo `p` instead of failing step 1 (not RFC 8032). -/
def decodeModP (b : List UInt8) : Option (Nat × Nat) :=
  let (y, x0) := splitY b
  let y := y % p
  if b.length == 32 then (recoverX y x0).map (fun x => (x, y)) else none

/-- The point-valued decoders succeed exactly when the decisions above say so, on the 38
non-canonical encodings. -/
theorem decode_isSome_noncanonical : ∀ k < 19, ∀ s : Bool,
    (decode (enc (p + k) s)).isSome = decodes (enc (p + k) s) ∧
      (decodeModP (enc (p + k) s)).isSome = decodesModP (enc (p + k) s) := by
  decide +kernel

/-- Every point `decodeModP` returns for a non-canonical encoding of residue `0` or `1` has
order dividing 8. -/
theorem decodeModP_small_order : ∀ k < 2, ∀ s : Bool,
    (decodeModP (enc (p + k) s)).all (fun P => times8 P == (0, 1)) = true := by
  decide +kernel

/-- The RFC 8032 base point (`y = 4/5`, sign 0) decodes, and its `x` satisfies the curve
equation `-x² + y² = 1 + d x² y²`. -/
theorem decode_basepoint :
    let y := fmul 4 (finv 5)
    (decode (enc y false)).all (fun P =>
      (p - fmul P.1 P.1 + fmul P.2 P.2) % p == (1 + fmul d (fmul (fmul P.1 P.1) (fmul P.2 P.2))) % p)
      = true ∧ (decode (enc y false)).isSome = true := by
  decide +kernel

end Rfc9381
