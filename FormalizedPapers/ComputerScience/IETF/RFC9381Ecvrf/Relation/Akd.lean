/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9381Ecvrf.Model.Akd

/-!
# akd's candidate decision against RFC 9381

On the 38 non-canonical encodings (19 values of `y = p + k`, both sign bits), akd's list
removes exactly the ones that would decode modulo `p` to a point other than the small-order
`y = 0` and `y = 1` points; every point akd returns for the rest has order dividing 8
(`interpretPoint_noncanonical_identity`), so RFC 9381's loop continues after the cofactor
multiplication, as it does on RFC 8032's "INVALID". So on these encodings akd's loop and RFC
9381's loop continue on the same candidates, given that curve25519-dalek's `decompress` is
`decodeDalek`. That includes `y = p + 1` with the sign bit set, which RFC 8032 rejects and dalek
decodes to the identity (`decodeDalek_noncanonical`); the loop continues on both.

Not proved here: that `isInvalid` is false on every canonical encoding (it reads only octets
whose pattern forces `y ≥ 2^255 - 16`, above `p`, but the statement over all 32-octet strings is
not formalized), and that curve25519-dalek's field routines compute what `decodeDalek` uses.
-/

namespace Rfc9381.Akd

open Xeddsa

/-- The encoding of `p + k` has first octet `0xED + k`, so akd tests `19 - k` against its list. -/
theorem isInvalid_noncanonical : ∀ k < 19, ∀ s : Bool,
    isInvalid (enc (p + k) s) = akdList.contains (19 - k) := by
  decide +kernel

/-- akd's list is exactly the decodable residues other than `y = 0` and `y = 1`. -/
theorem akdList_exact : ∀ k < 19,
    akdList.contains (19 - k) = (isSquare (xSquared k) && k != 0 && k != 1) := by
  decide +kernel

/-- On a non-canonical encoding akd returns a point only for `y = p` and `y = p + 1`, with
either sign bit: dalek accepts `x = 0` with the sign bit set, which RFC 8032 step 4 rejects. -/
theorem interpret_noncanonical : ∀ k < 19, ∀ s : Bool,
    interpret (enc (p + k) s) = (k == 0 || k == 1) := by
  decide +kernel

/-- `decodeDalek` and `decodeModP` (RFC 8032 steps 2-4 with `y` read modulo `p`) agree on the 38
non-canonical encodings except `y = p + 1` with the sign bit set, where dalek returns the
identity `(0, 1)` and RFC 8032 step 4 fails. -/
theorem decodeDalek_noncanonical : ∀ k < 19, ∀ s : Bool,
    decodeDalek (enc (p + k) s) =
      (if k == 1 && s then some (0, 1) else decodeModP (enc (p + k) s)) := by
  decide +kernel

/-- Every non-canonical encoding akd accepts has residue `0` or `1`. -/
theorem interpret_noncanonical_small {k : Nat} (hk : k < 19) {s : Bool}
    (h : interpret (enc (p + k) s) = true) : k = 0 ∨ k = 1 := by
  have e := interpret_noncanonical k hk s
  rw [h] at e
  revert e
  rcases Nat.lt_or_ge k 2 with hk2 | hk2 <;> (try omega) <;>
    · intro e
      simp at e
      omega

/-- Every point akd returns for a non-canonical encoding has order dividing 8: the cofactor
multiplication of RFC 9381 §5.4.1.1 step 5d sends it to the identity `(0, 1)`, so the loop
continues, as it does on RFC 8032's "INVALID" for that encoding (`decodes_noncanonical`). -/
theorem interpretPoint_noncanonical_small_order : ∀ k < 19, ∀ s : Bool,
    (interpretPoint (enc (p + k) s)).all (fun P => times8 P == (0, 1)) = true := by
  decide +kernel

/-- The same, as an implication on the returned point. -/
theorem interpretPoint_noncanonical_identity {k : Nat} (hk : k < 19) {s : Bool} {P : Nat × Nat}
    (h : interpretPoint (enc (p + k) s) = some P) : times8 P = (0, 1) := by
  have e := interpretPoint_noncanonical_small_order k hk s
  rw [h] at e
  simpa using e

end Rfc9381.Akd
