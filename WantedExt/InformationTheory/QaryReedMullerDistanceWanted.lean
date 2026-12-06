/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.ReedMuller

public section

namespace Cslib.CodingTheory.ReedMuller

open scoped ENat

/-- Minimum distance of q-ary Reed–Muller evaluation codes over a finite field `F` with
`q` elements. The code `code F (Fin m) d` consists of evaluation tables on `F^m` of
polynomials of total degree at most `d`. Distinct codewords differ in at least
`(1 - d/q) * q^m` positions, with the bound interpreted in `ℚ`. If `d < q`, the
minimum distance of `code F (Fin (m + 1)) d` is exactly `(q - d) * q^m`.
Decidable equality is included to use the Hamming-distance and minimum-distance APIs.

Sources: I. S. Reed, "A Class of Multiple-Error-Correcting Codes and the Decoding Scheme"
(1954); D. E. Muller, "Application of Boolean Algebra to Switching Circuit Design and
to Error Detection" (1954); V. Guruswami, A. Rudra, and M. Sudan, *Essential Coding
Theory* (draft book, 2019). -/
theorem_wanted qary_distance_bounds (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) :
    let q := Fintype.card F
    (∀ u : (Fin m → F) → F, u ∈ code F (Fin m) d →
      ∀ v : (Fin m → F) → F, v ∈ code F (Fin m) d → u ≠ v →
        (1 - (d : ℚ) / q) * (q : ℚ) ^ m ≤ (hammingDist u v : ℚ)) ∧
    (d < q → (code F (Fin (m + 1)) d).minDist = (((q - d) * q ^ m : ℕ) : ℕ∞))

end Cslib.CodingTheory.ReedMuller
