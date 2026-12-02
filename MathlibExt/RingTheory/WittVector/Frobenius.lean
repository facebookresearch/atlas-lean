/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Complete

/-!
# Naturality of the Witt vector Frobenius, and the Frobenius lift modulo `p`

For a prime `p`, the Witt vector Frobenius `φ = WittVector.frobenius` is natural: for every ring
map `f : R →+* S` of commutative rings, `W(f)(φ x) = φ(W(f) x)` (`WittVector.map_frobenius`), as
`φ` is a polynomial function of the Witt vector (`WittVector.frobenius_isPoly`). For a perfect
ring `R` of characteristic `p`, `φ` lifts the Frobenius of `R`: `φ(x) - x ^ p` lies in the ideal
`(p)` of `W(R)` (`WittVector.frobenius_sub_pow_mem_span`), as both `φ(x)` and `x ^ p` have zeroth
coefficient `x₀ ^ p` and `(p)` consists of the Witt vectors with zeroth coefficient `0`
(`WittVector.mem_span_p_iff_coeff_zero_eq_zero`).
-/

public section

namespace WittVector

universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]

/-- **The Witt vector Frobenius is natural**: for a prime `p`, a ring map `f : R →+* S` of
commutative rings and `x ∈ W(R)`, `W(f)(φ x) = φ(W(f) x)`. -/
theorem map_frobenius (f : R →+* S) (x : WittVector p R) :
    map f (frobenius x) = frobenius (map f x) :=
  (frobenius_isPoly p).map f x

/-- For a prime `p`, a perfect ring `R` of characteristic `p` and `x ∈ W(R)`, the Witt vector
Frobenius lifts the Frobenius of `R`: `φ(x) - x ^ p` lies in the ideal `(p)` of `W(R)`. -/
theorem frobenius_sub_pow_mem_span [CharP R p] [PerfectRing R p] (x : WittVector p R) :
    frobenius x - x ^ p ∈ Ideal.span {(p : WittVector p R)} := by
  rw [mem_span_p_iff_coeff_zero_eq_zero]
  change constantCoeff (frobenius x - x ^ p) = 0
  rw [map_sub, map_pow]
  change (frobenius x).coeff 0 - x.coeff 0 ^ p = 0
  rw [coeff_frobenius_charP, sub_self]

end WittVector
