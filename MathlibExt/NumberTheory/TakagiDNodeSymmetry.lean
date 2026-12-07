/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TakagiDyadicIdentities

/-!
# Symmetry of the divide-and-conquer D-node counts

For natural numbers `k` and `r` with `r ≤ 2 ^ k`, the divide-and-conquer D-node counts at
`2 ^ (k + 1) - r` and `2 ^ k + r` agree. The proof is by induction on `k`, splitting `r` by
parity and applying, for `m ≥ 1`, the recurrences `δ(2m) = 2 δ(m)` and
`δ(2m + 1) = δ(m) + δ(m + 1) + 1`.

## References

* Laura Monroe, *Takagi Function Identities on Dyadic Rationals*,
  Journal of Integer Sequences 27 (2024), Article 24.2.7, Lemma 18.
-/

namespace MetaMathlibExt

/-- **Symmetry of the D-node counts.** For all natural numbers $k$ and $r$ with $r \le 2^k$,
$\delta(2^{k+1} - r) = \delta(2^k + r)$, where $\delta(n)$ denotes the number of D-nodes in the
divide-and-conquer tree on $n$ leaves.

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Lemma 18 (`jis-2024-24.2.7-lem-18`). -/
public theorem dcDNodes_two_pow_succ_sub (k r : ℕ) (hr : r ≤ 2 ^ k) :
    dcDNodes (2 ^ (k + 1) - r) = dcDNodes (2 ^ k + r) := by
  induction k generalizing r with
  | zero =>
    have h2 := dcDNodes_small.1
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simp [h2, dcDNodes_one]
    · simp [h2, dcDNodes_one]
  | succ k ih =>
    have hp := Nat.two_pow_pos k
    have hp' : 2 ^ (k + 1) = 2 * 2 ^ k := by omega
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' r
    · have h1 := ih s (by omega)
      have e1 : 2 ^ (k + 1 + 1) - 2 * s = 2 * (2 ^ (k + 1) - s) := by omega
      have e2 : 2 ^ (k + 1) + 2 * s = 2 * (2 ^ k + s) := by omega
      rw [e1, e2, dcDNodes_two_mul (m := 2 ^ (k + 1) - s) (by omega),
        dcDNodes_two_mul (m := 2 ^ k + s) (by omega), h1]
    · have hs : s < 2 ^ k := by omega
      have h1 := ih s hs.le
      have h2 := ih (s + 1) hs
      have e1 : 2 ^ (k + 1 + 1) - (2 * s + 1) = 2 * (2 ^ (k + 1) - (s + 1)) + 1 := by
        omega
      have e2 : 2 ^ (k + 1) + (2 * s + 1) = 2 * (2 ^ k + s) + 1 := by omega
      rw [e1, e2, dcDNodes_two_mul_add_one (m := 2 ^ (k + 1) - (s + 1)) (by omega),
        dcDNodes_two_mul_add_one (m := 2 ^ k + s) (by omega),
        show 2 ^ k + s + 1 = 2 ^ k + (s + 1) by ring, ← h2]
      have e3 : 2 ^ (k + 1) - (s + 1) + 1 = 2 ^ (k + 1) - s := by omega
      rw [e3, h1]
      ring

end MetaMathlibExt
