/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MaximumNimFloorNonmultiple

/-!
# Maximum Nim floor reduction for a quotient and remainder

Let `k ≥ 2`, `t ≥ 1`, and `u ≤ k - 1`, and suppose `n = k * t + u`. If `1 ≤ i ≤ n` and `k` does
not divide `i`, the floor-rule Grundy value at `n * k - i` equals the value at
`(n - t) * k - (u + i - i / k)`. The proof applies the non-multiple reduction and
computes the quotient of `n * k - i` by `k`.

## References

* Shoei Takahashi, Hikaru Manabe, and Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
  INTEGERS 24 (2024), Article G5, pp. 1–16 (<https://math.colgate.edu/~integers/yg5/yg5.pdf>).
  Lemma 5(i), p. 5, uses the non-multiple reduction of Lemma 3(ii) and the floor identity
  of Lemma 2.
* Lionel Levine, *Fractal Sequences and Restricted Nim*, Ars Combinatoria 80 (2006), pp. 113–127
  (<https://pi.math.cornell.edu/~levine/restrictednim.pdf>). Lemma 2.1 gives the recurrence cited
  by Takahashi, Manabe, and Miyadera in their Lemma 1, which underlies the non-multiple reduction.
-/

namespace MetaMathlibExt

/-- **Floor-rule Maximum Nim: Grundy reduction when $n = kt + u$.** Let $k$, $t$, $u$ and $n$ be
natural numbers with $k \ge 2$, $t \ge 1$, $u \le k - 1$ and $n = kt + u$. Write $G(x)$ for the
Grundy number of a pile of $x$ stones in Maximum Nim with rule function
$f(y) = \lfloor y/k \rfloor$. Then for every natural number $i$ with $1 \le i \le n$ that is not
divisible by $k$,
$$G(nk - i) = G\bigl((n - t)k - (u + i - \lfloor i/k \rfloor)\bigr).$$

The hypotheses force $i \le nk$ and $u + i - \lfloor i/k \rfloor \le (n - t)k$, so all
subtractions are ordinary differences of natural numbers. The right side is read with the
parentheses shown; read without them, as in the extracted statement, the equality is false.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 5(i) (`integers-2024-G5-lem-5`). -/
public theorem maximumNimGrundy_mul_sub_eq_decomposition (k n t u i : ℕ)
    (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hdecomp : n = k * t + u) (huk : u ≤ k - 1)
    (hi : 1 ≤ i) (hin : i ≤ n) (hki : ¬k ∣ i) :
    maximumNimGrundy (· / k) (n * k - i) =
      maximumNimGrundy (· / k) ((n - t) * k - (u + i - i / k)) := by
  have hkpos : 0 < k := by omega
  have hu : u < k := Nat.lt_of_le_of_lt huk (Nat.sub_lt hkpos Nat.one_pos)
  have htq : n / k = t := by
    rw [hdecomp, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hu, Nat.add_zero]
  have htn : t ≤ n := htq ▸ Nat.div_le_self n k
  have hn : 0 < n := Nat.lt_of_lt_of_le ht htn
  have hnk : n + n ≤ n * k := by
    simpa only [Nat.mul_two] using Nat.mul_le_mul_left n hk
  have hix : i < n * k :=
    Nat.lt_of_le_of_lt hin (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hn) hnk)
  have hx : ¬ k ∣ n * k - i :=
    fun h => hki ((Nat.dvd_sub_iff_right (Nat.le_of_lt hix) (Nat.dvd_mul_left k n)).mp h)
  -- Subtracting a non-multiple from `n * k` rounds the quotient down by one.
  have hquot : (n * k - i) / k = n - (i / k + 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 by omega)
    have hj : j < k * n := by rw [Nat.mul_comm]; omega
    rw [Nat.mul_comm n k, Nat.mul_sub_div j k n hj, Nat.succ_div_of_not_dvd hki]
  rw [maximumNimGrundy_eq_F_of_not_dvd k (n * k - i) hk hx,
    ← maximumNim_sub_div_sub_one_eq k (n * k - i) hk hx, hquot]
  congr 1
  have hkt : k * t ≤ n := hdecomp.symm ▸ Nat.le_add_right _ _
  have hbalance : (n - t) * k + n = n * k + u := calc
    _ = (n - t) * k + (k * t + u) := congrArg ((n - t) * k + ·) hdecomp
    _ = n * k + u := by
      rw [Nat.sub_mul, Nat.mul_comm t k, ← Nat.add_assoc,
        Nat.sub_add_cancel (Nat.le_trans hkt (by omega))]
  have hiq := Nat.div_le_self i k
  have hqn := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).2 (show i < n * k by omega)
  have hui : u + i ≤ (n - t) * k := by
    apply Nat.le_of_add_le_add_right (b := n)
    rw [hbalance]
    omega
  have hsub := Nat.le_trans (Nat.sub_le (u + i) (i / k)) hui
  symm
  apply (Nat.sub_eq_iff_eq_add hsub).2
  omega

end MetaMathlibExt
