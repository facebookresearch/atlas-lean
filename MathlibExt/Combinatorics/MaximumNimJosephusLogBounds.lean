/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MaximumNimJosephusZero
public import MathlibExt.Combinatorics.MaximumNimLogBounds

/-! # Logarithmic bounds for the Josephus iteration count

The orbit from zero reaches `k - 1` in exactly `k - 1` steps. Shifting the first
crossing to that starting point lets us apply the logarithmic bounds on either
side of the threshold.
-/

namespace MetaMathlibExt

/-- **Logarithmic bounds for the Josephus iteration count.** Let $k \ge 2$ and $n \ge 2$ be
natural numbers, let $h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ for natural numbers $x$, write
$h_k^p$ for the $p$-th iterate of $h_k$, and define the real numbers
$v = \log n / (\log k - \log(k-1))$ and $w = (\log(n+1) - \log 2) / (\log k - \log(k-1))$,
where $\log$ is the natural logarithm. Then there is a natural number $p \ge 1$ with
$\lfloor w \rfloor \le p \le \lceil v \rceil$ and $J_k(n) = nk - h_k^p(k-1)$, where $J_k$ is the
Josephus function for elimination step $k$.

The hypothesis $n \ge 2$ is needed: for $n = 1$ we have $v = 0$, so $\lceil v \rceil = 0$ and no
$p \ge 1$ satisfies $p \le \lceil v \rceil$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Theorem 4 (`integers-2024-G5-thm-4`). -/
public theorem josephus_eq_mul_sub_iterate_maximumNimH_between_log_bounds
    (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    let v : ℝ := Real.log n / (Real.log k - Real.log (k - 1))
    let w : ℝ := (Real.log (n + 1) - Real.log 2) / (Real.log k - Real.log (k - 1))
    ∃ p, 1 ≤ p ∧ Nat.floor w ≤ p ∧ p ≤ Nat.ceil v ∧
      josephus k n = n * k - Nat.iterate (maximumNimH k) p (k - 1) := by
  intro v w
  let d := k - 1
  have hd : 0 < d := by omega
  have orbit_strict (x : ℕ) : StrictMono (fun i => Nat.iterate (maximumNimH k) i x) :=
    strictMono_nat_of_lt_succ fun i => by
      rw [Function.iterate_succ_apply']
      exact (maximumNimH_succ_le k _ hk).1.trans_le (maximumNimH_succ_le k _ hk).2
  -- Until the zero orbit reaches `d`, the quotient in each step vanishes.
  have initial (i : ℕ) (hi : i ≤ d) : Nat.iterate (maximumNimH k) i 0 = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hid : i < d := by omega
      rw [Function.iterate_succ_apply', ih hid.le, maximumNimH, Nat.div_eq_of_lt hid,
        Nat.add_zero]
  have shift (i : ℕ) :
      Nat.iterate (maximumNimH k) (i + d) 0 = Nat.iterate (maximumNimH k) i d := by
    rw [Function.iterate_add_apply, initial d le_rfl]
  obtain ⟨q, _, hqprev, hqcross, hsurvivor⟩ :=
    josephus_eq_mul_sub_iterate_maximumNimH_zero k n hk (by omega)
  have hthreshold : d < n * d := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < n by omega) hd
  have hdq : d < q := by
    by_contra! hqd
    have hle := (orbit_strict 0).monotone hqd
    rw [initial d le_rfl] at hle
    exact (not_le_of_gt hthreshold) (hqcross.trans hle)
  let p := q - d
  have hp : 1 ≤ p := by omega
  have hshift : p + d = q := Nat.sub_add_cancel hdq.le
  have hshiftPrev : (p - 1) + d = q - 1 := by omega
  have hprev : Nat.iterate (maximumNimH k) (p - 1) d < n * d := by
    rwa [← shift, hshiftPrev]
  have hcross : n * d ≤ Nat.iterate (maximumNimH k) p d := by
    rwa [← shift, hshift]
  have hj : josephus k n = n * k - Nat.iterate (maximumNimH k) p d := by
    rwa [← shift, hshift]
  obtain ⟨hfloor, hceil⟩ :=
    maximumNimH_iterate_floor_le_mul_le_iterate_ceil k n hk (by omega)
  refine ⟨p, hp, ?_, ?_, hj⟩
  · -- Equality with the threshold at the floor is allowed, but later iterates exceed it.
    by_contra! h
    exact (not_lt_of_ge hfloor) (hcross.trans_lt (orbit_strict d h))
  · by_contra! h
    have hle : Nat.ceil v ≤ p - 1 := by omega
    exact (not_lt_of_ge hceil) (((orbit_strict d).monotone hle).trans_lt hprev)

end MetaMathlibExt
