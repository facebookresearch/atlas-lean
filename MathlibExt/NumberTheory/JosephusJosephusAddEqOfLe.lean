/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.JosephusFunction
import MathlibExt.NumberTheory.JosephusWrapAround

/-!
# Linear growth of the Josephus function before a wrap-around

For $k ≥ 2$, $n ≥ 1$, and a natural number $m$, `josephus_add_eq_of_le`
computes $J_k(n+m)$ as $J_k(n)+km$ if that value is at most $n+m$.
At the least $m$ for which the value exceeds $n+m$,
`josephus_add_eq_sub_of_minimal` subtracts $n+m$ once, provided the value
is at most $2(n+m)$. This upper bound is needed: the printed Lemma 6(b)
does not cover multiple wraps correctly.

## References

- Yunier Bello-Cruz and Roy Quintero-Contreras, *Analytical Study and Efficient
  Evaluation of the Josephus Function*, Journal of Integer Sequences 27 (2024),
  Article 24.3.8, pp. 1–19, Lemma 6(a) and (b), p. 6, and Theorem 2, p. 3.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Cruz/cruz4.pdf>
- W. J. Robinson, *The Josephus problem*, The Mathematical Gazette 44 (1960),
  pp. 47–52, cited on p. 6 of Bello-Cruz and Quintero-Contreras for the earlier
  statement of the generalized Euler formula.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.JosephusWanted

/-- **Linear growth of the Josephus function before a wrap-around.** Let $k \ge 2$, $n \ge 1$
and $m$ be natural numbers, let $J_k$ be the Josephus function and write $p = J_k(n)$. If
$p + km \le n + m$, then $J_k(n + m) = p + km$.

Source: Yunier Bello-Cruz and Roy Quintero-Contreras,
"Analytical Study and Efficient Evaluation of the
Josephus Function", Lemma 6. -/
public theorem josephus_add_eq_of_le (k n m : ℕ) (hk : 2 ≤ k)
    (hn : 1 ≤ n)
    (h : MetaMathlibExt.josephus k n + k * m ≤ n + m) :
    MetaMathlibExt.josephus k (n + m) =
      MetaMathlibExt.josephus k n + k * m
    := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ] at h
    rw [Nat.add_succ, MetaMathlibExt.josephus_succ k _ hk (by omega), ih (by omega),
      Nat.mul_succ, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **The Josephus function at the first wrap-around.** Let $k \ge 2$, $n \ge 1$ and $m$ be
natural numbers and let $J_k$ be the Josephus function. Suppose that $m$ is the least natural
number with $J_k(n) + km > n + m$, and that moreover $J_k(n) + km \le 2(n + m)$. Then
$J_k(n + m) = J_k(n) + km - (n + m)$.

The second hypothesis, which allows only one wrap-around, is not in the printed lemma; without it
the statement fails at $k = 4$, $n = 1$, $m = 1$.

Source: Yunier Bello-Cruz and Roy Quintero-Contreras,
"Analytical Study and Efficient Evaluation of the
Josephus Function", Lemma 6. -/
public theorem josephus_add_eq_sub_of_minimal (k n m : ℕ)
    (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hmin : (∀ m' : ℕ, m' < m →
        MetaMathlibExt.josephus k n + k * m' ≤ n + m') ∧
      n + m < MetaMathlibExt.josephus k n + k * m)
    (hwrap : MetaMathlibExt.josephus k n + k * m ≤ 2 * (n + m)) :
    MetaMathlibExt.josephus k (n + m) =
      MetaMathlibExt.josephus k n + k * m - (n + m) := by
  cases m with
  | zero =>
    have hrange := (MetaMathlibExt.josephus_range k n hk hn).2
    simp only [Nat.mul_zero, Nat.add_zero] at hmin
    omega
  | succ m =>
    have hprev := josephus_add_eq_of_le k n m hk hn (hmin.1 m (Nat.lt_succ_self m))
    have hcross := hmin.2
    rw [Nat.add_succ, Nat.mul_succ, ← Nat.add_assoc] at hcross hwrap ⊢
    have hstep : n + m + 1 + 1 ≤ MetaMathlibExt.josephus k (n + m) + k ∧
        MetaMathlibExt.josephus k (n + m) + k ≤ 2 * (n + m + 1) := by
      rw [hprev]
      exact ⟨by omega, hwrap⟩
    simpa only [hprev, Nat.one_mul] using josephus_succ_eq_sub k (n + m) 1 hk (by omega)
      (by simpa only [Nat.one_mul] using hstep)

end MathlibExt.NumberTheory.JosephusWanted
