/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sun's conjecture `s₂(n) = 4n + 1` on zero-sum problems of new types is false

For `r ≥ 1` and `n ≥ 2`, the invariant `s_r(n)` measures how long a sequence of vectors in `ℤ^r`
must be, when no term is divisible by `n`, before it is forced to contain `n` terms whose sum is
divisible by `n` in every coordinate but not by `n²` in some coordinate.
In *On zero-sum problems of new types* (arXiv:2606.18234, Conjecture 1.2), Sun conjectured `s₂(n) = 4n + 1` for every `n > 2`.

This file formalizes the two-dimensional construction of Y. Li, S. Ling, Z. Sun and S. Zhu,
*Proofs and disproofs of some conjectures on zero-sum problems of new types*
(arXiv:2610.19965, Theorem 1.1 and Remark 1.1). Their sequence `A_{2,n}` has `n - 1` copies of
each of the six vectors `(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)`.
If `n` of its terms have a sum that is zero modulo `n`, then, with
`c_t ≤ n - 1` the number of chosen terms equal to the `t`-th vector and `∑ c_t = n`, both
coordinates `c₀ - c₁ + c₄ - c₅` and `c₂ - c₃ + c₄ - c₅` are multiples of `n` of absolute value at
most `n`, and a short case check shows both are `0`, so the sum is zero modulo `n²`.

## Main declarations

- `HasNewZeroSum`: some `n` terms of a sequence sum to zero modulo `n` but not modulo `n²`.
- `SunConjecture`: the statement that `s₂(n) = 4n + 1` for every `n > 2`.
- `exists_free_sequence`: a sequence of `6 (n - 1)` vectors with no such `n` terms.
- `not_isLeast_four_mul_add_one`: `4n + 1` is not the least length for `n ≥ 4`.
- `sunConjecture_false`: `¬ SunConjecture`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SunZeroSum

open Finset

/-- **Zero-sum of the new type.** A sequence $v_0, \dots, v_{N-1}$ of vectors in $\mathbb{Z}^r$
has an $n$-term zero-sum of the new type if there is a set $S$ of exactly $n$ indices such that
every coordinate of $\sum_{j \in S} v_j$ is divisible by $n$ and some coordinate is not
divisible by $n^2$.

Source: Z.-W. Sun, *On zero-sum problems of new types*, arXiv:2606.18234v5, Definition 1.3(i),
p. 3. -/
def HasNewZeroSum {r N : ℕ} (n : ℕ) (v : Fin N → Fin r → ℤ) : Prop :=
  ∃ S : Finset (Fin N), S.card = n ∧ (∀ i, (n : ℤ) ∣ ∑ j ∈ S, v j i) ∧
    ¬ ∀ i, (n : ℤ) ^ 2 ∣ ∑ j ∈ S, v j i

/-- **Sun's conjecture $s_2(n) = 4n + 1$.** For every integer $n \ge 3$, $4n + 1$ is the least
$N$ with this property: among any $N$ vectors in $\mathbb{Z}^2$, none congruent to $0$ modulo
$n$, some $n$ (at distinct indices) have a sum whose coordinates are all divisible by $n$ and
not all divisible by $n^2$.

Source: Z.-W. Sun, *On zero-sum problems of new types*, arXiv:2606.18234v5, Conjecture 1.2,
p. 4 (the part on $s_2(n)$), with $s_2(n)$ as in Definition 1.3(i), p. 3. -/
def SunConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    IsLeast {N : ℕ | ∀ v : Fin N → Fin 2 → ℤ, (∀ j, ∃ i, ¬ (n : ℤ) ∣ v j i) → HasNewZeroSum n v}
      (4 * n + 1)

/-- The six vectors `(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)`, indexed by `t < 6`. -/
private def hexVec (t : ℕ) : Fin 2 → ℤ :=
  if t = 0 then ![1, 0] else if t = 1 then ![-1, 0] else if t = 2 then ![0, 1]
    else if t = 3 then ![0, -1] else if t = 4 then ![1, 1] else ![-1, -1]

/-- The first `N` terms of the sequence with `n - 1` copies of each of the six vectors `hexVec t`
(block `t` is the index range `[t (n - 1), (t + 1) (n - 1))`). -/
private def hexSeq (n N : ℕ) : Fin N → Fin 2 → ℤ := fun j => hexVec (j.1 / (n - 1))

/-- The terms of `hexSeq` are nonzero modulo `n` when `n ≥ 2` and `N ≤ 6 (n - 1)`. -/
private theorem hexSeq_nonzero {n N : ℕ} (hn : 2 ≤ n) (hN : N ≤ 6 * (n - 1)) (j : Fin N) :
    ∃ i, ¬ (n : ℤ) ∣ hexSeq n N j i := by
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hnd : ¬ (n : ℤ) ∣ 1 := by
    intro h
    have := Int.le_of_dvd one_pos h
    omega
  have hnd' : ¬ (n : ℤ) ∣ -1 := by
    intro h
    exact hnd (by simpa using h)
  have hlt : j.1 / (n - 1) < 6 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have := j.2
    omega
  unfold hexSeq hexVec
  generalize j.1 / (n - 1) = t at hlt ⊢
  interval_cases t <;> simp [hnd, hnd']

/-- For `n ≥ 2`, let `c₀, …, c₅ ≤ n - 1` be counts with sum `n`.
If the coordinate sums `c₀ - c₁ + c₄ - c₅` and `c₂ - c₃ + c₄ - c₅` are multiples of
`n`, both sums equal zero. -/
private theorem coord_sums_zero (n c0 c1 c2 c3 c4 c5 : ℕ) (hn : 2 ≤ n) (b0 : c0 ≤ n - 1)
    (b1 : c1 ≤ n - 1) (b2 : c2 ≤ n - 1) (b3 : c3 ≤ n - 1) (b4 : c4 ≤ n - 1) (b5 : c5 ≤ n - 1)
    (htot : c0 + c1 + c2 + c3 + c4 + c5 = n)
    (ha : (n : ℤ) ∣ (c0 : ℤ) - c1 + c4 - c5) (hb : (n : ℤ) ∣ (c2 : ℤ) - c3 + c4 - c5) :
    (c0 : ℤ) - c1 + c4 - c5 = 0 ∧ (c2 : ℤ) - c3 + c4 - c5 = 0 := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hk1 : k ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ k := by omega
    nlinarith
  have hk2 : -1 ≤ k := by
    by_contra h
    have h2 : k ≤ -2 := by omega
    nlinarith
  have hl1 : l ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ l := by omega
    nlinarith
  have hl2 : -1 ≤ l := by
    by_contra h
    have h2 : l ≤ -2 := by omega
    nlinarith
  interval_cases k <;> interval_cases l <;> omega

/-- If every index `j ∈ S` lies in one of the six blocks
(`j / (n - 1) < 6`), the sum of the hexagon sequence over `S` equals the sum over `t < 6`
of `c t` times `hexVec t` in the given coordinate, where `c t` counts the indices of
`S` in block `t`. -/
private theorem sum_hexSeq {n N : ℕ} (S : Finset (Fin N)) (i : Fin 2) (c : ℕ → ℕ)
    (hc : ∀ t, c t = (S.filter (fun j : Fin N => j.1 / (n - 1) = t)).card)
    (hmaps : ∀ j ∈ S, j.1 / (n - 1) ∈ range 6) :
    ∑ j ∈ S, hexSeq n N j i = ∑ t ∈ range 6, (c t : ℤ) * hexVec t i := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => hexVec t i) (fun j hj => by
    simp only [hexSeq]
    rw [(mem_filter.1 hj).2]), Finset.sum_const, nsmul_eq_mul, hc t]

/-- For `n ≥ 2`, the block `t` of a set `S` of indices
(the indices `j ∈ S` with `j / (n - 1) = t`) has at most `n - 1` elements. -/
private theorem block_card_le {n N : ℕ} (hn : 2 ≤ n) (S : Finset (Fin N)) (t : ℕ) :
    (S.filter (fun j : Fin N => j.1 / (n - 1) = t)).card ≤ n - 1 := by
  calc (S.filter (fun j : Fin N => j.1 / (n - 1) = t)).card
      ≤ (Finset.Ico (t * (n - 1)) ((t + 1) * (n - 1))).card := by
        refine Finset.card_le_card_of_injOn (fun j => j.1) ?_ ?_
        · intro j hj
          have hj' : j.1 / (n - 1) = t := (mem_filter.1 (Finset.mem_coe.1 hj)).2
          have h1 := Nat.div_add_mod j.1 (n - 1)
          have h2 : j.1 % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
          rw [hj'] at h1
          simp only [mem_Ico, Finset.mem_coe]
          generalize n - 1 = m at h1 h2 ⊢
          generalize j.1 % m = r at h1 h2
          have e1 : m * t = t * m := Nat.mul_comm m t
          have e2 : (t + 1) * m = t * m + m := by ring
          constructor <;> omega
        · intro a _ b _ h
          exact Fin.ext h
    _ = n - 1 := by
        rw [Nat.card_Ico, add_mul, one_mul]
        omega

/-- The hexagon sequence of length `N ≤ 6 (n - 1)` has no `n` terms whose sum is zero modulo `n`
but not modulo `n²`. -/
private theorem not_hasNewZeroSum_hexSeq {n N : ℕ} (hn : 2 ≤ n) (hN : N ≤ 6 * (n - 1)) :
    ¬ HasNewZeroSum n (hexSeq n N) := by
  rintro ⟨S, hcard, hdvd, hnot⟩
  have hmaps : ∀ j ∈ S, j.1 / (n - 1) ∈ range 6 := by
    intro j _
    rw [mem_range, Nat.div_lt_iff_lt_mul (by omega)]
    have := j.2
    omega
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ t, c t = (S.filter (fun j : Fin N => j.1 / (n - 1) = t)).card :=
    ⟨fun t => (S.filter (fun j : Fin N => j.1 / (n - 1) = t)).card, fun t => rfl⟩
  have hb : ∀ t, c t ≤ n - 1 := fun t => by rw [hc t]; exact block_card_le hn S t
  have htot : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 = n := by
    rw [← hcard, Finset.card_eq_sum_card_fiberwise hmaps]
    simp [Finset.sum_range_succ, hc]
  have e0 : ∑ j ∈ S, hexSeq n N j 0 = (c 0 : ℤ) - c 1 + c 4 - c 5 := by
    rw [sum_hexSeq S 0 c hc hmaps]
    simp [Finset.sum_range_succ, hexVec]
    ring
  have e1 : ∑ j ∈ S, hexSeq n N j 1 = (c 2 : ℤ) - c 3 + c 4 - c 5 := by
    rw [sum_hexSeq S 1 c hc hmaps]
    simp [Finset.sum_range_succ, hexVec]
    ring
  obtain ⟨z0, z1⟩ := coord_sums_zero n (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) hn (hb 0) (hb 1) (hb 2)
    (hb 3) (hb 4) (hb 5) htot (by rw [← e0]; exact hdvd 0) (by rw [← e1]; exact hdvd 1)
  apply hnot
  rw [Fin.forall_fin_two]
  exact ⟨by rw [e0, z0]; exact dvd_zero _, by rw [e1, z1]; exact dvd_zero _⟩

/-- **A sequence of $6(n-1)$ vectors with no zero-sum of the new type.** For every integer
$n \ge 2$ there are $6(n-1)$ vectors in $\mathbb{Z}^2$, none congruent to $0$ modulo $n$, such
that no $n$ of them (at distinct indices) have a sum whose coordinates are all divisible by
$n$ and not all divisible by $n^2$.

Source: Y. Li, S. Ling, Z. Sun and S. Zhu, *Proofs and disproofs of some conjectures on
zero-sum problems of new types*, arXiv:2610.19965v1, Theorem 1.1, p. 3, at $r = 2$. -/
theorem exists_free_sequence {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Fin (6 * (n - 1)) → Fin 2 → ℤ, (∀ j, ∃ i, ¬ (n : ℤ) ∣ v j i) ∧ ¬ HasNewZeroSum n v :=
  ⟨hexSeq n (6 * (n - 1)), hexSeq_nonzero hn le_rfl, not_hasNewZeroSum_hexSeq hn le_rfl⟩

/-- **$4n + 1$ is not the least length for $n \ge 4$.** For every integer $n \ge 4$, $4n + 1$ is
not the least $N$ such that among any $N$ vectors in $\mathbb{Z}^2$, none congruent to $0$
modulo $n$, some $n$ (at distinct indices) have a sum whose coordinates are all divisible by
$n$ and not all divisible by $n^2$.

Source: Y. Li, S. Ling, Z. Sun and S. Zhu, arXiv:2610.19965v1, Remark 1.1, p. 3. -/
theorem not_isLeast_four_mul_add_one {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsLeast {N : ℕ | ∀ v : Fin N → Fin 2 → ℤ, (∀ j, ∃ i, ¬ (n : ℤ) ∣ v j i) →
      HasNewZeroSum n v} (4 * n + 1) := by
  rintro ⟨hmem, -⟩
  exact not_hasNewZeroSum_hexSeq (n := n) (N := 4 * n + 1) (by omega) (by omega)
    (hmem (hexSeq n (4 * n + 1)) (hexSeq_nonzero (by omega) (by omega)))

/-- **Refutation of Sun's conjecture $s_2(n) = 4n + 1$.** The equality fails at $n = 4$.

Source: Y. Li, S. Ling, Z. Sun and S. Zhu, *Proofs and disproofs of some conjectures on zero-sum
problems of new types*, arXiv:2610.19965v1, Remark 1.1, p. 3. -/
theorem sunConjecture_false : ¬ SunConjecture :=
  fun h => not_isLeast_four_mul_add_one (n := 4) le_rfl (h 4 (by norm_num))

end MathlibExt.Combinatorics.SunZeroSum
