/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ReducedComplexities
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Set.Nat

/-!
# Reduced complexity and alternations of the Thue–Morse word

`rhoRed_thueMorse_odd` gives the recurrence for odd natural lengths by reflecting the
attainable change counts. `rhoRed_thueMorse_even` gives the reduced-complexity recurrences for
positive lengths congruent to zero and two modulo four. In every aligned block of four adjacent
pairs, the change indicators are 1, 0, 1, and the indicator at the corresponding position of the
original sequence.

`minAlt_maxAlt_four_mul` gives the quadrupling recurrences for alternation extrema at $n \ge 1$.
`minAlt_maxAlt_two_mul` gives the doubling recurrences for alternation extrema at $n \ge 2$:
adjacent pairs at even positions always alternate, and those at odd positions complement the
corresponding change indicator in the original sequence.

## References

* John M. Campbell, James D. Currie, and Narad Rampersad,
  [Reduced Complexities for Sequences Over Finite Alphabets](https://math.colgate.edu/~integers/aa34/aa34.pdf),
  INTEGERS 26 (2026), Article A34, pp. 1–15, Lemmas 1–3 and Theorem 1 (§2.1, pp. 4–7).
-/

namespace MathlibExt.Combinatorics.ReducedComplexitiesWanted

open MetaMathlibExt InfiniteWord
open scoped BigOperators

-- The second half of a block of length 2^(k+1) complements its first half.
private theorem thueMorse_shift (k i : ℕ) (hi : i < 2 ^ k) :
    thueMorse (2 ^ k + i) = !thueMorse i := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    decide +kernel
  | succ k ih =>
    rw [pow_succ] at hi ⊢
    obtain h | h : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
    · rw [show 2 ^ k * 2 + i = 2 * (2 ^ k + i / 2) by omega, thueMorse_double,
        ih _ (by omega), ← thueMorse_double (i / 2), ← h]
    · rw [show 2 ^ k * 2 + i = 2 * (2 ^ k + i / 2) + 1 by omega,
        thueMorse_double_add_one, ih _ (by omega), ← thueMorse_double_add_one (i / 2), ← h]

private def edge (i : ℕ) : ℕ := if thueMorse i = thueMorse (i + 1) then 0 else 1

private theorem edge_le_one (i : ℕ) : edge i ≤ 1 := by
  unfold edge
  split <;> decide

-- A length-(n+1) factor at i contains n adjacent pairs.
private def changes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => changes n (i + 1) + edge i

private theorem changes_snoc (n i : ℕ) :
    changes (n + 1) i = changes n i + edge (i + n) := by
  induction n generalizing i with
  | zero => simp [changes]
  | succ n ih =>
    change changes (n + 1) (i + 1) + edge i = changes n (i + 1) + edge i + _
    rw [ih, show i + 1 + n = i + (n + 1) by omega]
    omega

private theorem changes_shift (k n i : ℕ) (hi : i + n < 2 ^ k) :
    changes n (2 ^ k + i) = changes n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [changes, Nat.add_assoc, ih (i + 1) (by omega), edge,
      thueMorse_shift k i (by omega), thueMorse_shift k (i + 1) (by omega)]
    cases thueMorse i <;> cases thueMorse (i + 1) <;> rfl

-- Either first letter occurs with each attainable number of changes.
private theorem exists_start (n i : ℕ) (b : Bool) :
    ∃ j, thueMorse j = b ∧ changes n j = changes n i := by
  by_cases h : thueMorse i = b
  · exact ⟨i, h, rfl⟩
  let k := i + n
  have hk : i + n < 2 ^ k := Nat.lt_two_pow_self
  refine ⟨2 ^ k + i, ?_, changes_shift k n i hk⟩
  rw [thueMorse_shift k i (by omega)]
  cases b <;> cases ht : thueMorse i <;> simp_all

private def alternatingWord : Bool → ℕ → List Bool
  | b, 0 => [b]
  | b, n + 1 => b :: alternatingWord (!b) n

private theorem alternatingWord_length (b : Bool) (n : ℕ) :
    (alternatingWord b n).length = n + 1 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [alternatingWord, ih]

private theorem alternatingWord_injective :
    Function.Injective (fun p : Bool × ℕ => alternatingWord p.1 p.2) := by
  rintro ⟨b, n⟩ ⟨c, m⟩ h
  change alternatingWord b n = alternatingWord c m at h
  have hl := congrArg List.length h
  simp only [alternatingWord_length, Nat.add_right_cancel_iff] at hl
  subst m
  cases n <;> simpa [alternatingWord] using congrArg List.head? h

private theorem factorList_succ (n i : ℕ) :
    factorList thueMorse (n + 1) i = thueMorse i :: factorList thueMorse n (i + 1) := by
  simp only [factorList, List.ofFn_succ, factor_apply, Fin.val_zero, Nat.add_zero]
  congr 2
  funext j
  change thueMorse (i + (j.val + 1)) = thueMorse (i + 1 + j.val)
  congr 1
  omega

private theorem redWord_factor (n i : ℕ) :
    redWord (factorList thueMorse (n + 1) i) = alternatingWord (thueMorse i) (changes n i) := by
  induction n generalizing i with
  | zero =>
    simp [factorList, redWord, changes, alternatingWord]
  | succ n ih =>
    rw [factorList_succ, factorList_succ n (i + 1), redWord, ← factorList_succ, ih]
    by_cases h : thueMorse i = thueMorse (i + 1)
    · simp [h, changes, edge]
    · have h' : (!thueMorse i) = thueMorse (i + 1) := by
        cases hi : thueMorse i <;> cases hj : thueMorse (i + 1) <;> simp_all
      simp [h, changes, edge, alternatingWord, h']

private structure ChangeBounds (n lo hi : ℕ) : Prop where
  bounds : ∀ i, lo ≤ changes n i ∧ changes n i ≤ hi
  reachesLo : lo ∈ Set.range (changes n)
  reachesHi : hi ∈ Set.range (changes n)

private theorem exists_changeBounds (n : ℕ) : ∃ lo hi, ChangeBounds n lo hi := by
  have le_length (k i : ℕ) : changes k i ≤ k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [changes]
      exact Nat.add_le_add (ih _) (edge_le_one i)
  let s := Set.range (changes n)
  have hb : BddAbove s := ⟨n, fun _ ⟨i, hi⟩ => hi ▸ le_length n i⟩
  have hne : s.Nonempty := Set.range_nonempty _
  exact ⟨sInf s, sSup s, fun i =>
    ⟨Nat.sInf_le (Set.mem_range_self i), le_csSup hb (Set.mem_range_self i)⟩,
    Nat.sInf_mem hne, Nat.sSup_mem hne hb⟩

-- Sliding the window changes its count by at most one, so it takes every intermediate value.
private theorem changes_range {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    Set.range (changes n) = Set.Icc lo hi := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    exact h.bounds i
  intro x ⟨hlo, hhi⟩
  by_contra hmiss
  have ne (i : ℕ) : changes n i ≠ x := fun he => hmiss ⟨i, he⟩
  have side (i : ℕ) : changes n i < x ↔ changes n 0 < x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      have hs := changes_snoc n i
      change changes n (i + 1) + edge i = changes n i + edge (i + n) at hs
      have := edge_le_one i
      have := edge_le_one (i + n)
      have := ne i
      have := ne (i + 1)
      omega
  obtain ⟨i, hi'⟩ := h.reachesLo
  obtain ⟨j, hj⟩ := h.reachesHi
  have := (side i).trans (side j).symm
  have := ne i
  omega

private theorem changes_eq_sum (n i : ℕ) : changes n i =
    ∑ j ∈ Finset.range n, if thueMorse (i + j) = thueMorse (i + j + 1) then 0 else 1 := by
  induction n with
  | zero => simp [changes]
  | succ n ih => rw [changes_snoc, Finset.sum_range_succ, ih, edge]

/-- **Reduced Thue–Morse complexity from adjacent changes.** For length $n+1$ with $n$ a natural
number, the reduced factor complexity is twice the number of distinct change counts among
factors of that length. The two choices for the first bit occur with every attainable count. -/
public theorem rhoRed_thueMorse_eq_twice_ncard (n : ℕ) :
    rhoRed thueMorse (n + 1) = 2 * (Set.range fun i : ℕ =>
      ∑ j ∈ Finset.range n, if thueMorse (i + j) = thueMorse (i + j + 1) then 0 else 1).ncard := by
  rw [← funext (changes_eq_sum n)]
  let encode (p : Bool × ℕ) := alternatingWord p.1 p.2
  have words : (fun v => redWord (List.ofFn v)) '' factorSet thueMorse (n + 1) =
      encode '' (Set.univ ×ˢ Set.range (changes n)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨(thueMorse i, changes n i), ⟨Set.mem_univ _, Set.mem_range_self i⟩,
        (redWord_factor n i).symm⟩
    · rintro _ ⟨⟨b, a⟩, ⟨_, ⟨i, hi⟩⟩, rfl⟩
      obtain ⟨j, hj, hj'⟩ := exists_start n i b
      refine ⟨factor thueMorse (n + 1) j, ⟨j, rfl⟩, ?_⟩
      exact (redWord_factor n j).trans (by simp [encode, hj, hj', hi])
  rw [rhoRed, words, Set.ncard_image_of_injective _ alternatingWord_injective, Set.ncard_prod]
  simp

private theorem rhoRed_of_bounds {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    rhoRed thueMorse (n + 1) = 2 * (hi + 1 - lo) := by
  rw [rhoRed_thueMorse_eq_twice_ncard, ← funext (changes_eq_sum n), changes_range h]
  simp

/-- **Changes at even Thue–Morse indices.** For every natural number $i$, the adjacent bits at
indices $2i$ and $2i+1$ contribute one change. -/
public theorem thueMorse_change_double (i : ℕ) :
    (if thueMorse (2 * i) = thueMorse (2 * i + 1) then (0 : ℕ) else 1) = 1 := by
  rw [thueMorse_double, thueMorse_double_add_one]
  cases thueMorse i <;> rfl

private theorem edge_double (i : ℕ) : edge (2 * i) = 1 :=
  thueMorse_change_double i

private theorem edge_double_add_one (i : ℕ) : edge (2 * i + 1) = 1 - edge i := by
  simp only [edge, thueMorse_double_add_one, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
    thueMorse_double]
  cases thueMorse i <;> cases thueMorse (i + 1) <;> rfl

private theorem edge_four (i : ℕ) :
    edge (4 * i) = 1 ∧ edge (4 * i + 1) = 0 ∧
      edge (4 * i + 2) = 1 ∧ edge (4 * i + 3) = edge i := by
  rw [show 4 * i + 3 = 2 * (2 * i + 1) + 1 by omega,
    show 4 * i + 2 = 2 * (2 * i + 1) by omega, show 4 * i = 2 * (2 * i) by omega]
  simp [edge_double_add_one, edge_double]
  have := edge_le_one i
  omega

private theorem edge_four_prefix (i r : ℕ) (hr : r < 3) :
    edge (4 * i + r) = if r = 1 then 0 else 1 := by
  obtain ⟨h₀, h₁, h₂, _⟩ := edge_four i
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · exact h₀
  · exact h₁
  · exact h₂

private theorem changes_aligned (n i : ℕ) :
    changes (4 * n) (4 * i) = 2 * n + changes n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
    simp only [changes_snoc, ih]
    obtain ⟨h₀, h₁, h₂, h₃⟩ := edge_four (i + n)
    simp only [Nat.mul_add, Nat.add_assoc] at h₀ h₁ h₂ h₃ ⊢
    omega

-- Shifting the start by up to three positions replaces each removed edge by an equal one.
private theorem changes_four_mul (n i r : ℕ) (hr : r < 4) :
    changes (4 * n) (4 * i + r) = 2 * n + changes n i := by
  induction r with
  | zero => exact changes_aligned n i
  | succ r ih =>
    have hs := changes_snoc (4 * n) (4 * i + r)
    change changes (4 * n) (4 * i + r + 1) + edge (4 * i + r) = _ at hs
    rw [ih (by omega), show 4 * i + r + 4 * n = 4 * (i + n) + r by omega,
      edge_four_prefix i r (by omega), edge_four_prefix (i + n) r (by omega)] at hs
    exact Nat.add_right_cancel hs

private theorem bounds_four_add_one {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    ChangeBounds (4 * n + 1) (2 * n + lo) (2 * n + hi + 1) := by
  have count (i r : ℕ) (hr : r < 4) :
      changes (4 * n + 1) (4 * i + r) = 2 * n + changes n i + edge (4 * (i + n) + r) := by
    rw [changes_snoc, changes_four_mul n i r hr, show 4 * i + r + 4 * n = 4 * (i + n) + r by omega]
  constructor
  · intro j
    have hc := count (j / 4) (j % 4) (by omega)
    rw [show 4 * (j / 4) + j % 4 = j by omega] at hc
    have := h.bounds (j / 4)
    have := edge_le_one (4 * (j / 4 + n) + j % 4)
    omega
  · obtain ⟨i, hi⟩ := h.reachesLo
    exact ⟨4 * i + 1, by rw [count i 1 (by decide), (edge_four (i + n)).2.1, hi, Nat.add_zero]⟩
  · obtain ⟨i, hi⟩ := h.reachesHi
    exact ⟨4 * i + 0, by rw [count i 0 (by decide), Nat.add_zero, (edge_four (i + n)).1, hi]⟩

private theorem bounds_four_sub_one {n lo hi : ℕ} (hn : 0 < n) (h : ChangeBounds n lo hi) :
    ChangeBounds (4 * n - 1) (2 * n + lo - 1) (2 * n + hi) := by
  have count (i r : ℕ) (hr : r < 4) :
      changes (4 * n - 1) (4 * i + r) + edge (4 * i + r + (4 * n - 1)) =
        2 * n + changes n i := by
    rw [← changes_snoc, show 4 * n - 1 + 1 = 4 * n by omega, changes_four_mul n i r hr]
  constructor
  · intro j
    have hc := count (j / 4) (j % 4) (by omega)
    rw [show 4 * (j / 4) + j % 4 = j by omega] at hc
    have := h.bounds (j / 4)
    have := edge_le_one (j + (4 * n - 1))
    omega
  · obtain ⟨i, hi⟩ := h.reachesLo
    refine ⟨4 * i + 1, ?_⟩
    have hc := count i 1 (by decide)
    rw [show 4 * i + 1 + (4 * n - 1) = 4 * (i + n) by omega, (edge_four (i + n)).1, hi] at hc
    omega
  · obtain ⟨i, hi⟩ := h.reachesHi
    refine ⟨4 * i + 2, ?_⟩
    have hc := count i 2 (by decide)
    rw [show 4 * i + 2 + (4 * n - 1) = 4 * (i + n) + 1 by omega,
      (edge_four (i + n)).2.1, hi, Nat.add_zero] at hc
    exact hc

private theorem alternations_factor (n i : ℕ) :
    alternations (factorList thueMorse (n + 1) i) = changes n i := by
  induction n generalizing i with
  | zero => simp [factorList, alternations, changes]
  | succ n ih =>
    rw [factorList_succ (n + 1) i, changes, ← ih (i + 1), factorList_succ n (i + 1)]
    simp [alternations, List.countP_cons, edge]

private theorem extrema_of_bounds {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    minAlt (n + 1) = lo ∧ maxAlt (n + 1) = hi := by
  have counts : (fun v => alternations (List.ofFn v)) '' factorSet thueMorse (n + 1) =
      Set.Icc lo hi := by
    rw [factorSet, ← Set.range_comp', ← changes_range h]
    exact congrArg Set.range (funext (alternations_factor n))
  have hlohi := (h.bounds 0).1.trans (h.bounds 0).2
  rw [minAlt, maxAlt, counts]
  exact ⟨csInf_Icc hlohi, csSup_Icc hlohi⟩

-- Each pair of edges contributes one mandatory change and the complement of an old edge.
-- State the counts additively so that no subtraction of an edge count is needed.
private theorem changes_two_mul (n i : ℕ) :
    changes (2 * n) (2 * i) + changes n i = 2 * n ∧
      changes (2 * n) (2 * i + 1) + changes n i = 2 * n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have he := edge_le_one (i + n)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [changes_snoc, show 2 * i + 2 * n = 2 * (i + n) by omega,
      show 2 * i + (2 * n + 1) = 2 * (i + n) + 1 by omega,
      show 2 * i + 1 + 2 * n = 2 * (i + n) + 1 by omega,
      show 2 * i + 1 + (2 * n + 1) = 2 * (i + n + 1) by omega,
      edge_double, edge_double_add_one]
    omega

-- Reflection exchanges the two attained endpoints of the shorter change-count interval.
private theorem bounds_two_mul {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    ChangeBounds (2 * n) (2 * n - hi) (2 * n - lo) := by
  obtain ⟨iLo, hiLo⟩ := h.reachesLo
  obtain ⟨iHi, hiHi⟩ := h.reachesHi
  have hLo := (changes_two_mul n iLo).1
  have hHi := (changes_two_mul n iHi).1
  refine ⟨fun i => ?_, ⟨2 * iHi, by omega⟩, ⟨2 * iLo, by omega⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
  have hb := h.bounds j
  rcases hj with rfl | rfl
  · have := (changes_two_mul n j).1
    omega
  · have := (changes_two_mul n j).2
    omega

/-- **Reduced complexity of the Thue–Morse word at odd lengths.** Let $t$ be the Thue–Morse
sequence and $\rho^{\mathrm{red}}_t$ its reduced factor complexity. For every odd natural
number $n$, $\rho^{\mathrm{red}}_t(n) = \rho^{\mathrm{red}}_t((n+1)/2)$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Theorem 1. -/
public theorem rhoRed_thueMorse_odd (n : ℕ) (hn : Odd n) :
    rhoRed thueMorse n = rhoRed thueMorse ((n + 1) / 2) := by
  obtain ⟨m, hm⟩ := hn
  have hn : n = 2 * m + 1 := by omega
  subst n
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  obtain ⟨lo, hi, h⟩ := exists_changeBounds m
  rw [rhoRed_of_bounds (bounds_two_mul h), rhoRed_of_bounds h]
  obtain ⟨i, hi'⟩ := h.reachesHi
  have := (changes_two_mul m i).1
  have := h.bounds i
  omega

private theorem changes_two_mul_add_one (n i : ℕ) :
    changes (2 * n + 1) (2 * i) + changes n i = 2 * n + 1 ∧
      changes (2 * n + 1) (2 * i + 1) + changes (n + 1) i = 2 * n + 1 := by
  have h := changes_two_mul n i
  have he := edge_le_one (i + n)
  simp only [changes_snoc, show 2 * i + 2 * n = 2 * (i + n) by omega,
    show 2 * i + 1 + 2 * n = 2 * (i + n) + 1 by omega, edge_double, edge_double_add_one]
  omega

-- The witnesses rule out truncation when converting the attained bounds to signed differences.
private theorem extrema_of_add_bounds {n lo hi : ℕ}
    (bounds : ∀ i, n ≤ changes n i + hi ∧ changes n i + lo ≤ n)
    (reachesMin : ∃ i, changes n i + hi = n) (reachesMax : ∃ i, changes n i + lo = n) :
    (minAlt (n + 1) : ℤ) = (n : ℤ) - hi ∧ (maxAlt (n + 1) : ℤ) = (n : ℤ) - lo := by
  obtain ⟨i, hMin⟩ := reachesMin
  obtain ⟨j, hMax⟩ := reachesMax
  have h : ChangeBounds n (n - hi) (n - lo) := by
    refine ⟨fun k => ?_, ⟨i, by omega⟩, ⟨j, by omega⟩⟩
    have := bounds k
    omega
  have := extrema_of_bounds h
  omega

/-- **Doubling recurrences for Thue–Morse alternation extrema.** For a natural number $k$, let
$m_k$ and $M_k$ be the least and the largest number of alternations (positions where two adjacent
letters differ) among the length-$k$ factors of the Thue–Morse sequence. Then for every $n \ge 2$,
$m_{2n} = 2n - 1 - M_{n+1}$, $M_{2n} = 2n - 1 - m_n$, $m_{2n+1} = 2n - M_{n+1}$ and
$M_{2n+1} = 2n - m_{n+1}$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 2. -/
public theorem minAlt_maxAlt_two_mul (n : ℕ) (hn : 2 ≤ n) :
    (minAlt (2 * n) : ℤ) = 2 * n - 1 - maxAlt (n + 1) ∧
      (maxAlt (2 * n) : ℤ) = 2 * n - 1 - minAlt n ∧
      (minAlt (2 * n + 1) : ℤ) = 2 * n - maxAlt (n + 1) ∧
      (maxAlt (2 * n + 1) : ℤ) = 2 * n - minAlt (n + 1) := by
  have hn' : n - 1 + 1 = n := by omega
  obtain ⟨lo, hi, h⟩ := exists_changeBounds n
  obtain ⟨lo', hi', h'⟩ := exists_changeBounds (n - 1)
  obtain ⟨hmin, hmax⟩ := extrema_of_bounds h
  have hmin' := (extrema_of_bounds h').1
  rw [hn'] at hmin'
  rw [hmin, hmax, hmin']
  obtain ⟨iLo, hiLo⟩ := h.reachesLo
  obtain ⟨iHi, hiHi⟩ := h.reachesHi
  obtain ⟨iLo', hiLo'⟩ := h'.reachesLo
  -- A factor of even length has one fewer edge than a factor of odd length.
  have evenCount (i : ℕ) := changes_two_mul_add_one (n - 1) i
  simp only [hn', show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at evenCount
  -- Extending the short window by an edge cannot decrease its count. The even-start
  -- factors attain the maximum using the short window; the odd-start factors attain
  -- the minimum using the long window.
  have evenBounds (i : ℕ) :
      2 * n - 1 ≤ changes (2 * n - 1) i + hi ∧ changes (2 * n - 1) i + lo' ≤ 2 * n - 1 := by
    obtain ⟨j, hj⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
    have hs := changes_snoc (n - 1) j
    rw [hn'] at hs
    have hlo := (h'.bounds j).1
    have hhi := (h.bounds j).2
    rcases hj with rfl | rfl
    · have := (evenCount j).1
      omega
    · have := (evenCount j).2
      omega
  have heven := extrema_of_add_bounds evenBounds
    ⟨2 * iHi + 1, by rw [← hiHi]; exact (evenCount iHi).2⟩
    ⟨2 * iLo', by rw [← hiLo']; exact (evenCount iLo').1⟩
  rw [show 2 * n - 1 + 1 = 2 * n by omega] at heven
  -- For odd length both start parities use the same smaller window.
  have oddBounds (i : ℕ) :
      2 * n ≤ changes (2 * n) i + hi ∧ changes (2 * n) i + lo ≤ 2 * n := by
    obtain ⟨j, hj⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
    have hb := h.bounds j
    rcases hj with rfl | rfl
    · have := (changes_two_mul n j).1
      omega
    · have := (changes_two_mul n j).2
      omega
  obtain ⟨hoddMin, hoddMax⟩ := extrema_of_add_bounds oddBounds
    ⟨2 * iHi, by rw [← hiHi]; exact (changes_two_mul n iHi).1⟩
    ⟨2 * iLo, by rw [← hiLo]; exact (changes_two_mul n iLo).1⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Quadrupling recurrences for Thue–Morse alternation extrema.** For a natural number $k$, let
$m_k$ and $M_k$ be the least and the largest number of alternations (positions where two adjacent
letters differ) among the length-$k$ factors of the Thue–Morse sequence. Then for every $n \ge 1$,
$m_{4n} = 2n - 1 + m_{n+1}$, $M_{4n} = 2n + M_{n+1}$, $m_{4n+2} = 2n + m_{n+1}$ and
$M_{4n+2} = 2n + 1 + M_{n+1}$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 3. -/
public theorem minAlt_maxAlt_four_mul (n : ℕ) (hn : 1 ≤ n) :
    (minAlt (4 * n) : ℤ) = 2 * n - 1 + minAlt (n + 1) ∧
      (maxAlt (4 * n) : ℤ) = 2 * n + maxAlt (n + 1) ∧
      (minAlt (4 * n + 2) : ℤ) = 2 * n + minAlt (n + 1) ∧
      (maxAlt (4 * n + 2) : ℤ) = 2 * n + 1 + maxAlt (n + 1) := by
  obtain ⟨lo, hi, h⟩ := exists_changeBounds n
  obtain ⟨hmin, hmax⟩ := extrema_of_bounds h
  obtain ⟨hmin₄, hmax₄⟩ := extrema_of_bounds (bounds_four_sub_one hn h)
  obtain ⟨hmin₂, hmax₂⟩ := extrema_of_bounds (bounds_four_add_one h)
  rw [show 4 * n - 1 + 1 = 4 * n by omega] at hmin₄ hmax₄
  rw [show 4 * n + 1 + 1 = 4 * n + 2 by rfl] at hmin₂ hmax₂
  omega

/-- **Reduced complexity of the Thue–Morse word at even lengths.** Let $t$ be the Thue–Morse
sequence and $\rho^{\mathrm{red}}_t$ its reduced factor complexity. For every natural number
$m \ge 1$, $\rho^{\mathrm{red}}_t(4m) = \rho^{\mathrm{red}}_t(m+1) + 2$, and for every natural
number $m \ge 0$, $\rho^{\mathrm{red}}_t(4m+2) = \rho^{\mathrm{red}}_t(m+1) + 2$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Theorem 1. -/
public theorem rhoRed_thueMorse_even (m : ℕ) :
    rhoRed thueMorse (4 * (m + 1)) = rhoRed thueMorse (m + 2) + 2 ∧
      rhoRed thueMorse (4 * m + 2) = rhoRed thueMorse (m + 1) + 2 := by
  constructor
  · obtain ⟨lo, hi, h⟩ := exists_changeBounds (m + 1)
    have hf := rhoRed_of_bounds (bounds_four_sub_one (by omega) h)
    rw [show 4 * (m + 1) - 1 + 1 = 4 * (m + 1) by omega] at hf
    rw [hf, rhoRed_of_bounds h]
    have := h.bounds 0
    omega
  · obtain ⟨lo, hi, h⟩ := exists_changeBounds m
    rw [rhoRed_of_bounds (bounds_four_add_one h), rhoRed_of_bounds h]
    have := h.bounds 0
    omega

end MathlibExt.Combinatorics.ReducedComplexitiesWanted
