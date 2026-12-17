/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadter
import Mathlib.Tactic.IntervalCases

/-!
# The five-cycle of the padded three-term Hofstadter-like recurrence

Let $K \ge 3$ be a natural number, $\mu$ an integer and $a_4, \dots, a_K$ arbitrary integers, and
run the padded three-term Hofstadter-like recurrence from the initial conditions
$1, 2, 3, a_4, \dots, a_K, K + \mu, 3, K + 3, K + \mu + 1, 5$. While $\mu$ is large compared with
the index, the terms from index $K + 1$ on follow a pattern of period five: the term at index
$K + 5k + r$, for $r < 5$, is $5$, $K + 3k + \mu$, $3$, $K + 5k + 3$ or $K + 3k + \mu + 1$
according as $r = 0, 1, 2, 3$ or $4$. This holds at every index $K + 5k + r \ge K + 1$ with
$2k + \min(r + 2, 4) \le \mu$, in particular at every index from $K + 1$ through
$K + \lfloor (5\mu - 15)/2 \rfloor$.

## Main results

* `threeTermHofstadter_fiveCycle_of_le`: the five-cycle at every index $K + 5k + r \ge K + 1$
  with $2k + \min(r + 2, 4) \le \mu$.
* `threeTermHofstadter_fiveCycle`: the five-cycle from index $K + 1$ through
  $K + \lfloor (5\mu - 15)/2 \rfloor$, for $\mu \ge 1$.

## Implementation notes

Let $n = K + 5k + r \ge K + 6$ with $2k + \min(r + 2, 4) \le \mu$, and suppose the terms before
index $n$ follow the pattern. The recurrence then reads $B(n - 1)$, $B(n - 2)$, $B(n - 3)$, and
after them only the three fixed terms $B(1) = 1$, $B(2) = 2$, $B(3) = 3$, terms of the pattern at
most five places back, and padded zeros: whenever $B(n - i)$ is a term $K + 3j + \mu$ or
$K + 3j + \mu + 1$ of the pattern, the bound makes $n - B(n - i)$ nonpositive. So the term at
index $n$ follows the pattern and never depends on $a_4, \dots, a_K$, and the bound at $n$ implies
the bound at every smaller index. The prefix invariant, seed check and backward-shift argument
adapt `Pattern`, `pattern_seed`, `next` and `pattern_push` in `ThreeTermHofstadterSixteenCycleOne`.

## References

* [N. Fox, *The Behavior of a Three-Term Hofstadter-Like Recurrence with Linear Initial
  Conditions* (Lemma 5, p. 14)][fox2024hofstadter]
-/

namespace MetaMathlibExt
namespace threeTermHofstadter_fiveCycle

-- The term of the pattern at index `K + 5k + r`, for `r < 5`.
private def value (K : ℕ) (mu : ℤ) (k r : ℕ) : ℤ :=
  [5, K + 3 * k + mu, 3, K + 5 * k + 3, K + 3 * k + mu + 1].getD r 0

private def seed (K : ℕ) (a : List ℤ) (mu : ℤ) : List ℤ :=
  [1, 2, 3] ++ a ++ [K + mu, 3, K + 3, K + mu + 1, 5]

-- Only these parts of a computed prefix are ever read: the first three terms and the pattern
-- from index `K + 1` on. In particular, nothing about the arbitrary block is needed.
private structure Pattern (K : ℕ) (mu : ℤ) (xs : Array ℤ) : Prop where
  start (j : ℤ) : 1 ≤ j → j ≤ 3 → threeTermHofstadterLookup true xs j = some j
  cycle (k r : ℕ) : r < 5 → (K : ℤ) + 1 ≤ K + 5 * (k : ℤ) + r →
    (K : ℤ) + 5 * (k : ℤ) + r ≤ xs.size →
    threeTermHofstadterLookup true xs (K + 5 * (k : ℤ) + r) = some (value K mu k r)

private theorem length_seed {K : ℕ} (hK : 3 ≤ K) {a : List ℤ} (ha : a.length = K - 3)
    (mu : ℤ) : (seed K a mu).length = K + 5 := by
  simp only [seed, List.length_append, List.length_cons, List.length_nil, ha]
  omega

private theorem pattern_seed {K : ℕ} (hK : 3 ≤ K) {a : List ℤ} (ha : a.length = K - 3)
    (mu : ℤ) : Pattern K mu (seed K a mu).toArray := by
  have hfront : ([1, 2, 3] ++ a).length = K := by
    simp only [List.length_append, List.length_cons, List.length_nil, ha]
    omega
  constructor
  · intro j hj hj'
    rw [threeTermHofstadterLookup_of_pos _ _ (by omega), List.getElem?_toArray, seed,
      List.getElem?_append_left (by rw [hfront]; omega),
      List.getElem?_append_left (by simp only [List.length_cons, List.length_nil]; omega)]
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;> rfl
  · intro k r hr hlo hhi
    simp only [List.size_toArray, length_seed hK ha] at hhi
    rw [threeTermHofstadterLookup_of_pos _ _ (by omega), List.getElem?_toArray, seed,
      List.getElem?_append_right (by rw [hfront]; omega), hfront,
      show ((K : ℤ) + 5 * (k : ℤ) + r - 1).toNat - K = 5 * k + r - 1 by omega]
    -- Cycle zero contributes residues 1–4; cycle one contributes residue 0.
    rcases (show (k = 0 ∧ 1 ≤ r) ∨ (k = 1 ∧ r = 0) by omega) with ⟨rfl, hr₁⟩ | ⟨rfl, rfl⟩
    · interval_cases r <;> simp [value, List.getD]
    · simp [value, List.getD]

private theorem next {K q r : ℕ} {mu : ℤ} {xs : Array ℤ} (p : Pattern K mu xs)
    (hstart : K + 5 ≤ xs.size) (hr : r < 5)
    (hn : (xs.size : ℤ) + 1 = K + 5 * ((q + 1 : ℕ) : ℤ) + r)
    (hmu : 2 * ((q + 1 : ℕ) : ℤ) + min ((r : ℤ) + 2) 4 ≤ mu) :
    threeTermHofstadterNext true xs = some (value K mu (q + 1) r) := by
  -- The predecessors and the shift by 5 are at most one cycle back.
  have back (i : ℤ) (hi : 1 ≤ i) (hi' : i ≤ 5) :
      threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - i) =
        some (if i ≤ r then value K mu (q + 1) ((r : ℤ) - i).toNat
          else value K mu q ((r : ℤ) + 5 - i).toNat) := by
    split
    · rw [show (xs.size : ℤ) + 1 - i =
        K + 5 * ((q + 1 : ℕ) : ℤ) + ↑((r : ℤ) - i).toNat by omega]
      exact p.cycle (q + 1) _ (by omega) (by omega) (by omega)
    · rw [show (xs.size : ℤ) + 1 - i =
        K + 5 * (q : ℤ) + ↑((r : ℤ) + 5 - i).toNat by omega]
      exact p.cycle q _ (by omega) (by omega) (by omega)
  have start (j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
      threeTermHofstadterLookup true xs j = some j :=
    p.start j hj hj'
  rw [threeTermHofstadterNext_eq _ _ (back 1 (by decide) (by decide))
    (back 2 (by decide) (by decide)) (back 3 (by decide) (by decide))]
  -- Every remaining lookup is a padded zero, one of the first three terms, or a shift by 3 or 5.
  interval_cases r <;>
    dsimp [value, List.getD, List.getElem?_cons_zero, Option.getD_some] <;>
    simp (disch := omega) only [threeTermHofstadterLookup_true_of_nonpos, start,
      back 3 (by decide) (by decide), back 5 (by decide) (by decide),
      Option.bind_some, Option.map_some, Option.some.injEq] <;>
    dsimp [value, List.getD, List.getElem?_cons_zero, Option.getD_some] <;>
    omega

private theorem pattern_push {K k r : ℕ} {mu : ℤ} {xs : Array ℤ}
    (p : Pattern K mu xs) (hsize : 3 ≤ xs.size) (hr : r < 5)
    (hn : (xs.size : ℤ) + 1 = K + 5 * (k : ℤ) + r) :
    Pattern K mu (xs.push (value K mu k r)) := by
  constructor
  · intro j hj hj'
    simpa only [threeTermHofstadterLookup_push, show j ≠ (xs.size : ℤ) + 1 by omega,
      ite_false] using p.start j hj hj'
  · intro q s hs hlo hhi
    rw [threeTermHofstadterLookup_push]
    split
    · have hq : q = k := by omega
      have hs' : s = r := by omega
      rw [hq, hs']
    · simp only [Array.size_push, Nat.cast_add, Nat.cast_one] at hhi
      exact p.cycle q s hs hlo (by omega)

end threeTermHofstadter_fiveCycle

open threeTermHofstadter_fiveCycle

/-- **Five-cycle of the three-term Hofstadter-like recurrence for large $\mu$.** Let
$K \ge 3$ be a natural number, $\mu$ an integer, and $a_4, \dots, a_K$ arbitrary integers. Let
$B$ be the sequence given by $B(n) = B(n - B(n-1)) + B(n - B(n-2)) + B(n - B(n-3))$, padded with
$B(n) = 0$ for $n \le 0$, with initial conditions
$1, 2, 3, a_4, \dots, a_K, K + \mu, 3, K + 3, K + \mu + 1, 5$ at the indices $1, \dots, K + 5$.
Then for all natural numbers $k$ and $r < 5$ with $K + 1 \le K + 5k + r$ and
$2k + \min(r + 2, 4) \le \mu$, the term $B(K + 5k + r)$ can be computed, and it equals $5$,
$K + 3k + \mu$, $3$, $K + 5k + 3$ or $K + 3k + \mu + 1$ according as $r = 0, 1, 2, 3$ or $4$.

Source: [N. Fox, *The Behavior of a Three-Term Hofstadter-Like Recurrence with Linear Initial
Conditions* (Lemma 5, p. 14)][fox2024hofstadter], which is stated there for $\mu \ge 1$ and the
indices from $K + 1$ through $K + \lfloor (5\mu - 15)/2 \rfloor$; derived here at the other
indices. -/
public theorem threeTermHofstadter_fiveCycle_of_le {K : ℕ} (hK : 3 ≤ K) {mu : ℤ}
    (a : List ℤ) (ha : a.length = K - 3) (k r : ℕ) (hr : r < 5) (hlo : K + 1 ≤ K + 5 * k + r)
    (hle : 2 * (k : ℤ) + min ((r : ℤ) + 2) 4 ≤ mu) :
    threeTermHofstadterTerm true ([1, 2, 3] ++ a ++ [K + mu, 3, K + 3, K + mu + 1, 5])
        (K + 5 * k + r) =
      some ([5, K + 3 * k + mu, 3, K + 5 * k + 3, K + 3 * k + mu + 1].getD r 0 : ℤ) := by
  let n := K + 5 * k + r
  change threeTermHofstadterTerm true (seed K a mu) n = some (value K mu k r)
  have hn : (n : ℤ) = K + 5 * (k : ℤ) + r := by simp [n]
  have hlen : (seed K a mu).toArray.size = K + 5 := by
    rw [List.size_toArray, length_seed hK ha]
  refine threeTermHofstadterTerm_of_invariant true (seed K a mu) n
    (P := fun xs => K + 5 ≤ xs.size ∧ Pattern K mu xs)
    ⟨hlen.ge, pattern_seed hK ha mu⟩ ?_ ?_
  · intro xs ⟨hsize, hp⟩ hlt
    -- Write the next index as `K + 5 (q + 1) + s`; the bound at `n` gives the bound there.
    obtain ⟨q, s, hs, hindex⟩ : ∃ q s : ℕ, s < 5 ∧
        (xs.size : ℤ) + 1 = K + 5 * ((q + 1 : ℕ) : ℤ) + s :=
      ⟨(xs.size + 1 - (K + 5)) / 5, (xs.size + 1 - (K + 5)) % 5, by omega, by omega⟩
    have hmu : 2 * ((q + 1 : ℕ) : ℤ) + min ((s : ℤ) + 2) 4 ≤ mu := by omega
    exact ⟨_, next hp hsize hs hindex hmu, by simp only [Array.size_push]; omega,
      pattern_push hp (by omega) hs hindex⟩
  · intro xs ⟨_, hp⟩ hs
    rw [hn]
    exact hp.cycle k r hr (by omega) (by omega)

-- `hmu` belongs to the source's statement, which this theorem keeps; the bounds `hlo` and `hhi`
-- already force `mu ≥ 4`, and the proof does not use `hmu`. The general form
-- `threeTermHofstadter_fiveCycle_of_le` states the five-cycle without it.
set_option linter.unusedVariables false in
/-- **Five-cycle lemma for the three-term Hofstadter-like recurrence.** Let $K \ge 3$ be a
natural number, $\mu \ge 1$ an integer, and $a_4, \dots, a_K$ arbitrary integers. Let $B$ be
the sequence given by $B(n) = B(n - B(n-1)) + B(n - B(n-2)) + B(n - B(n-3))$, padded with
$B(n) = 0$ for $n \le 0$, with initial conditions
$1, 2, 3, a_4, \dots, a_K, K + \mu, 3, K + 3, K + \mu + 1, 5$ at the indices $1, \dots, K + 5$.
Then for all natural numbers $k$ and $r < 5$ with
$K + 1 \le K + 5k + r \le K + \lfloor (5\mu - 15)/2 \rfloor$, the term $B(K + 5k + r)$ can be
computed, and it equals $5$, $K + 3k + \mu$, $3$, $K + 5k + 3$ or $K + 3k + \mu + 1$ according
as $r = 0, 1, 2, 3$ or $4$.

Source: Nathan Fox, *The Behavior of a Three-Term Hofstadter-Like Recurrence with Linear
Initial Conditions*, Journal of Integer Sequences 27 (2024), Article 24.7.4, Lemma 5,
citing the author's thesis, Proposition 9.10 (`jis-2024-24.7.4-lem-5`). -/
@[nolint unusedArguments]
public theorem threeTermHofstadter_fiveCycle {K : ℕ} (hK : 3 ≤ K) {mu : ℤ} (hmu : 1 ≤ mu)
    (a : List ℤ) (ha : a.length = K - 3) (k r : ℕ) (hr : r < 5) (hlo : K + 1 ≤ K + 5 * k + r)
    (hhi : ((K + 5 * k + r : ℕ) : ℤ) ≤ K + (5 * mu - 15) / 2) :
    threeTermHofstadterTerm true ([1, 2, 3] ++ a ++ [K + mu, 3, K + 3, K + mu + 1, 5])
        (K + 5 * k + r) =
      some ([5, K + 3 * k + mu, 3, K + 5 * k + 3, K + 3 * k + mu + 1].getD r 0 : ℤ) :=
  threeTermHofstadter_fiveCycle_of_le hK a ha k r hr hlo (by omega)

end MetaMathlibExt
