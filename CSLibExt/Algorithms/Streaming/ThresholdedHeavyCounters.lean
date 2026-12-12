/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Converting frequency counters into group-test outcomes

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.5, (22.6), and §22.5.1, Observations 22.5.5–22.5.6
and (22.7), pp. 424–426.
-/

@[expose] public section

namespace Cslib.Algorithms.Streaming

open Finset

variable {I R : Type*} [DecidableEq I]

/-- **Counters for a family of pools.** Let $I$ be an item type with decidable equality and
let $R$ index tests. Each test $r$ has a finite pool $P_r\subseteq I$. Starting at zero, an
update $(j,u)$ adds its natural-number weight $u$ to exactly those counters whose pool
contains $j$. The returned vector gives the counters after all updates in the input list.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.5.1, Algorithms 22.5.1–22.5.2, p. 425, restricted here to
nonnegative updates. -/
def poolCounters (P : R → Finset I) (updates : List (I × ℕ)) : R → ℕ :=
  updates.foldl (fun v ju r ↦ v r + if ju.1 ∈ P r then ju.2 else 0) (fun _ ↦ 0)

private def freq (updates : List (I × ℕ)) (i : I) :=
  (updates.map fun ju ↦ if ju.1 = i then ju.2 else 0).sum

private lemma pool_sum (p : Finset I) (updates : List (I × ℕ)) :
    (updates.map fun ju ↦ if ju.1 ∈ p then ju.2 else 0).sum = ∑ i ∈ p, freq updates i := by
  induction updates with
  | nil => simp [freq]
  | cons ju xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, freq, sum_add_distrib]
    by_cases h : ju.1 ∈ p <;> simp [h]

/-- **Counter invariant.** Let $I$ be an item type with decidable equality and let $R$ index
tests, each test $r$ having a finite pool $P_r\subseteq I$. Given a list of updates $(j,u)$,
each an item $j$ with a natural-number weight $u$, let the counters $C_r$ start at zero and let
each update add $u$ to every $C_r$ with $j\in P_r$. Write $f_i$ for the frequency of item $i$,
the sum of the weights of all updates bearing identifier $i$. Then, after all updates,
$C_r=\sum_{i\in P_r} f_i$ for every test $r$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.5.1, Algorithm 22.5.2 and Observation 22.5.5, pp. 425–426,
for the counter invariant; the updates here have natural-number weights. -/
theorem poolCounters_eq (P : R → Finset I) (updates : List (I × ℕ)) (r : R) :
    poolCounters P updates r =
      ∑ i ∈ P r, (updates.map fun ju ↦ if ju.1 = i then ju.2 else 0).sum := by
  have h (xs : List (I × ℕ)) (v : R → ℕ) :
      (xs.foldl (fun w ju b ↦ w b + if ju.1 ∈ P b then ju.2 else 0) v) r =
        v r + (xs.map fun ju ↦ if ju.1 ∈ P r then ju.2 else 0).sum := by
    induction xs generalizing v with
    | nil => simp
    | cons a xs ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]
  exact (h updates (fun _ ↦ 0)).trans ((Nat.zero_add _).trans (pool_sum (P r) updates))

omit [DecidableEq I] in
/-- **Thresholded counters are Boolean group tests.** On a finite item type, let $f_i$ be
nonnegative integer frequencies, $T$ a natural threshold, and $P$ a finite set of items (a pool).
Call an item heavy when $f_i>T$. Suppose all nonheavy frequencies together sum to at most $T$.
Then $\sum_{i\in P} f_i>T$ exactly when $P$ contains a heavy item.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.5, (22.6), and §22.5.1, Observations 22.5.5–22.5.6
and (22.7), pp. 424–426,
for the total-frequency threshold divided by the sparsity parameter; here $T$ is arbitrary. -/
theorem pool_exceeds_iff_heavy [Fintype I] (f : I → ℕ) (T : ℕ)
    (htail : (∑ i ∈ univ.filter (fun i ↦ f i ≤ T), f i) ≤ T) (P : Finset I) :
    T < ∑ i ∈ P, f i ↔ ∃ i ∈ P, T < f i := by
  constructor
  · contrapose!
    intro h
    apply le_trans _ htail
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, h i hi⟩) (fun _ _ _ ↦ Nat.zero_le _)
  · rintro ⟨i, hi, h⟩
    exact h.trans_le (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

omit [DecidableEq I] in
private lemma heavy_card [Fintype I] (f : I → ℕ) (d : ℕ) (hd : 0 < d) :
    (univ.filter (fun i ↦ (∑ j, f j) / d < f i)).card ≤ d := by
  let M := ∑ j, f j
  let S := univ.filter (fun i ↦ M / d < f i)
  have hs : S.card * (M / d + 1) ≤ M := calc
    _ = ∑ _i ∈ S, (M / d + 1) := by simp
    _ ≤ ∑ i ∈ S, f i := sum_le_sum (fun i hi ↦ (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ ↦ Nat.zero_le _)
  change S.card ≤ d
  by_contra! hh
  exact (Nat.lt_mul_div_succ M hd).not_ge ((Nat.mul_le_mul_right _ hh.le).trans hs)

/-- **Exact heavy-item recovery from pooled counters.** Let $I$ be a finite item set with
decidable equality. Each test $r$ uses a finite pool $P_r$. Assume $d>0$ and that for every
set of at most $d$ items, each outside item lies in some pool avoiding that set. On a stream
of nonnegative integer updates, write $f_i$ for each item's accumulated weight and put
$T=\lfloor(\sum_i f_i)/d\rfloor$. Suppose the light items, those with $f_i\le T$, have total
frequency at most $T$.
Let $C_r$ be the counter of test $r$ after the stream: it starts at zero, and each update
$(j,u)$ adds $u$ to it when $j\in P_r$. Then, for every item $i$, $f_i>T$ exactly when
$C_r>T$ for every test $r$ with $i\in P_r$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.5.1, Observations 22.5.5–22.5.6, (22.7) and Algorithm 22.5.3,
pp. 425–426, for the reduction to disjunct group tests. The updates here are nonnegative. -/
theorem heavy_iff_passes_pools [Fintype I] (P : R → Finset I) (d : ℕ) (hd : 0 < d)
    (hisolate : ∀ S : Finset I, S.card ≤ d → ∀ i ∉ S, ∃ r, i ∈ P r ∧ Disjoint (P r) S)
    (updates : List (I × ℕ)) :
    let f := fun i ↦ (updates.map fun ju ↦ if ju.1 = i then ju.2 else 0).sum
    let T := (∑ i, f i) / d
    (∑ i ∈ univ.filter (fun i ↦ f i ≤ T), f i) ≤ T →
      ∀ i, T < f i ↔ ∀ r, i ∈ P r → T < poolCounters P updates r := by
  intro f T htail i
  constructor
  · intro hi r hir
    rw [poolCounters_eq]
    exact (pool_exceeds_iff_heavy f T htail (P r)).2 ⟨i, hir, hi⟩
  · intro h
    by_contra! hc
    let S := univ.filter (fun j ↦ T < f j)
    have hout : i ∉ S := by simp [S, hc]
    obtain ⟨r, hir, hdis⟩ := hisolate S (heavy_card f d hd) i hout
    have hhigh := h r hir
    rw [poolCounters_eq] at hhigh
    obtain ⟨j, hj, hj'⟩ := (pool_exceeds_iff_heavy f T htail (P r)).1 hhigh
    exact disjoint_left.mp hdis hj (mem_filter.mpr ⟨mem_univ _, hj'⟩)

end Cslib.Algorithms.Streaming
