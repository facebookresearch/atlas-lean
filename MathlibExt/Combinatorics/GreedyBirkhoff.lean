/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-! # Support-sensitive greedy Birkhoff decompositions -/

@[expose] public section

open Finset Matrix

namespace MathlibExt.Combinatorics.GreedyBirkhoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Complete minimum-entry permutation subtraction trace.**
For a finite square real matrix $M$, a trace is a list of positive coefficients and
permutations. A step chooses a permutation $\sigma$ with positive entries $M_{i,\sigma(i)}$,
records their attained minimum $c$, and continues at $M-cP_\sigma$. Here $P_\sigma$ has a
one in column $\sigma(i)$ of row $i$ and zeros elsewhere. Only the zero matrix may stop.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.4, p. 71, asks for the permutation decomposition and hints at Hall's theorem and
induction on support size. The ordered trace with its explicit minimum rule is defined here. -/
inductive Trace : Matrix ι ι ℝ → List (ℝ × Equiv.Perm ι) → Prop where
  | stop : Trace 0 []
  | step {M : Matrix ι ι ℝ} {c : ℝ} {σ : Equiv.Perm ι} {tail}
      (positive : 0 < c) (least : IsLeast (Set.range (fun i => M i (σ i))) c)
      (rest : Trace (M - c • σ.permMatrix ℝ) tail) : Trace M ((c, σ) :: tail)

private abbrev Bal (M : Matrix ι ι ℝ) (s : ℝ) :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = s) ∧ ∀ j, ∑ i, M i j = s

private noncomputable def supp (M : Matrix ι ι ℝ) : Finset (ι × ι) :=
  univ.filter (fun p => 0 < M p.1 p.2)

private theorem mass_one {M : Matrix ι ι ℝ} (hm : M ∈ doublyStochastic ℝ ι) : Bal M 1 :=
  ⟨fun _ _ => nonneg_of_mem_doublyStochastic hm, sum_row_of_mem_doublyStochastic hm,
    sum_col_of_mem_doublyStochastic hm⟩

omit [DecidableEq ι] in
private theorem hall_matching {M : Matrix ι ι ℝ} {s : ℝ} (hm : Bal M s) (hs : 0 < s) :
    ∃ σ : Equiv.Perm ι, ∀ i, 0 < M i (σ i) := by
  classical
  let N (i : ι) := univ.filter fun j => 0 < M i j
  have hall (A : Finset ι) : A.card ≤ (A.biUnion N).card := by
    let B := A.biUnion N
    have row (i) (hi : i ∈ A) : ∑ j ∈ B, M i j = s := by
      rw [← hm.2.1 i]; apply sum_subset (subset_univ _); intro j _ hj
      apply le_antisymm _ (hm.1 i j); apply le_of_not_gt; intro h
      exact hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    have estimate : (A.card : ℝ) * s ≤ (B.card : ℝ) * s := calc
      _ = ∑ i ∈ A, ∑ j ∈ B, M i j := by simp [sum_congr rfl row]
      _ = ∑ j ∈ B, ∑ i ∈ A, M i j := sum_comm
      _ ≤ ∑ j ∈ B, s := sum_le_sum fun j _ => (sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun i _ _ => hm.1 i j)).trans_eq (hm.2.2 j)
      _ = _ := by simp
    exact_mod_cast (le_of_mul_le_mul_right estimate hs)
  obtain ⟨f, hf, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (mem_filter.mp (mem i)).2⟩

private theorem residual {M : Matrix ι ι ℝ} {s c : ℝ} {σ : Equiv.Perm ι}
    (hm : Bal M s) (hc : 0 < c) (low : IsLeast (Set.range (fun i => M i (σ i))) c) :
    Bal (M - c • σ.permMatrix ℝ) (s-c) ∧ supp (M - c • σ.permMatrix ℝ) ⊂ supp M := by
  let D := M - c • σ.permMatrix ℝ
  have formula (i j) : D i j = M i j - if σ i = j then c else 0 := by
    simp [D, Equiv.toPEquiv_apply]
  have nn (i j) : 0 ≤ D i j := by
    rw [formula]; split_ifs with e
    · exact sub_nonneg.mpr (e ▸ low.2 ⟨i, rfl⟩)
    · simpa using hm.1 i j
  have sub (i j) : D i j ≤ M i j := by rw [formula]; split_ifs <;> linarith
  have incl : supp D ⊆ supp M := fun p hp => mem_filter.mpr ⟨mem_univ _,
    ((mem_filter.mp hp).2).trans_le (sub p.1 p.2)⟩
  refine ⟨⟨nn, fun i => ?_, fun j => ?_⟩, (ssubset_iff_of_subset incl).mpr ?_⟩
  · change ∑ j, D i j = _; simp [formula, sum_sub_distrib, hm.2.1]
  · change ∑ i, D i j = _; simp [formula, ← σ.eq_symm_apply, sum_sub_distrib, hm.2.2]
  · obtain ⟨i, hi⟩ := low.1
    change M i (σ i) = c at hi
    exact ⟨(i, σ i), mem_filter.mpr ⟨mem_univ _, hc.trans_eq hi.symm⟩, fun hp => by
      have h : 0 < D i (σ i) := (mem_filter.mp hp).2
      simp [formula, hi] at h⟩

omit [DecidableEq ι] in
private theorem zero_or_pos {M : Matrix ι ι ℝ} {s : ℝ} (hm : Bal M s) :
    M = 0 ∨ 0 < s := by
  by_cases pos : 0 < s
  · exact Or.inr pos
  left; ext i j; apply le_antisymm _ (hm.1 i j)
  exact (single_le_sum (fun k _ => hm.1 i k) (mem_univ j)).trans
    ((hm.2.1 i).le.trans (le_of_not_gt pos))

private theorem complete [Nonempty ι] (M : Matrix ι ι ℝ) (s : ℝ) (hm : Bal M s) :
    ∃ l, Trace M l := by
  rcases zero_or_pos hm with rfl | hs
  · exact ⟨[], Trace.stop⟩
  obtain ⟨σ, hσ⟩ := hall_matching hm hs
  obtain ⟨j, _, min⟩ := exists_min_image univ (fun i => M i (σ i)) univ_nonempty
  let c := M j (σ j)
  have least : IsLeast (Set.range (fun i => M i (σ i))) c :=
    ⟨⟨j, rfl⟩, by rintro _ ⟨i, rfl⟩; exact min i (mem_univ _)⟩
  have drop := residual hm (hσ j) least
  obtain ⟨l, hl⟩ := complete (M - c • σ.permMatrix ℝ) (s-c) drop.1
  exact ⟨(c,σ)::l, Trace.step (hσ j) least hl⟩
termination_by (supp M).card
decreasing_by exact card_lt_card drop.2

/-- **Every eligible first matching extends to a complete greedy run.**
Let $M$ be a nonnegative square real matrix on a nonempty finite index set. Assume all row
and column sums equal the same $s>0$. There exists a permutation supported on positive
entries. For every such permutation and every row attaining the minimum along it, the
subtraction of that minimum times its permutation matrix extends to a trace ending at zero.
Thus the extension claim also applies to later positive-mass residual matrices.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.4, p. 71, suggests a matching argument followed by induction for doubly stochastic
matrices. The arbitrary-choice extension on matrices of common mass is established here. -/
theorem greedy_continuation [Nonempty ι] (M : Matrix ι ι ℝ) {s : ℝ} (hs : 0 < s)
    (hn : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∑ j, M i j = s) (hcol : ∀ j, ∑ i, M i j = s) :
    (∃ σ : Equiv.Perm ι, ∀ i, 0 < M i (σ i)) ∧ ∀ σ : Equiv.Perm ι,
      (∀ i, 0 < M i (σ i)) → ∀ j, (∀ i, M j (σ j) ≤ M i (σ i)) →
        ∃ l, Trace M ((M j (σ j), σ) :: l) := by
  have hm : Bal M s := ⟨hn, hr, hcol⟩
  refine ⟨hall_matching hm hs, fun σ pos j min => ?_⟩
  have h : IsLeast (Set.range (fun i => M i (σ i))) (M j (σ j)) :=
    ⟨⟨j, rfl⟩, by rintro _ ⟨i, rfl⟩; exact min i⟩
  obtain ⟨l, rest⟩ := complete _ _ (residual hm (pos j) h).1
  exact ⟨l, Trace.step (pos j) h rest⟩

omit [DecidableEq ι] in
private theorem support_lower (M : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (pos : ∀ i, 0 < M i (σ i)) :
    Fintype.card ι ≤ (supp M).card := by
  classical
  have inj : Function.Injective (fun i : ι => (i, σ i)) := fun _ _ eq => congrArg Prod.fst eq
  have incl : univ.image (fun i => (i, σ i)) ⊆ supp M := by
    rintro _ hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact mem_filter.mpr ⟨mem_univ _, pos i⟩
  simpa [card_image_of_injective _ inj] using card_le_card incl

private theorem trace_data [Nonempty ι] {M : Matrix ι ι ℝ} {l} (tr : Trace M l) :
    ∀ s : ℝ, Bal M s →
    (l.map Prod.fst).sum = s ∧ (l.map fun p => p.1 • p.2.permMatrix ℝ).sum = M ∧
    (∀ p ∈ l, 0 < p.1 ∧ ∀ i, 0 < M i (p.2 i)) ∧ (l.map Prod.snd).Nodup ∧
    (l ≠ [] → l.length + Fintype.card ι ≤ (supp M).card + 1) := by
  induction tr with
  | stop =>
    intro s hm; have eq := hm.2.1 (Classical.choice ‹Nonempty ι›); simpa using eq
  | @step M c σ l pos least rest ih =>
    intro s hm
    have drop := residual hm pos least
    obtain ⟨mass, value, used, distinct, len⟩ := ih _ drop.1
    have hpos (i) := pos.trans_le (least.2 (show M i (σ i) ∈ Set.range _ from ⟨i, rfl⟩))
    have lift {i j} (h : 0 < (M - c • σ.permMatrix ℝ) i j) : 0 < M i j :=
      (mem_filter.mp (drop.2.subset (mem_filter.mpr ⟨mem_univ (i,j), h⟩))).2
    refine ⟨by simp [mass], by simp [value], ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨pos, hpos⟩
      · exact ⟨(used _ hp).1, fun i => lift ((used _ hp).2 i)⟩
    · simp only [List.map_cons, List.nodup_cons, distinct, and_true]
      intro occurs; obtain ⟨⟨a, τ⟩, hτ, eq⟩ := List.mem_map.mp occurs
      change τ = σ at eq; subst τ
      obtain ⟨i, hi⟩ := least.1
      have bad := (used _ hτ).2 i
      simp [Equiv.toPEquiv_apply, hi] at bad
    · intro _; have lt := card_lt_card drop.2; have base := support_lower M σ hpos
      by_cases empty : l = []
      · simp [empty]; omega
      · have := len empty; simp only [List.length_cons]; omega

/-- **A support-sensitive length bound for every greedy Birkhoff decomposition.**
Let $M$ be a doubly stochastic real matrix on a finite nonempty index set of size $n$, and
let $k$ count its strictly positive entries. A complete minimum-entry subtraction trace
exists. Every complete trace has at most $k-n+1$ rounds, uses distinct supported permutations
and strictly positive coefficients summing to one, and reconstructs $M$ exactly as their
weighted sum. The length bound is written without truncated subtraction as $L+n\le k+1$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.4, p. 71, requests the convex decomposition and gives a Hall/induction hint. The
ordered trace, distinctness and bound on every run are quantitative refinements proved here. -/
theorem bounded_greedy_decomposition [Nonempty ι] {M : Matrix ι ι ℝ}
    (hm : M ∈ doublyStochastic ℝ ι) :
    (∃ l, Trace M l) ∧ ∀ l, Trace M l →
      l.length + Fintype.card ι ≤ (univ.filter (fun p : ι × ι => 0 < M p.1 p.2)).card + 1 ∧
      (l.map Prod.snd).Nodup ∧ (∀ p ∈ l, 0 < p.1 ∧ ∀ i, 0 < M i (p.2 i)) ∧
      (l.map Prod.fst).sum = 1 ∧ (l.map fun p => p.1 • p.2.permMatrix ℝ).sum = M := by
  have h := mass_one hm
  refine ⟨complete _ _ h, fun l tr => ?_⟩
  obtain ⟨mass, eq, pos, nd, len⟩ := trace_data tr _ h
  exact ⟨len (by rintro rfl; simp at mass), nd, pos, mass, eq⟩

omit [Fintype ι] in
private theorem grid_trace {M : Matrix ι ι ℝ} {l} (tr : Trace M l) {d : ℕ} (hd : 0 < d) :
    (∀ i j, ∃ z : ℤ, (d : ℝ) * M i j = z) →
    ∀ p ∈ l, ∃ z : ℤ, 0 < z ∧ (d : ℝ) * p.1 = z := by
  induction tr with
  | stop => simp
  | @step M c σ l pos least rest ih =>
    intro grid p hp
    obtain ⟨k, hk⟩ := least.1
    obtain ⟨z, hz⟩ := grid k (σ k)
    change M k (σ k) = c at hk; rw [hk] at hz
    have hpos : 0 < z := by exact_mod_cast hz ▸ mul_pos (Nat.cast_pos.mpr hd) pos
    rcases List.mem_cons.mp hp with rfl | htail
    · exact ⟨z, hpos, hz⟩
    · apply ih _ p htail
      intro i j; obtain ⟨t, ht⟩ := grid i j
      by_cases e : σ i = j
      · refine ⟨t-z, ?_⟩
        simp [Equiv.toPEquiv_apply, e, mul_sub, ht, hz]
      · exact ⟨t, by simpa [Equiv.toPEquiv_apply, e] using ht⟩

/-- **Integral grid coefficients and a second bound on greedy rounds.**
Let $M$ be a real doubly stochastic square matrix on a finite nonempty index set. If $d$ is
a positive integer and every entry of $dM$ is integral, then in every complete minimum-entry
trace each selected coefficient has the form $z/d$ for a positive integer $z$. The trace has
at most $d$ rounds, independently of its matching choices and of the matrix dimension.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.4, p. 71, asks for a convex combination of permutation matrices. The common-denominator
invariant and its length consequence are derived here, not asserted by the exercise. -/
theorem denominator_bound [Nonempty ι] {M : Matrix ι ι ℝ} (hm : M ∈ doublyStochastic ℝ ι)
    {d : ℕ} (hd : 0 < d) (grid : ∀ i j, ∃ z : ℤ, (d : ℝ) * M i j = z) {l} (tr : Trace M l) :
    l.length ≤ d ∧ ∀ p ∈ l, ∃ z : ℤ, 0 < z ∧ (d : ℝ) * p.1 = z := by
  have cert := grid_trace tr hd grid
  refine ⟨?_, cert⟩
  have count (t : List (ℝ × Equiv.Perm ι)) (h : ∀ p ∈ t, 1 ≤ (d : ℝ)*p.1) :
      (t.length : ℝ) ≤ d * (t.map Prod.fst).sum := by
    induction t with
    | nil => simp
    | cons p t ih =>
      have first := h p List.mem_cons_self
      have tail := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
        mul_add]; linarith
  have bound := count l fun p hp => by
    obtain ⟨z, hz, eq⟩ := cert p hp; rw [eq]; exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  rw [(trace_data tr 1 (mass_one hm)).1, mul_one] at bound
  exact_mod_cast bound

end MathlibExt.Combinatorics.GreedyBirkhoff
