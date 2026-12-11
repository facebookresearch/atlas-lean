/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A binary reset walk with exponential passage time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and discussion, p. 35;
§2.5, Problem 2.10(1), pp. 44–45. Vadhan asks for an outdegree-two example with exponential
hitting time, defined using a median. The particular finite chain, exact expectations and
numerical median lower bound are proved here; no general Eulerian or eigenvalue theorem is
asserted. -/

public section

namespace ProbabilityTheory.ResetWalk

open Finset Filter
open scoped Topology

private abbrev V (n : ℕ) := Fin (n + 1)

/-- **Two labeled outgoing arcs.**
On vertices $0,\ldots,n$, false sends every vertex to zero, while true advances one place,
stopping at $n$. Thus the two destinations are distinct for $n>0$. Self-loops at the bottom
and top are intentional; at $n=0$ only the two labels distinguish the arcs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.10(1), p. 44; it asks for outdegree two. This particular labeled transition is defined here. -/
@[expose] def step {n : ℕ} (i : Fin (n + 1)) (b : Bool) : Fin (n + 1) :=
  if b then ⟨min n (i.val + 1), Nat.lt_succ_of_le (min_le_left ..)⟩ else 0

/-- **Endpoint of a finite walk.**
Starting at a vertex, consume a binary word in chronological order, traversing the arc
named by each label. The empty label word leaves the start unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35; the random walk is modeled here by deterministic traversal given its labels. -/
@[expose] def walk {n : ℕ} (i : Fin (n + 1)) (w : List Bool) := w.foldl step i

private lemma advance {n : ℕ} (i : V n) (k : ℕ) :
    (walk i (List.replicate k true)).val = min n (i.val + k) := by
  induction k generalizing i with
  | zero => simp [walk, Nat.min_eq_right (Nat.le_of_lt_succ i.isLt)]
  | succ k ih => rw [List.replicate_succ]; change (walk (step i true) _).val = _
                 rw [ih]; simp [step]; omega

/-- **Strong connectivity with distinct outgoing destinations.**
For $n>0$ the two labels have different successors at every vertex, and every ordered pair
of vertices is joined by a walk: reset once, then advance to the desired height.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.10(1), p. 44; strong connectivity and lack of parallel edges for this example are checked here. -/
theorem connected {n : ℕ} (hn : 0 < n) :
    (∀ i : Fin (n + 1), step i false ≠ step i true) ∧
    ∀ i j : Fin (n + 1), ∃ w : List Bool, walk i w = j := by
  constructor
  · intro i h; have := congrArg Fin.val h; simp [step] at this; omega
  · intro i j; refine ⟨false :: List.replicate j.val true, Fin.ext ?_⟩
    change (walk (0 : V n) _).val = _; rw [advance]; simp [Nat.le_of_lt_succ j.isLt]

/-- **Visit by the horizon, counting the start.**
For a word of transition labels, record whether the target occurs anywhere on the walk,
including time zero. A later reset cannot undo a visit already made.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35; its visit event is implemented here on finite label words. -/
@[expose] def seen {n : ℕ} (i j : Fin (n + 1)) : List Bool → Bool
  | [] => decide (i = j)
  | b :: w => decide (i = j) || seen (step i b) j w

private lemma prefix_iff {n : ℕ} (i j : V n) (w : List Bool) :
    seen i j w = true ↔ ∃ u, u <+: w ∧ walk i u = j := by
  induction w generalizing i with
  | nil => simp [seen, walk]
  | cons b w ih =>
    simp only [seen, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (rfl | ⟨u, ⟨v, rfl⟩, h⟩)
      · exact ⟨[], List.nil_prefix, rfl⟩
      · exact ⟨b :: u, ⟨v, rfl⟩, h⟩
    · rintro ⟨_ | ⟨a, u⟩, hu, he⟩
      · exact Or.inl he
      · obtain ⟨hab, hsub⟩ := List.cons_prefix_cons.mp hu; subst a; exact Or.inr ⟨u, hsub, he⟩

private def lead : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: u => lead u + 1

private lemma run_prefix (k : ℕ) (w : List Bool) :
    List.replicate k true <+: w ↔ k ≤ lead w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => cases w with
    | nil => simp [lead]
    | cons b u => cases b <;> simp [List.replicate_succ, lead, ih]

private lemma last_height (n : ℕ) (w : List Bool) :
    (walk (0 : V n) w).val = min n (lead w.reverse) := by
  induction w using List.reverseRecOn with
  | nil => simp [walk, lead]
  | append_singleton u b ih =>
    simp only [walk, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    cases b <;> simp [step, lead, ih]; omega

/-- **A terminal visit is exactly an unbroken run.**
Starting from zero on $n+1$ vertices, the walk visits $n$ by the end of a word precisely
when $n$ consecutive true labels occur in it. The run can end before the last step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.10(1), p. 44;
the exercise asks for an example, not a run characterization. This equivalence is proved for the
reset walk. -/
theorem terminal_iff (n : ℕ) (w : List Bool) :
    seen (0 : Fin (n + 1)) (Fin.last n) w = true ↔ List.replicate n true <:+: w := by
  rw [prefix_iff, List.infix_iff_suffix_prefix]; apply exists_congr; intro u
  have he : walk (0 : V n) u = Fin.last n ↔ List.replicate n true <:+ u := by
    rw [← List.reverse_prefix, List.reverse_replicate, run_prefix, Fin.ext_iff, last_height]
    change min n _ = n ↔ _; omega
  rw [he, and_comm]

/-- **Surviving label-word count.**
Count the length-$t$ binary words whose path avoids $j$ from $i$ up through time $t$.
Dividing by $2^t$ gives the survival probability under independent fair labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35; this explicit counting model is used here for the exercise's directed graph. -/
@[expose] def avoiding {n : ℕ} (i j : Fin (n + 1)) (t : ℕ) :=
  (Finset.univ.filter fun w : Fin t → Bool ↦ seen i j (List.ofFn w) = false).card

private lemma peel {M : Type*} [AddCommMonoid M] (t : ℕ) (f : (Fin (t + 1) → Bool) → M) :
    ∑ w, f w = (∑ v, f (Fin.cons false v)) + ∑ v, f (Fin.cons true v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Bool)) f, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]; rfl

/-- **Exact finite-horizon recurrence.**
The zero-step count is one off the target and zero on it. At positive horizon a surviving
word from a nontarget begins with either label, followed by a surviving word from that
label's successor. There is no absorbing-state change to the underlying graph.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.10(1), p. 44; the exact count recurrence for this example is derived here. -/
theorem count_rec {n : ℕ} (i j : Fin (n + 1)) (t : ℕ) :
    avoiding i j 0 = (if i = j then 0 else 1) ∧ avoiding i j (t + 1) =
      if i = j then 0 else avoiding (step i false) j t + avoiding (step i true) j t := by
  constructor
  · by_cases h : i = j <;> simp [avoiding, seen, h]
  · unfold avoiding; rw [card_filter, peel]; by_cases h : i = j <;> simp [seen, h]

/-- **Tail probability of the first visit.**
For independent fair labels, this is the probability that the first visit from $i$ to $j$
occurs strictly after $t$. The complement includes visits at time zero and at time $t$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35; here the complementary visit probability is evaluated by the surviving label count. -/
@[expose] noncomputable def tail {n : ℕ} (i j : Fin (n + 1)) (t : ℕ) : ℝ :=
  avoiding i j t / (2 : ℝ) ^ t

private lemma tail_bounds {n : ℕ} (i j : V n) (t : ℕ) : 0 ≤ tail i j t ∧ tail i j t ≤ 1 := by
  unfold tail; refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]; exact_mod_cast (card_le_univ _).trans_eq (by simp : Fintype.card (Fin t → Bool) = _)

private noncomputable def pay {n : ℕ} (j : V n) (g : V n → ℝ) : ℕ → V n → ℝ
  | 0, i => if i = j then 0 else g i
  | t + 1, i => if i = j then 0 else (pay j g t (step i false) + pay j g t (step i true)) / 2

private lemma unit_pay {n : ℕ} (i j : V n) (t : ℕ) : pay j (fun _ ↦ 1) t i = tail i j t := by
  induction t generalizing i with
  | zero => simp [pay, tail, (count_rec i j 0).1]
  | succ t ih =>
    simp only [pay, ih, tail, (count_rec i j t).2]; split_ifs <;> push_cast <;> ring

private lemma pay_bounds {n : ℕ} (j : V n) (g : V n → ℝ) (B : ℝ) (hg : ∀ i, g i ∈ Set.Icc 0 B)
    (i : V n) (t : ℕ) : 0 ≤ pay j g t i ∧ pay j g t i ≤ B * tail i j t := by
  rw [← unit_pay]; induction t generalizing i with
  | zero =>
    by_cases h : i = j
    · simp [pay, h]
    · simpa [pay, h] using hg i
  | succ t ih =>
    by_cases h : i = j
    · simp [pay, h]
    · simp only [pay, ite_eq_right h]; have A := ih (step i false); have C := ih (step i true)
      constructor <;> nlinarith only [A.1, A.2, C.1, C.2]

private noncomputable def budget {n : ℕ} (j i : V n) : ℝ :=
  if i ≤ j then 2 ^ (j.val + 1) - 2 ^ (i.val + 1) else 2 ^ (j.val + 1)

private lemma bounded {n : ℕ} (i j : V n) : budget j i ∈ Set.Icc 0 ((2 : ℝ) ^ (j.val + 1)) := by
  unfold budget; split_ifs with h
  · have hi := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ h)
    exact ⟨sub_nonneg.mpr hi, sub_le_self _ (by positivity)⟩
  · exact ⟨by positivity, le_rfl⟩

private lemma harmonic {n : ℕ} (i j : V n) (h : i ≠ j) :
    budget j i = 1 + (budget j (step i false) + budget j (step i true)) / 2 := by
  rcases lt_or_gt_of_ne h with hl | hl
  · have ha : i.val + 1 ≤ j.val := hl; have hb := Nat.le_of_lt_succ j.isLt
    have he : step i true ≤ j := by change min n (i.val + 1) ≤ j.val; omega
    simp only [budget, ite_eq_left hl.le, ite_eq_left he]
    simp [step, Nat.min_eq_right (ha.trans hb), pow_succ]; ring
  · have he : ¬step i true ≤ j := by
      change ¬min n (i.val + 1) ≤ j.val
      have hji : j.val < i.val := hl; have hni := Nat.le_of_lt_succ i.isLt; omega
    simp only [budget, ite_eq_right (not_le.mpr hl), ite_eq_right he]
    simp [step]; ring

private lemma drift {n : ℕ} (i j : V n) (t : ℕ) :
    pay j (budget j) t i - pay j (budget j) (t + 1) i = tail i j t := by
  rw [← unit_pay]; induction t generalizing i with
  | zero =>
    by_cases h : i = j
    · simp [pay, h]
    · have clean (v : V n) : pay j (budget j) 0 v = budget j v := by
        by_cases h : v = j <;> simp [pay, budget, h]
      simp only [pay, ite_eq_right h] at clean ⊢
      rw [clean, clean]; linarith [harmonic i j h]
  | succ t ih =>
    by_cases h : i = j
    · simp [pay, h]
    · have A := ih (step i false); have B := ih (step i true)
      simp only [pay, ite_eq_right h] at A B ⊢; linarith

private lemma account {n : ℕ} (i j : V n) (T : ℕ) :
    ∑ t ∈ range T, tail i j t = budget j i - pay j (budget j) T i := by
  induction T with
  | zero => by_cases h : i = j <;> simp [budget, pay, h]
  | succ T ih => rw [sum_range_succ, ih]; linarith [drift i j T]

/-- **Exact mean first-visit time for every ordered pair.**
For start $i$ and target $j$, the mean waiting time, written as the sum of the strict tail
probabilities, is $2^{j+1}-2^{i+1}$ when $i\le j$ and $2^{j+1}$ otherwise. In particular
it is zero on the diagonal and $2^{n+1}-2$ from the bottom to the top. The formula concerns
the mean, not the median used in the graph parameter.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, discussion after Definition 2.48, p. 35,
and §2.5, Problem 2.10(1), p. 44; the source distinguishes mean and median and asks for an
exponential example. The tail series and its exact sum are proved here. -/
theorem mean_time {n : ℕ} (i j : Fin (n + 1)) : HasSum (tail i j)
    (if i ≤ j then (2 : ℝ) ^ (j.val + 1) - 2 ^ (i.val + 1) else 2 ^ (j.val + 1)) := by
  let B := (2 : ℝ) ^ (j.val + 1)
  have hb := pay_bounds j (budget j) B (fun a ↦ bounded a j) i
  have hn (t : ℕ) := (tail_bounds i j t).1
  have hs := summable_of_sum_range_le hn (fun t ↦ (account i j t).le.trans
    (sub_le_self _ (hb t).1))
  have hz := squeeze_zero (fun t ↦ (hb t).1) (fun t ↦ (hb t).2)
    (show Tendsto (fun t ↦ B * tail i j t) atTop (𝓝 0) by
      simpa using hs.tendsto_atTop_zero.const_mul B)
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).mpr
  simpa only [account, budget, sub_zero] using
    (tendsto_const_nhds (x := budget j i)).sub hz

private lemma half_exists {n : ℕ} (i j : V n) : ∃ t, tail i j t ≤ 1 / 2 :=
  ((mean_time i j).summable.tendsto_atTop_zero.eventually_le_const (by norm_num)).exists

/-- **First half-probability horizon for an ordered pair.**
The pair median is the least integer $t$ with survival probability at most one half;
in particular a visit probability of exactly one half qualifies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35; this is the inner minimum of the source definition, shown to exist for every pair in this walk. -/
noncomputable def pairMedian {n : ℕ} (i j : Fin (n + 1)) := Nat.find (half_exists i j)

/-- **Directed graph hitting time in the median convention.**
On $n+1$ vertices take, for each ordered pair, the least horizon at which at least half the
fair label words give a visit; then maximize over pairs. Finiteness of every such horizon
follows here from summability of the survival probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35; this is the book's maximum of first median horizons specialized to the reset walk. -/
noncomputable def hitting (n : ℕ) : ℕ :=
  (univ : Finset (V n × V n)).sup fun z ↦ pairMedian z.1 z.2

private lemma pair_le {n : ℕ} (i j : V n) : pairMedian i j ≤ hitting n := by
  have h (f : V n → V n → ℕ) : f i j ≤ (univ : Finset (V n × V n)).sup (fun z ↦ f z.1 z.2) :=
    @Finset.le_sup ℕ (V n × V n) _ _ univ (fun z ↦ f z.1 z.2) (i, j) (mem_univ _)
  exact h pairMedian

/-- **Finite-horizon terminal hitting bound.**
From zero, the chance of seeing the top by time $t$, multiplied by $2^{n+1}-2$, is at most
$t$. This follows from the stopped residual budget on surviving paths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.10(1), p. 44;
the question asks for an exponential hitting time. This finite probability estimate is derived
here. -/
theorem terminal_bound (n t : ℕ) :
    ((2 : ℝ) ^ (n + 1) - 2) * (1 - tail 0 (Fin.last n) t) ≤ t := by
  let j := Fin.last n
  let B := (2 : ℝ) ^ (n + 1) - 2
  have he : budget j 0 = B := by simp [budget, j, B]
  have cap (v : V n) : budget j v ∈ Set.Icc 0 B := by
    refine ⟨(bounded v j).1, ?_⟩
    have hd : v ≤ j := Fin.le_last _
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ v.val + 1 by omega)
    simp only [budget, ite_eq_left hd]; dsimp [B, j] at *; linarith
  have hp := (pay_bounds j (budget j) B cap 0 t).2
  have hs : ∑ k ∈ range t, tail 0 j k ≤ (t : ℝ) := by
    simpa using sum_le_sum (s := range t) (fun k _ ↦ (tail_bounds 0 j k).2)
  rw [account, he] at hs
  change B * (1 - tail 0 j t) ≤ t; linarith

/-- **Exponential lower bound for the median, not just the mean.**
For the $n+1$-vertex binary reset walk the worst-pair median is at least $2^n-1$. In fact
the pair from zero to the top already needs this many steps. Together with connectivity
and distinct destinations for $n>0$, this supplies the requested outdegree-two family.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.10(1), p. 44;
the exercise asks for exponential growth in vertex count. The explicit lower bound and the
witnessing ordered pair are proved here. -/
theorem median_lower (n : ℕ) : 2 ^ n - 1 ≤ pairMedian 0 (Fin.last n) ∧ 2 ^ n - 1 ≤ hitting n := by
  let j := Fin.last n; let t := pairMedian (0 : V n) j
  have hh : tail 0 j t ≤ 1 / 2 := Nat.find_spec (half_exists _ _)
  have B := terminal_bound n t
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ n + 1 by omega)
  have hb : 0 ≤ (2 : ℝ) ^ (n + 1) - 2 := by linarith
  change ((2 : ℝ) ^ (n + 1) - 2) * (1 - tail 0 j t) ≤ t at B
  have hl : (2 : ℝ) ^ n ≤ t + 1 := by
    rw [pow_succ] at hb B; nlinarith only [B, mul_le_mul_of_nonneg_left hh hb]
  have ht : 2 ^ n ≤ t + 1 := by exact_mod_cast hl
  have hj : t ≤ hitting n := pair_le 0 j
  have hlo : 2 ^ n - 1 ≤ t := by omega
  exact ⟨hlo, hlo.trans hj⟩

/-- **Least-horizon criterion.**
A time $t$ is the pair median exactly when at most half the paths avoid the target through
$t$, whereas strictly more than half avoid it through every earlier horizon.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35; this is its minimum condition expressed in terms of the finite survival counts. -/
theorem median_iff {n : ℕ} (i j : Fin (n + 1)) (t : ℕ) : pairMedian i j = t ↔
    tail i j t ≤ 1 / 2 ∧ ∀ k < t, 1 / 2 < tail i j k := by
  simp only [pairMedian, Nat.find_eq_iff, not_le]

/-- **An all-pairs upper bound.**
On $n+1$ vertices the maximum pair median is at most $2^{n+2}$. Indeed, before its first
qualifying horizon each pair contributes more than a half per step to its tail series.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35
and §2.5, Problem 2.10(1), p. 44; the question asks for an exponential example. This upper bound
for the same constructed graph is derived here. -/
theorem median_upper (n : ℕ) : hitting n ≤ 2 ^ (n + 2) := by
  unfold hitting; apply Finset.sup_le; rintro ⟨i, j⟩ _
  let t := pairMedian i j
  have hh := ((median_iff i j t).mp rfl).2
  have h1 : (t : ℝ) * (1 / 2) ≤ ∑ k ∈ range t, tail i j k := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := range t) (fun k hk ↦ (hh k (mem_range.mp hk)).le)
  have h2 := (pay_bounds j (budget j) _ (fun v ↦ bounded v j) i t).1
  rw [account] at h1
  have h3 := (bounded i j).2
  have h4 : (2 : ℝ) ^ (j.val + 1) ≤ 2 ^ (n + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
  have ht : (t : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; linarith only [h1, h2, h3.trans h4]
  exact_mod_cast ht

end ProbabilityTheory.ResetWalk
