/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProductBondPercolation
public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Largest components after rare cuts of a cycle

Delete each edge of a fixed cycle of size $n\ge3$ independently with probability $p$.
Write $L$ for the largest number of vertices in a connected component of the remaining
graph. With at least one cut, every component begins immediately after its unique entering
cut. It contains more than $m$ vertices precisely when the following $m$ bonds are intact.
With no cuts the entire cycle remains, but there is no such marked start.

For $j\ge1$, distinguish one of $j$ starts and rotate it to the origin. Spacing the
remaining starts around the circle gives $(n/j)\binom{n-1-jm}{j-1}$ possible sets when
$j(m+1)\le n$, and none otherwise. Each requires $j$ cuts and $jm$ retained edges. The
binomial moments of the number of starts therefore determine $\Pr(L\le m)$ by a finite
alternating sum, after subtracting the uncut configuration.

When $np\to\lambda$ and $m/n\to z\in(0,1)$, only a bounded number of terms survive.
At $z\ge1/2$ the limiting CDF reduces to $1-e^{-\lambda}-\lambda e^{-\lambda z}$.
At full size the limiting mass is $(1+\lambda)e^{-\lambda}$, because both zero and one
cut leave the graph connected. The bond indicators have `RandomSubset.randomSubsetLaw`;
reachability is in `ProductBondPercolation.openSubgraph` of `SimpleGraph.cycleGraph`.

Source: Alan Frieze and Michał Karoński, *Introduction to Random Graphs*, authors' PDF
dated December 14, 2026, [§6.5, pp. 116–117](https://www.math.cmu.edu/~af1p/Book.pdf#page=126),
for independent edge retention only; their $p$ is the retention probability, while $p$ here is
the cut probability. The largest-component law is derived here, not a specialization of
Theorem 6.11 about a host graph with large minimum degree.
-/

open Fin.NatCast
open Finset SimpleGraph Filter Topology MeasureTheory ProbabilityTheory unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExt.Probability.Percolation.CycleLargestComponents

private def prev {n} (v : Fin n) : Fin n :=
  let : NeZero n := ⟨(Nat.zero_lt_of_lt v.isLt).ne'⟩
  v - 1

/-- **Retained cycle graph.** Bit $a$ marks deletion of the edge entering vertex $a$ in
clockwise order. False bits retain their bonds. The simple cycle model is used for $n\ge3$.

Source: the independent-edge subgraph model in Frieze–Karoński §6.5. -/
public def retained {n : ℕ} (b : Fin n → Bool) := ProductBondPercolation.openSubgraph (cycleGraph n)
  (fun e ↦ decide (∃ a, b a = false ∧ s(prev a, a) = e))

open scoped Classical in
/-- **Largest component size.** The largest, over vertices $a$, of the number of vertices
reachable from $a$ in `retained b`, counting $a$ itself.

Source: defined here for independent retention on the cycle. -/
@[expose] public noncomputable def largest {n : ℕ} (b : Fin n → Bool) :=
  univ.sup (fun a ↦ (univ.filter (fun v ↦ (retained b).Reachable a v)).card)

/-- **Starts of long gaps.** `starts b m` is the set of vertices $a$ whose entering bond
$\{a-1,a\}$ is cut ($b(a)$ true) and such that the next $m$ bonds clockwise,
$\{a,a+1\},\dots,\{a+m-1,a+m\}$, are retained ($b(a+1),\dots,b(a+m)$ all false).

Source: derived here for the edge-deletion model. -/
@[expose] public def starts {n} [NeZero n] (b : Fin n → Bool) (m : ℕ) :=
  univ.filter (fun a ↦ b a = true ∧ ∀ i : Fin m, b (a + ((i.val + 1 : ℕ) : Fin n)) = false)

private abbrev atV {n} [NeZero n] (a : Fin n) (j : ℕ) := a + (j : Fin n)

private abbrev coord {n} (a v : Fin n) := (v - a).val

private lemma at_coord {n} [NeZero n] (a v : Fin n) : atV a (coord a v) = v := by
  simp [atV, coord]

private lemma coord_at {n} [NeZero n] (a : Fin n) {j : ℕ} (h : j < n) : coord a (atV a j) = j := by
  simp [coord, atV, Fin.val_natCast, Nat.mod_eq_of_lt h]

private lemma step_at {n} [NeZero n] (a : Fin n) (j : ℕ) : atV a (j + 1) = atV a j + 1 := by
  simp [atV, add_assoc]

private lemma at_end {n} [NeZero n] (a : Fin n) : atV a n = a := by
  simp [atV]

private lemma edge_at {n} [NeZero n] (hn : 3 ≤ n) (b : Fin n → Bool) (a : Fin n) (h : b (a + 1) =
    false) : (retained b).Adj a (a + 1) := by
  have one : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have ne : a ≠ a + 1 := by
    intro e
    have z : (0 : Fin n) = 1 := add_left_cancel (show a + 0 = a + 1 by simpa using e)
    have := congrArg Fin.val z
    simp at this
    omega
  refine ⟨(fromEdgeSet_adj ..).mpr ⟨?_, ne⟩, cycleGraph_adj'.mpr (Or.inr
      (by simpa only [add_sub_cancel_left] using one))⟩
  change decide _ = true
  apply decide_eq_true
  exact ⟨a + 1, h, by simp [prev]⟩

private lemma adj_cases {n} [NeZero n] {b : Fin n →
    Bool} {v w : Fin n} (adj : (retained b).Adj v w) :
    (w = v + 1 ∧ b w = false) ∨ (v = w + 1 ∧ b v = false) := by
  have e := ((fromEdgeSet_adj ..).mp adj.1).1
  change decide _ = true at e
  obtain ⟨a, h, eq⟩ := of_decide_eq_true e
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp [prev, h]

private def gap {n} [NeZero n] (b : Fin n → Bool) (a : Fin n) := Nat.find (p := fun j ↦ 0 < j ∧ (j =
    n ∨ b (atV a j) = true)) (show ∃ _, _ from ⟨n, NeZero.pos n, Or.inl rfl⟩)

private lemma gap_spec {n} [NeZero n] (b : Fin n → Bool) (a : Fin n) :
    0 < gap b a ∧ gap b a ≤ n ∧ (gap b a = n ∨ b (atV a (gap b a)) = true) := by
  let ex : ∃ j : ℕ, 0 < j ∧ (j = n ∨ b (atV a j) = true) := ⟨n, NeZero.pos n, Or.inl rfl⟩
  exact ⟨(Nat.find_spec ex).1, Nat.find_min' ex ⟨NeZero.pos n, Or.inl rfl⟩, (Nat.find_spec ex).2⟩

private lemma inside {n} [NeZero n] (b : Fin n →
    Bool) (a : Fin n) {j : ℕ} (pos : 0 < j) (lt : j < gap b a) : b (atV a j) = false := by
  have h := Nat.find_min (p := fun j ↦ 0 < j ∧ (j = n ∨ b (atV a j) = true)) _ lt
  cases H : b (atV a j)
  · rfl
  · exact (h ⟨pos, Or.inr H⟩).elim

private lemma reach_in {n} [NeZero n] (hn : 3 ≤ n) (b : Fin n →
    Bool) (a : Fin n) {j : ℕ} (lt : j < gap b a) : (retained b).Reachable a (atV a j) := by
  induction j with
  | zero =>
    simp [atV]
  | succ j ih =>
    exact (ih (by omega)).trans (by rw [step_at]; exact (edge_at hn _ _
        (by rw [← step_at]; exact inside b a (by omega) lt)).reachable)

private lemma closed {n} [NeZero n] (b : Fin n → Bool) {a : Fin n} (cut : b a = true) (v : Fin n)
    (h : b (v + 1) = false) : coord a v < gap b a ↔ coord a (v + 1) < gap b a := by
  let i := coord a v
  have bound : i < n := (v - a).isLt
  have av := at_coord a v
  have eq : v + 1 = atV a (i + 1) := by
    rw [step_at, av]
  have g := gap_spec b a
  by_cases last : i + 1 = n
  · rw [eq, last, at_end, cut] at h
    contradiction
  · have small : i + 1 < n := by
      omega
    rw [eq, coord_at a small]
    change i < gap b a ↔ i + 1 < gap b a
    have ne : i + 1 ≠ gap b a := by
      rintro e
      rcases g.2.2 with t|t
      · omega
      · rw [eq, e, t] at h
        contradiction
    omega

/-- **Vertices of a component started by a cut.** For $n\ge3$, if the bond entering $a$ is cut,
then $v$ is reachable from $a$ in `retained b` if and only if $b(a+j)$ is false for every
$0<j\le(v-a)\bmod n$: the component extends from $a$ up to, but not including, the next cut.

Source: derived here by tracing open bonds in `SimpleGraph.cycleGraph`. -/
public theorem reachable_from_cut {n} [NeZero n] (hn : 3 ≤ n)
    (b : Fin n → Bool) {a v : Fin n} (cut : b a = true) :
    (retained b).Reachable a v ↔ ∀ j : ℕ, 0 < j → j ≤ (v - a).val → b (a + (j : Fin n)) = false :=
        by
  have E : (retained b).Reachable a v ↔ coord a v < gap b a := by
    constructor
    · intro r
      rw [reachable_eq_reflTransGen] at r
      induction r with
      | refl =>
        simpa [coord] using (gap_spec b a).1
      | tail _ adj ih =>
        rcases adj_cases adj with ⟨rfl, h⟩|⟨rfl, h⟩
        · exact (closed b cut _ h).mp ih
        · exact (closed b cut _ h).mpr ih
    · intro r
      simpa only [at_coord] using reach_in hn b a r
  rw [E]
  constructor
  · intro le j hj h
    exact inside b a hj (lt_of_le_of_lt h le)
  · intro h
    by_contra! no
    have g := gap_spec b a
    have hit := h (gap b a) g.1 no
    rcases g.2.2 with eq|eq
    · have bound : coord a v < n := (v - a).isLt
      omega
    · rw [eq] at hit
      contradiction

noncomputable section

open scoped Classical in
private def countAt {n} (b : Fin n → Bool) (a : Fin n) := (univ.filter (fun v ↦
    (retained b).Reachable a v)).card

private lemma component_size {n} [NeZero n] (hn : 3 ≤ n) (b : Fin n → Bool) {a : Fin n} (cut : b a =
    true) : countAt b a = gap b a := by
  classical
  have g := gap_spec b a
  have hit (v : Fin n) : (retained b).Reachable a v ↔ coord a v < gap b a := by
    constructor
    · intro h
      rw [reachable_from_cut hn b cut] at h
      by_contra! no
      have z := h (gap b a) g.1 no
      rcases g.2.2 with e|e
      · have bound : coord a v < n := (v - a).isLt
        omega
      · rw [e] at z
        contradiction
    · intro h
      simpa only [at_coord] using reach_in hn b a h
  unfold countAt
  simp_rw [hit]
  conv_rhs => rw [← card_range (gap b a)]
  apply card_bij (fun v _ ↦ coord a v)
  · intro v hv
    exact mem_range.mpr (mem_filter.mp hv).2
  · intro v _ w _ e
    simpa only [at_coord] using congrArg (atV a) e
  · intro j hj
    have lt := mem_range.mp hj
    exact ⟨atV a j, mem_filter.mpr ⟨mem_univ _, by rwa [coord_at a (by omega)]⟩,
        coord_at a (by omega)⟩

private lemma same_size {n} {b : Fin n →
    Bool} {a v} (h : (retained b).Reachable a v) : countAt b a = countAt b v := by
  classical
  unfold countAt
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨h.symm.trans, h.trans⟩

private lemma anchored {n} [NeZero n] (hn : 3 ≤ n) {b : Fin n → Bool} {a : Fin n} (cut : b a =
    true) (v : Fin n) : ∃ u, b u = true ∧ (retained b).Reachable u v := by
  have step (j : ℕ) : ∃ u, b u = true ∧ (retained b).Reachable u (atV a j) := by
    induction j with
    | zero =>
      exact ⟨a, cut, by simp [atV]⟩
    | succ j ih =>
      by_cases h : b (atV a (j + 1)) = true
      · exact ⟨_, h, Reachable.rfl⟩
      · obtain ⟨u, hu, hr⟩ := ih
        rw [step_at] at *
        exact ⟨u, hu, hr.trans (edge_at hn b _ (Bool.eq_false_iff.mpr h)).reachable⟩
  simpa only [at_coord] using step (coord a v)

private lemma uncut {n} [NeZero n] (hn : 3 ≤ n) (b : Fin n → Bool) (h : ∀ v, b v =
    false) : largest b = n := by
  classical
  have all (v w : Fin n) : (retained b).Reachable v w := by
    have reach (j) : (retained b).Reachable v (atV v j) := by
      induction j with
      | zero =>
        simp [atV]
      | succ j ih =>
        rw [step_at]
        exact ih.trans (edge_at hn b _ (h _)).reachable
    simpa only [at_coord] using reach (coord v w)
  simp [largest, all, Finset.sup_const (s := univ) univ_nonempty]

private lemma start_iff {n m} [NeZero n] (hm : m < n) (b : Fin n →
    Bool) (a : Fin n) : a ∈ starts b m ↔ b a = true ∧ m < gap b a := by
  rw [starts, mem_filter]
  simp only [mem_univ, true_and]
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_contra! le
    have g := gap_spec b a
    let i : Fin m := ⟨gap b a - 1, by omega⟩
    have e : i.val + 1 = gap b a := by
      dsimp [i]
      omega
    have z := h i
    rw [e] at z
    rcases g.2.2 with e'|e'
    · omega
    · rw [e'] at z
      contradiction
  · intro le i
    exact inside b a (by omega) (by have := i.isLt; omega)

/-- **Largest component test.** For $n\ge3$ and $m<n$, the largest component has at most $m$
vertices if and only if at least one bond is cut and no cut bond is followed clockwise by $m$
retained bonds (`starts b m = ∅`).

Source: derived here from reachability on the retained cycle. -/
public theorem largest_le_iff {n m} [NeZero n] (hn : 3 ≤ n) (hm : m < n) (b : Fin n → Bool) :
    largest b ≤ m ↔ (∃ a, b a = true) ∧ starts b m = ∅ := by
  classical
  have eq : largest b ≤ m ↔ ∀ v, countAt b v ≤ m := by
    simp [largest, countAt]
  rw [eq]
  constructor
  · intro h
    constructor
    · by_contra! no
      have e := uncut hn b (fun v ↦ Bool.eq_false_iff.mpr (no v))
      have := eq.mpr h
      omega
    · apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨cut, sz⟩ := (start_iff hm b a).mp ha
      have z := h a
      rw [component_size hn b cut] at z
      omega
  · rintro ⟨⟨a, cut⟩, none⟩ v
    obtain ⟨u, hu, hr⟩ := anchored hn cut v
    rw [← same_size hr, component_size hn b hu]
    by_contra! lt
    have z := (start_iff hm b u).mpr ⟨hu, lt⟩
    rw [none] at z
    exact notMem_empty _ z

/-! ## Placement of disjoint marked runs -/

private abbrev apart (m : ℕ) (s : Finset ℕ) := ∀ a ∈ s, ∀ b ∈ s, a < b → a + m < b

open scoped Classical in
private def line (m l r : ℕ) := ((range l).powersetCard r).filter (apart m)

private lemma mem_line {m l r s} : s ∈ line m l r ↔ (∀ a ∈ s, a < l) ∧ s.card = r ∧ apart m s := by
  classical simp only [line, mem_filter, mem_powersetCard, Finset.subset_iff, mem_range, and_assoc]

private lemma line_step (m l r : ℕ) : (line m (l + 1) (r + 1)).card = (line m l (r + 1)).card +
    (line m (l - m) r).card := by
  classical
  let S := line m (l + 1) (r + 1)
  have eq : S.filter (fun s ↦ l ∉ s) = line m l (r + 1) := by
    ext s
    simp only [S, mem_filter, mem_line]
    constructor
    · rintro ⟨⟨bd, card, ap⟩, out⟩
      refine ⟨?_, card, ap⟩
      intro a ha
      have := bd a ha
      by_contra! le
      have : a = l := by
        omega
      exact out (this ▸ ha)
    · rintro ⟨bd, card, ap⟩
      exact ⟨⟨fun a ha ↦ (bd a ha).trans_le (by omega), card, ap⟩, fun h ↦
          (Nat.lt_irrefl l) (bd l h)⟩
  have incl : (S.filter (fun s ↦ l ∈ s)).card = (line m (l - m) r).card := by
    apply card_bij (fun s _ ↦ s.erase l)
    · intro s hs
      obtain ⟨h, mem⟩ := mem_filter.mp hs
      obtain ⟨bd, sz, ap⟩ := mem_line.mp h
      apply mem_line.mpr
      refine ⟨?_, by rw [card_erase_of_mem mem, sz]; omega, ?_⟩
      · intro a ha
        obtain ⟨ne, inS⟩ := mem_erase.mp ha
        have lt : a < l := by
          have := bd a inS
          omega
        have := ap a inS l mem lt
        omega
      · intro a ha b hb
        exact ap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    · intro a ha b hb e
      have L := (mem_filter.mp ha).2
      have R := (mem_filter.mp hb).2
      simpa [insert_erase L, insert_erase R] using congrArg (insert l) e
    · intro s hs
      obtain ⟨bd, card, ap⟩ := mem_line.mp hs
      have out : l ∉ s := by
        intro h
        have := bd l h
        omega
      refine ⟨insert l s, mem_filter.mpr ⟨mem_line.mpr ?_, mem_insert_self ..⟩, erase_insert out⟩
      refine ⟨?_, by rw [card_insert_of_notMem out, card], ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · omega
        · have := bd a ha
          omega
      · intro a ha b hb lt
        rcases mem_insert.mp ha with ea|ha
        · subst a
          rcases mem_insert.mp hb with eb|hb
          · omega
          · have := bd b hb
            omega
        · rcases mem_insert.mp hb with eb|hb
          · subst b
            have := bd a ha
            omega
          · exact ap a ha b hb lt
  have sum := card_filter_add_card_filter_not (s := S) (p := fun s ↦ l ∈ s)
  rw [eq, incl] at sum
  change S.card = _
  omega

private lemma line_zero (m l) : line m l 0 = {∅} := by
  ext s
  rw [mem_line, mem_singleton]
  constructor
  · rintro ⟨_, h, _⟩
    exact card_eq_zero.mp h
  · rintro rfl
    simp [apart]

private lemma line_count (m l r : ℕ) : (line m l (r + 1)).card = (l - r * m).choose (r + 1) := by
  induction l using Nat.strong_induction_on generalizing r with
  | ind l ih =>
    cases l with
    | zero =>
      simp [line]
    | succ l =>
      rw [line_step, ih l (by omega) r]
      cases r with
      | zero =>
        rw [line_zero]
        simp [Nat.choose_one_right]
      | succ r =>
        rw [ih (l - m) (by omega) r]
        have e : l - m - r * m = l - (r + 1) * m := by
          rw [Nat.add_mul]
          omega
        rw [e]
        by_cases fit : (r + 1) * m ≤ l
        · rw [Nat.succ_sub fit, Nat.choose_succ_succ]
          exact Nat.add_comm ..
        · rw [show l - (r + 1) * m = 0 by omega, show l + 1 - (r + 1) * m = 0 by omega]
          simp

private abbrev Sep {n} [NeZero n] (m) (s : Finset (Fin n)) := ∀ a ∈ s, ∀ i : Fin m, atV a (i.val +
    1) ∉ s

private lemma sep_iff {n m} [NeZero n] (hm : m < n) (s : Finset (Fin n)) :
    Sep m s ↔ ∀ a ∈ s, ∀ b ∈ s, a.val < b.val → a.val + m < b.val ∧ b.val + m < n + a.val := by
  constructor
  · intro h a ha b hb lt
    constructor
    · by_contra! le
      let i : Fin m := ⟨b.val - a.val - 1, by omega⟩
      apply h a ha i
      have d : i.val + 1 = b.val - a.val := by
        dsimp [i]
        omega
      have e : atV a (i.val + 1) = b := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_natCast, d, Nat.mod_eq_of_lt (show b.val - a.val < n by omega),
          Nat.add_sub_of_le lt.le, Nat.mod_eq_of_lt b.isLt]
      rwa [e]
    · by_contra! le
      let i : Fin m := ⟨n + a.val - b.val - 1, by omega⟩
      apply h b hb i
      have d : i.val + 1 = n + a.val - b.val := by
        dsimp [i]
        omega
      have e : atV b (i.val + 1) = a := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_natCast, d, Nat.mod_eq_of_lt (show n + a.val - b.val < n by omega),
          Nat.add_sub_of_le (show b.val ≤ n + a.val by omega), Nat.add_mod_left,
          Nat.mod_eq_of_lt a.isLt]
      rwa [e]
  · intro h a ha i hb
    let b := atV a (i.val + 1)
    have small : i.val + 1 < n := by
      have := i.isLt
      omega
    have v : b.val = (a.val + i.val + 1)%n := by
      dsimp [b, atV]
      rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt small, add_assoc]
    by_cases low : a.val + i.val + 1 < n
    · rw [Nat.mod_eq_of_lt low] at v
      have := (h a ha b hb (by omega)).1
      have := i.isLt
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at v
      have := (h b hb a ha (by omega)).2
      have := i.isLt
      omega

open scoped Classical in
private lemma origin {n m r} [NeZero n] (hm : m < n) :
    ((univ.powersetCard (r + 1)).filter (fun s : Finset (Fin n) ↦ 0 ∈ s ∧ Sep m s)).card =
        (n - 1 - (r + 1) * m).choose r := by
  classical
  let S := (univ.powersetCard (r + 1)).filter (fun s : Finset (Fin n) ↦ 0 ∈ s ∧ Sep m s)
  let l := n - 1 - 2 * m
  let get (s : Finset (Fin n)) := (s.erase 0).image (fun a ↦ a.val - (m + 1))
  have spec (s) : s ∈ S ↔ s.card = r + 1 ∧ 0 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a.val < b.val → a.val +
      m < b.val ∧ b.val + m < n + a.val := by
    simp [S, mem_powersetCard, sep_iff hm]
  have bounds {s a} (hs : s ∈ S) (ha : a ∈ s.erase 0) : m < a.val ∧ a.val + m < n := by
    obtain ⟨_, z, H⟩ := (spec s).mp hs
    obtain ⟨ne, ins⟩ := mem_erase.mp ha
    have ap : 0 < a.val := by
      by_contra! e
      apply ne
      exact Fin.ext (by simpa using e)
    simpa using H 0 z a ins ap
  have card : S.card = (line m l r).card := by
    apply card_bij (fun s _ ↦ get s)
    · intro s hs
      have ⟨sz, z, H⟩ := (spec s).mp hs
      apply mem_line.mpr
      refine ⟨?_, ?_, ?_⟩
      · rintro i hi
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
        have := bounds hs ha
        dsimp [l]
        omega
      · dsimp only [get]
        rw [card_image_of_injOn]
        · rw [card_erase_of_mem z, sz]
          omega
        · intro a ha b hb e
          have := bounds hs ha
          have := bounds hs hb
          apply Fin.ext
          dsimp at e
          omega
      · intro i hi j hj lt
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
        have := bounds hs ha
        have := bounds hs hb
        have := (H a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) (by omega)).1
        omega
    · intro s hs t ht e
      ext a
      by_cases z : a = 0
      · subst a
        simp [(spec s).mp hs |>.2.1, (spec t).mp ht |>.2.1]
      · have one {u v} (hu : u ∈ S) (hv : v ∈ S) (eq : get u = get v) (au : a ∈ u) : a ∈ v := by
          have ha := mem_erase.mpr ⟨z, au⟩
          have hin := mem_image_of_mem (fun a : Fin n ↦ a.val - (m + 1)) ha
          change _ ∈ get u at hin
          rw [eq] at hin
          obtain ⟨b, hb, eb⟩ := mem_image.mp hin
          have := bounds hu ha
          have := bounds hv hb
          have ba : b = a := Fin.ext (by omega)
          exact ba ▸ mem_of_mem_erase hb
        exact ⟨one hs ht e, one ht hs e.symm⟩
    · intro t ht
      obtain ⟨bd, sz, ap⟩ := mem_line.mp ht
      have fit (i : t) : i.val + m + 1 < n := by
        have := bd i.val i.property
        dsimp [l] at this
        omega
      let emb : t ↪ Fin n := ⟨fun i ↦ ⟨i.val + m + 1, fit i⟩, by
        intro a b e
        apply Subtype.ext
        have := congrArg Fin.val e
        dsimp at this
        omega⟩
      let u := t.attach.map emb
      have z : (0 : Fin n) ∉ u := by
        intro h
        obtain ⟨i, _, e⟩ := mem_map.mp h
        have := congrArg Fin.val e
        change i.val + m + 1 = (0 : Fin n).val at this
        simp at this
      have es : (insert (0 : Fin n) u).card = r + 1 := by
        simp [z, u, sz]
      refine ⟨insert 0 u, (spec _).mpr ⟨es, mem_insert_self .., ?_⟩, ?_⟩
      · intro a ha b hb lt
        have bound (a) (ha : a ∈ u) : m < a.val ∧ a.val + m < n := by
          obtain ⟨i, _, rfl⟩ := mem_map.mp ha
          have bi := bd i.val i.property
          change m < i.val + m + 1 ∧ i.val + m + 1 + m < n
          dsimp [l] at bi
          omega
        rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
        · omega
        · simpa using bound b hb
        · have := bound a ha
          simp at lt
        · obtain ⟨i, _, rfl⟩ := mem_map.mp ha
          obtain ⟨j, _, rfl⟩ := mem_map.mp hb
          have bi := bd i.val i.property
          have bj := bd j.val j.property
          change i.val + m + 1 < j.val + m + 1 at lt
          change i.val + m + 1 + m < j.val + m + 1 ∧ j.val + m + 1 + m < n + (i.val + m + 1)
          dsimp [l] at bi bj
          have := ap i.val i.property j.val j.property (by omega)
          omega
      · unfold get
        rw [erase_insert z]
        ext i
        constructor
        · intro hi
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
          obtain ⟨j, _, rfl⟩ := mem_map.mp ha
          simp [emb, Nat.add_assoc]
        · intro hi
          refine mem_image.mpr ⟨emb ⟨i, hi⟩, ?_, ?_⟩
          · exact mem_map.mpr ⟨⟨i, hi⟩, mem_attach .., rfl⟩
          · change i + m + 1 - (m + 1) = i
            omega
  change S.card = _
  rw [card]
  cases r with
  | zero =>
    simp [line_zero]
  | succ r =>
    rw [line_count]
    congr 1
    dsimp [l]
    simp only [Nat.succ_mul]
    omega

open scoped Classical in
private def packs {n : ℕ} [NeZero n] (m j : ℕ) :=
    ((univ : Finset (Fin n)).powersetCard j).filter (Sep m)

private lemma pack_mem {n m j} [NeZero n] {s : Finset (Fin n)} : s ∈ packs m j ↔ s.card = j ∧
    Sep m s := by
  classical simp [packs, mem_powersetCard]

private def rot {n} [NeZero n] (a : Fin n) : Fin n ≃ Fin n := Equiv.addLeft a

private lemma rot_sep {n} [NeZero n] (m) (s : Finset (Fin n)) (a : Fin n) : Sep m (s.map (rot
    a).toEmbedding) ↔ Sep m s := by
  have e (v) (i : Fin m) : atV (rot a v) (i.val + 1) = rot a (atV v (i.val + 1)) := by
    dsimp [rot, atV]
    exact add_assoc ..
  constructor
  · intro h v hv i hi
    apply h _ (mem_map_of_mem _ hv) i
    change atV (rot a v) _ ∈ _
    rw [e]
    exact mem_map_of_mem _ hi
  · rintro h v hv i hi
    obtain ⟨v, hv', rfl⟩ := mem_map.mp hv
    change atV (rot a v) _ ∈ _ at hi
    rw [e] at hi
    exact h v hv' i (by simpa using hi)

private lemma pack_count {n m r} [NeZero n] (hm : m < n) : (@packs n _ m (r + 1)).card * (r + 1) =
    n * ((n - 1 - (r + 1) * m).choose r) := by
  classical
  let T := @packs n _ m (r + 1)
  let P (a : Fin n) := T.filter (fun s ↦ a ∈ s)
  have shift (s : Finset (Fin n)) (a : Fin n) : s.map (rot a).toEmbedding ∈ P a ↔ s ∈ P 0 := by
    simp only [P, T, mem_filter, pack_mem, card_map, rot_sep, mem_map_equiv]
    simp [rot]
  have sz (a : Fin n) : (P 0).card = (P a).card := by
    apply card_bij (fun s _ ↦ s.map (rot a).toEmbedding) (fun s hs ↦ (shift s a).mpr hs)
        (fun s _ t _ eq ↦ map_injective _ eq)
    intro s hs
    let t := s.map (rot a).symm.toEmbedding
    have e : t.map (rot a).toEmbedding = s := by
      ext v
      simp [t]
    exact ⟨t, (shift t a).mp (e ▸ hs), e⟩
  have zero : P 0 = ((univ.powersetCard (r + 1)).filter (fun s : Finset (Fin n) ↦ 0 ∈ s ∧
      Sep m s)) := by
    ext s
    simp [P, T, mem_powersetCard, pack_mem, and_left_comm, and_comm]
  have h : (∑ a : Fin n, (P a).card) = T.card * (r + 1) := by
    dsimp [P]
    simp_rw [card_filter]
    rw [sum_comm]
    have row (s : Finset (Fin n)) (hs : s ∈ T) : (∑ i : Fin n, if i ∈ s then 1 else 0) = r + 1 := by
      simpa [← card_filter] using (pack_mem.mp hs).1
    rw [sum_congr rfl row]
    simp
  rw [← h, sum_congr rfl (fun a _ ↦ (sz a).symm), zero, origin hm]
  simp

private def afters {n} [NeZero n] (m) (a : Fin n) := (range m).image (fun i ↦ atV a (i + 1))

private lemma mem_after {n m} [NeZero n] {a b : Fin n} : b ∈ afters m a ↔ ∃ i : Fin m,
    atV a (i.val + 1) = b := by
  simp only [afters, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, e⟩
    exact ⟨⟨i, hi⟩, e⟩
  · rintro ⟨i, e⟩
    exact ⟨i, i.isLt, e⟩

private lemma after_card {n m} [NeZero n] (hm : m < n) (a : Fin n) : (afters m a).card = m := by
  unfold afters
  rw [card_image_of_injOn, card_range]
  intro i hi j hj e
  have li := mem_range.mp hi
  have lj := mem_range.mp hj
  have c := congrArg (coord a) e
  rw [coord_at a (by omega), coord_at a (by omega)] at c
  omega

private def forced {n} [NeZero n] (m) (s : Finset (Fin n)) := s.biUnion (afters m)

private lemma no_conflict {n m} [NeZero n] (s : Finset (Fin n)) : Sep m s ↔
    Disjoint s (forced m s) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h v hv hf
    obtain ⟨a, ha, mem⟩ := mem_biUnion.mp hf
    obtain ⟨i, rfl⟩ := mem_after.mp mem
    exact h a ha i hv
  · intro h a ha i hv
    exact h hv (mem_biUnion.mpr ⟨a, ha, mem_after.mpr ⟨i, rfl⟩⟩)

private lemma forced_card {n m} [NeZero n] (hm : m < n) {s : Finset (Fin n)} (sep : Sep m s) :
    (forced m s).card = s.card * m := by
  unfold forced
  rw [card_biUnion]
  · simp_rw [after_card hm]
    simp
  · intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro v va vb
    obtain ⟨i, ei⟩ := mem_after.mp va
    obtain ⟨j, ej⟩ := mem_after.mp vb
    have eq := ei.trans ej.symm
    have one {a b : Fin n} (ha : a ∈ s) (hb : b ∈ s) {i j : Fin m} (le : i.val ≤
        j.val) (eq : atV a (i.val + 1) = atV b (j.val + 1)) : a = b := by
      have add : atV b (j.val + 1) = atV (atV b (j.val - i.val)) (i.val + 1) := by
        dsimp [atV]
        rw [add_assoc, ← Nat.cast_add, show j.val - i.val + (i.val + 1) = j.val + 1 by omega]
      rw [add] at eq
      have e := add_right_cancel eq
      by_cases same : i.val = j.val
      · rw [same, Nat.sub_self] at e
        simpa [atV] using e
      · let v : Fin m := ⟨j.val - i.val - 1, by omega⟩
        have d : v.val + 1 = j.val - i.val := by
          dsimp [v]
          omega
        exact False.elim (sep b hb v (by rw [d, ← e]; exact ha))
    rcases le_total i.val j.val with h|h
    · exact ne (one ha hb h eq)
    · exact ne (one hb ha h eq.symm).symm

/-! ## Independent cut probabilities -/

private abbrev Ω (n : ℕ) := Fin n → Bool

private abbrev law (n : ℕ) (p : I) := randomSubsetLaw (fun _ : Fin n ↦ p)

private abbrev weight {n} (p : I) (b : Ω n) := (law n p).real {b}

/-- **Largest-component distribution.** `cdf n m p` is the probability, for independent bits
$b(a)$ each true with probability $p$, that `largest b ≤ m`, where bit $a$ cuts the bond
$\{a-1,a\}$ of the cycle graph on $n$ vertices. For $n\ge3$ this is $\Pr(L\le m)$ for the
largest component $L$ of the cycle with each bond cut independently with probability $p$. For
$n=2$ both bits govern the single edge of `cycleGraph 2`, which survives unless both are cut.

Source: Frieze–Karoński, §6.5, for independent edge retention only. -/
@[expose] public noncomputable def cdf (n m : ℕ) (p : I) := (randomSubsetLaw (fun _ : Fin n ↦
    p)).real {b | largest b ≤ m}

open scoped Classical in
private lemma event_sum {n} (p : I) (P : Ω n → Prop) [DecidablePred P] : (law n p).real {b|P b} =
    ∑ b, if P b then weight p b else 0 := by
  classical
  let T := univ.filter P
  have eq : {b|P b} = (T : Set (Ω n)) := by
    ext b
    simp [T]
  rw [eq, ← sum_measureReal_singleton]
  exact Finset.sum_filter ..

private lemma cylinder {n} (p : I) (s t : Finset (Fin n)) (dis : Disjoint s t) :
    (law n p).real {b | (∀ i ∈ s, b i = true) ∧ ∀ i ∈ t, b i = false} = (p : ℝ) ^ s.card *
        (1 - (p : ℝ)) ^ t.card := by
  classical
  let A (i : Fin n) : Set Bool := if i ∈ s then {true} else if i ∈ t then {false} else Set.univ
  have eq : {b : Ω n | (∀ i ∈ s, b i = true) ∧ ∀ i ∈ t, b i = false} = Set.univ.pi A := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h, g⟩ i
      by_cases hi : i ∈ s
      · simpa [A, hi] using h i hi
      · by_cases ht : i ∈ t
        · simpa [A, hi, ht] using g i ht
        · simp [A, hi, ht]
    · intro h
      constructor
      · intro i hi
        simpa [A, hi] using h i
      · intro i hi
        simpa [A, hi, Finset.disjoint_right.mp dis hi] using h i
  rw [eq, measureReal_def]
  change ((Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false p)) (Set.univ.pi A)).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  have row (i : Fin n) : ((bernoulliMeasure true false p) (A i)).toReal =
      (if i ∈ s then (p : ℝ) else 1) * (if i ∈ t then 1 - (p : ℝ) else 1) := by
    by_cases hs : i ∈ s
    · have ht := Finset.disjoint_left.mp dis hs
      simp only [A, hs, ht, ite_true, ite_false, mul_one]
      exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl
          (by simp)
    · by_cases ht : i ∈ t
      · simp only [A, hs, ht, ite_true, ite_false, one_mul]
        exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
            (by simp) rfl
      · simp [A, hs, ht]
  simp_rw [row, prod_mul_distrib]
  simp

private lemma subset_iff {n} [NeZero n] (s : Finset (Fin n)) (b : Ω n) (m : ℕ) : s ⊆ starts b m ↔
    (∀ a ∈ s, b a = true) ∧ ∀ v ∈ forced m s, b v = false := by
  constructor
  · intro h
    have H (a) (ha : a ∈ s) := (mem_filter.mp (h ha)).2
    refine ⟨fun a ha ↦ (H a ha).1, ?_⟩
    intro v hv
    obtain ⟨a, ha, hv⟩ := mem_biUnion.mp hv
    obtain ⟨i, rfl⟩ := mem_after.mp hv
    exact (H a ha).2 i
  · rintro ⟨h, g⟩ a ha
    exact mem_filter.mpr ⟨mem_univ _, h a ha, fun i ↦ g _ (mem_biUnion.mpr ⟨a, ha, mem_after.mpr ⟨i,
        rfl⟩⟩)⟩

open scoped Classical in
private lemma mass_start {n} [NeZero n] (p : I) (s : Finset (Fin n)) {m} (hm : m < n) :
    (law n p).real {b | s ⊆ starts b m} = if Sep m s then (p : ℝ) ^ s.card *
        (1 - (p : ℝ)) ^ (s.card * m) else 0 := by
  classical
  simp_rw [subset_iff]
  split_ifs with sep
  · rw [cylinder p _ _ ((no_conflict s).mp sep), forced_card hm sep]
  · have eq : {b : Ω n | (∀ a ∈ s, b a = true) ∧ ∀ v ∈ forced m s, b v = false} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b h
      apply sep
      rw [no_conflict, Finset.disjoint_left]
      intro a ha hf
      have l := h.1 a ha
      have r := h.2 a hf
      rw [l] at r
      contradiction
    rw [eq, measureReal_empty]

private def E {n} (p : I) (f : Ω n → ℝ) := ∑ b, weight p b * f b

private def term (n m : ℕ) (p : I) (r : ℕ) : ℝ := (n : ℝ) / (r + 1) * ((n - 1 - (r + 1) *
    m).choose r : ℝ) * (p : ℝ) ^ (r + 1) * (1 - (p : ℝ)) ^ ((r + 1) * m)

private lemma moment {n m} [NeZero n] (hm : m < n) (p : I) (r : ℕ) : E p (fun b : Ω n ↦
    ((starts b m).card.choose (r + 1) : ℝ)) = term n m p r := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard (r + 1)
  have sub (b : Ω n) : T.filter (fun s ↦ s ⊆ starts b m) = (starts b m).powersetCard (r + 1) := by
    ext s
    simp [T, mem_powersetCard, and_comm]
  have row (b : Ω n) : ((starts b m).card.choose (r + 1) : ℝ) = ∑ s ∈ T,
      if s ⊆ starts b m then 1 else 0 := by
    rw [← card_powersetCard, ← sub, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro s _
    split_ifs <;> simp
  unfold E
  simp only [row, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  have cell (s : Finset (Fin n)) := (event_sum p (fun b ↦
      s ⊆ starts b m)).symm.trans (mass_start p s hm)
  simp_rw [cell]
  have same (s : Finset (Fin n)) (hs : s ∈ T) : s.card = r + 1 := (mem_powersetCard.mp hs).2
  rw [sum_congr rfl (fun s hs ↦ by rw [same s hs]), ← sum_filter, sum_const, nsmul_eq_mul]
  change ((@packs n _ m (r + 1)).card : ℝ) * _ = _
  have ct := congrArg (Nat.cast (R := ℝ)) (pack_count (r := r) hm)
  push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at ct
  unfold term
  field_simp
  linear_combination (p : ℝ) ^ (r + 1) * (1 - (p : ℝ)) ^ ((r + 1) * m) * ct

-- The number of sets of $j$ mutually compatible starts is $(n/j)\binom{n-1-jm}{j-1}$, and each
-- forces $j$ cuts and $jm$ distinct retained bonds.
/-- **Exact long-gap binomial moments.** Let $m<n$, cut each bond independently with
probability $p$, and let $Y_m$ be the number of elements of `starts b m`. For every $r$, with
$j=r+1$,
$\mathbb E\binom{Y_m}{j}=\frac nj\binom{n-1-jm}{j-1}p^j(1-p)^{jm}$, where $n-1-jm$ is truncated
at $0$.

Source: derived here by distinguishing one of the cyclic starts. -/
public theorem gap_moments {n m : ℕ} [NeZero n] (hm : m < n) (p : I) (r : ℕ) :
    (∫ b, ((starts b m).card.choose (r + 1) : ℝ) ∂randomSubsetLaw (fun _ : Fin n ↦ p)) =
      (n : ℝ) / (r + 1) * ((n - 1 - (r + 1) * m).choose r : ℝ) * (p : ℝ) ^ (r + 1) *
          (1 - (p : ℝ)) ^ ((r + 1) * m) := by
  rw [integral_fintype]
  · exact moment hm p r
  · exact Integrable.of_finite

private lemma inversion (y : ℕ) : (if y = 0 then (1 : ℝ) else 0) = ∑ j ∈ range (y + 1),
    (-1 : ℝ) ^ j * (y.choose j : ℝ) := by
  have e := add_pow (-1 : ℝ) 1 y
  simp only [one_pow, mul_one, neg_add_cancel] at e
  rw [← e]
  split_ifs with z
  · subst y
    rfl
  · exact (zero_pow z).symm

private lemma no_start {n m} [NeZero n] (hm : m < n) (p : I) :
    (law n p).real {b | starts b m = ∅} = 1 + ∑ r ∈ range n, (-1 : ℝ) ^ (r + 1) * term n m p r := by
  classical
  have row (b : Ω n) : (if starts b m = ∅ then (1 : ℝ) else 0) = 1 + ∑ r ∈ range n, (-1 : ℝ) ^ (r +
      1) * ((starts b m).card.choose (r + 1) : ℝ) := by
    let y := (starts b m).card
    have h := inversion y
    have fit : y ≤ n := by
      simpa [y] using card_le_univ (starts b m)
    simp only [← Finset.card_eq_zero]
    change (if y = 0 then (1 : ℝ) else 0) = _
    rw [h]
    calc
      _ = ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (y.choose j : ℝ) := by
        apply sum_subset (range_mono (by omega))
        intro i _ out
        have big : y < i := by
          rw [mem_range] at out
          omega
        simp [Nat.choose_eq_zero_of_lt big]
      _ = _ := by
        rw [sum_range_succ']
        simp [y, add_comm]
  have one : (∑ b : Ω n, weight p b) = 1 := by
    rw [sum_measureReal_singleton]
    simp
  rw [event_sum p (fun b ↦ starts b m = ∅)]
  simp only [show ∀ b : Ω n, (if starts b m = ∅ then weight p b else 0) = weight p b *
    (if starts b m = ∅ then 1 else 0) by intro b; split_ifs <;> ring, row, mul_add, mul_one,
    mul_sum, sum_add_distrib, one]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← moment hm p j, E, mul_sum]
  apply sum_congr rfl
  intro b _
  ring

-- Subtract the zero-cut probability from the probability of no long-gap starts.
/-- **Exact largest-component distribution.** For $n\ge3$ and $m<n$,
$\Pr(L\le m)=1-(1-p)^n+\sum_{j=1}^{n}(-1)^j\frac nj\binom{n-1-jm}{j-1}p^j(1-p)^{jm}$, where $n-1-jm$
is truncated at $0$, so that a term with $j(m+1)>n$ is zero, and where $L$ is the number of vertices
in the largest component of the $n$-cycle with each edge cut independently with probability $p$.

Source: derived here for independent edge cuts on the fixed cycle. -/
public theorem exact_cdf {n m : ℕ} [NeZero n] (hn : 3 ≤ n) (hm : m < n) (p : I) :
    cdf n m p = 1 - (1 - (p : ℝ)) ^ n + ∑ r ∈ range n, (-1 : ℝ) ^ (r + 1) *
      ((n : ℝ) / (r + 1) * ((n - 1 - (r + 1) * m).choose r : ℝ) *
        (p : ℝ) ^ (r + 1) * (1 - (p : ℝ)) ^ ((r + 1) * m)) := by
  classical
  have empty : (law n p).real {b | ∀ a, b a = false} = (1 - (p : ℝ)) ^ n := by
    have h := randomSubsetLaw_real_avoidEvent (fun _ : Fin n ↦ p) univ
    simpa [avoidEvent] using h
  have ind (b : Ω n) : (if largest b ≤ m then weight p b else 0) = (if starts b m =
      ∅ then weight p b else 0) - (if ∀ a, b a = false then weight p b else 0) := by
    simp only [largest_le_iff hn hm]
    by_cases h : ∀ a, b a = false
    · have s : starts b m = ∅ := by
        ext a
        simp [starts, h]
      simp [h, s]
    · have yes : ∃ a, b a = true := by
        simpa using h
      simp only [yes, true_and, h, ite_false, sub_zero]
  rw [cdf, event_sum p (fun b ↦ largest b ≤ m)]
  simp only [ind]
  rw [sum_sub_distrib, ← event_sum p (fun b ↦ starts b m = ∅), ← event_sum p (fun b ↦ ∀ a, b a =
    false), no_start hm p, empty]
  unfold term
  ring

open scoped Classical in
/-- **Counting actual large components.** For $n\ge3$ and $m<n$, if at least one bond is cut,
the number of elements of `starts b m` equals the number of distinct reachable vertex sets of
`retained b` with more than $m$ vertices, each component counted once.

Source: derived here by locating the unique entering cut of each component. -/
public theorem large_components {n m} [NeZero n] (hn : 3 ≤ n) (hm : m < n)
    (b : Fin n → Bool) (cuts : ∃ a, b a = true) :
    (starts b m).card = ((univ.image (fun a ↦ univ.filter (fun v ↦
        (retained b).Reachable a v))).filter (fun s ↦ m < s.card)).card := by
  classical
  let C (a : Fin n) := univ.filter (fun v ↦ (retained b).Reachable a v)
  have eq {a v} (h : (retained b).Reachable a v) : C a = C v := by
    ext z
    simp only [C, mem_filter, mem_univ, true_and]
    exact ⟨h.symm.trans, h.trans⟩
  apply card_bij (fun a _ ↦ C a)
  · intro a ha
    obtain ⟨cut, lt⟩ := (start_iff hm b a).mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
        by change m < countAt b a; rwa [component_size hn b cut]⟩
  · intro a ha v hv e
    have cut := ((start_iff hm b a).mp ha).1
    have hit := ((start_iff hm b v).mp hv).1
    have vin : v ∈ C a := e ▸ (mem_filter.mpr ⟨mem_univ _, Reachable.rfl⟩ : v ∈ C v)
    have h := (reachable_from_cut hn b cut).mp (mem_filter.mp vin).2
    by_contra ne
    have pos : 0 < coord a v := by
      by_contra! bad
      have z : v - a = 0 := Fin.ext (by simpa using bad)
      exact ne (sub_eq_zero.mp z).symm
    have bad := h _ pos le_rfl
    rw [show a + ((v - a).val : Fin n) = v from at_coord a v, hit] at bad
    contradiction
  · intro s hs
    obtain ⟨mem, sz⟩ := mem_filter.mp hs
    obtain ⟨v, _, rfl⟩ := mem_image.mp mem
    obtain ⟨a, cut⟩ := cuts
    obtain ⟨u, hu, hr⟩ := anchored hn cut v
    refine ⟨u, (start_iff hm b u).mpr ⟨hu, ?_⟩, eq hr⟩
    rw [← component_size hn b hu, same_size hr]
    exact sz

private lemma zero_term {n m r : ℕ} (hr : 0 < r) (big : n < (r + 1) * (m +
    1)) (p : I) : term n m p r = 0 := by
  have eq := Nat.mul_add (r + 1) m 1
  have lt : n - 1 - (r + 1) * m < r := by
    simp only [mul_one] at eq
    omega
  unfold term
  rw [Nat.choose_eq_zero_of_lt lt]
  simp

private lemma trunc {n m} [NeZero n] (hn : 3 ≤
    n) (hm : m < n) (p : I) {R} (pos : 0 < R) (gt : n < (R + 1) * (m + 1)) :
    cdf n m p = 1 - (1 - (p : ℝ)) ^ n + ∑ r ∈ range R, (-1 : ℝ) ^ (r + 1) * term n m p r := by
  rw [exact_cdf hn hm]
  congr 1
  change (∑ r ∈ range n, (-1 : ℝ) ^ (r + 1) * term n m p r) = _
  rcases le_total R n with le|le
  · symm
    apply sum_subset (range_mono le)
    intro r _ h
    have ge : R ≤ r := Nat.le_of_not_gt (by simpa only [mem_range] using h)
    rw [zero_term (by omega) (gt.trans_le (Nat.mul_le_mul_right _ (by omega))) p, mul_zero]
  · apply sum_subset (range_mono le)
    intro r _ h
    have ge : n ≤ r := Nat.le_of_not_gt (by simpa only [mem_range] using h)
    have e : n < (r + 1) * (m + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [zero_term (by omega) e p, mul_zero]

-- Two components with more than $m$ vertices cannot coexist when $n\le 2m$.
/-- **Upper half of the distribution.** For $n\ge3$ and $n/2\le m<n$,
$\Pr(L\le m)=1-(1-p)^n-np(1-p)^m$, where $L$ is the number of vertices in the largest component of
the $n$-cycle with each edge cut independently with probability $p$.

Source: derived here from the disjoint-start count. -/
public theorem upper_half {n m : ℕ} [NeZero n] (hn : 3 ≤ n) (hm : m < n)
    (half : n ≤ 2 * m) (p : I) :
    cdf n m p = 1 - (1 - (p : ℝ)) ^ n - n * p * (1 - (p : ℝ)) ^ m := by
  rw [trunc hn hm p (R := 1) (by decide) (by omega)]
  simp [term]
  ring

private lemma bounded {n} (b : Ω n) : largest b ≤ n := by
  classical
  unfold largest
  apply Finset.sup_le
  intro a _
  simpa using card_le_univ (univ.filter (fun v ↦ (retained b).Reachable a v))

/-- **Atom at the full vertex count.** For $n\ge3$, if each edge of the $n$-cycle is cut
independently with probability $p$, then the probability that the largest component has all $n$
vertices is $(1-p)^n+np(1-p)^{n-1}$.

Source: derived here for independent edge retention. -/
public theorem full_atom {n : ℕ} [NeZero n] (hn : 3 ≤ n) (p : I) :
    (randomSubsetLaw (fun _ : Fin n ↦ p)).real {b | largest b = n} =
    (1 - (p : ℝ)) ^ n + n * p * (1 - (p : ℝ)) ^ (n - 1) := by
  classical
  let S := {b : Ω n | largest b ≤ n - 1}
  have eq : {b : Ω n | largest b = n} = Sᶜ := by
    ext b
    change largest b = n ↔ ¬ largest b ≤ n - 1
    have := bounded b
    omega
  rw [eq, measureReal_compl (Set.toFinite S).measurableSet]
  change _ - cdf n (n - 1) p = _
  rw [upper_half hn (by omega) (by omega)]
  simp
  ring

/-! ## Macroscopic thresholds in the rare-cut regime -/

private lemma shift_ratio (k : ℕ → ℕ) {x : ℝ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) /
    n) atTop (𝓝 x)) (r i : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - 1 - (r + 1) * k n - i : ℕ) : ℝ) / n) atTop (𝓝 (max (1 - (r + 1 : ℝ) *
        x) 0)) := by
  have inv := tendsto_const_nhds.div_atTop (a := (1 + (i : ℝ))) (tendsto_natCast_atTop_atTop (R :=
      ℝ))
  have base := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hk.const_mul (r + 1 : ℝ))).sub inv
  rw [sub_zero] at base
  apply (base.max (tendsto_const_nhds (x := (0 : ℝ)))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change max (1 - (r + 1 : ℝ) * ((k n : ℝ) / n) - (1 + i) / n) 0 = _
  by_cases fit : 1 + (r + 1) * k n + i ≤ n
  · have e : n - 1 - (r + 1) * k n - i = n - (1 + (r + 1) * k n + i) := by
      omega
    rw [e, Nat.cast_sub fit]
    push_cast
    have ok : 1 + (r + 1 : ℝ) * k n + i ≤ n := by
      exact_mod_cast fit
    rw [show 1 - (r + 1 : ℝ) * ((k n : ℝ) / n) - (1 + i) / n = ((n : ℝ) - (1 + (r + 1 : ℝ) * k n +
      i)) / n by field_simp; ring, max_eq_left (div_nonneg (sub_nonneg.mpr ok) p.le)]
  · have eq : n - 1 - (r + 1) * k n - i = 0 := by
      omega
    rw [eq, Nat.cast_zero, zero_div, max_eq_right]
    have big : (n : ℝ) < 1 + (r + 1 : ℝ) * k n + i := by
      exact_mod_cast (Nat.lt_of_not_ge fit)
    field_simp
    linarith

private lemma choose_ratio {k : ℕ → ℕ} {x : ℝ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) /
    n) atTop (𝓝 x)) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - 1 - (r + 1) * k n).choose r : ℝ) /
        (n : ℝ) ^ r) atTop (𝓝 ((max (1 - (r + 1 : ℝ) * x) 0) ^ r / r.factorial)) := by
  let N (n : ℕ) := n - 1 - (r + 1) * k n
  have lim (i : ℕ) : Tendsto (fun n : ℕ ↦ ((N n).descFactorial i : ℝ) /
      (n : ℝ) ^ i) atTop (𝓝 ((max (1 - (r + 1 : ℝ) * x) 0) ^ i)) := by
    induction i with
    | zero =>
      simp
    | succ i ih =>
      rw [pow_succ]
      apply (ih.mul (shift_ratio k hk r i)).congr
      intro n
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      dsimp only [N]
      ring
  apply ((lim r).div_const (r.factorial : ℝ)).congr
  intro n
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  dsimp only [N]
  field_simp

private lemma open_lim {p : ℕ → I} {k : ℕ → ℕ} {u x : ℝ} (hp : Tendsto (fun n : ℕ ↦ n *
    (p n : ℝ)) atTop (𝓝 u)) (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ (k n)) atTop (𝓝 (Real.exp (-u * x))) := by
  have zero : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
    apply (hp.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (n : ℝ) * (p n : ℝ) / n = _
    field_simp
  have prod : Tendsto (fun n ↦ (p n : ℝ) * (k n : ℝ)) atTop (𝓝 (u * x)) := by
    apply (hp.mul hk).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have den := (tendsto_const_nhds (x := (1 : ℝ))).sub zero
  rw [sub_zero] at den
  have lo := prod.neg.div den (by norm_num)
  rw [div_one, ← neg_mul] at lo
  have main := prod.neg
  rw [← neg_mul] at main
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (Real.continuous_exp.continuousAt.tendsto.comp lo)
      (Real.continuous_exp.continuousAt.tendsto.comp main) _ _ <;>
      filter_upwards [zero.eventually_lt_const zero_lt_one] with n pn
  all_goals have pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr pn
  all_goals rw [← Real.exp_log (pow_pos pos (k n))]
  · apply Real.exp_monotone
    rw [Real.log_pow]
    have b := Real.one_sub_inv_le_log_of_pos pos
    have e : 1 - (1 - (p n : ℝ))⁻¹ = -(p n : ℝ) / (1 - (p n : ℝ)) := by
      field_simp
      ring
    rw [e] at b
    change - ((p n : ℝ) * k n) / (1 - (p n : ℝ)) ≤ _
    linear_combination mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (k n))
  · apply Real.exp_monotone
    rw [Real.log_pow]
    have b := Real.log_le_sub_one_of_pos pos
    change _ ≤ -((p n : ℝ) * k n)
    linear_combination mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (k n))

private lemma term_lim {p : ℕ → I} {k : ℕ → ℕ} {u x : ℝ} (hp : Tendsto (fun n : ℕ ↦ n *
    (p n : ℝ)) atTop (𝓝 u)) (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 x)) (r : ℕ) :
    Tendsto (fun n ↦ term n (k n) (p n) r) atTop (𝓝 (u ^ (r + 1) / (r + 1).factorial *
        (max (1 - (r + 1 : ℝ) * x) 0) ^ r * Real.exp (-(r + 1 : ℝ) * u * x))) := by
  have L := (((hp.pow (r + 1)).mul (choose_ratio hk r)).div_const (r +
      1 : ℝ)).mul ((open_lim hp hk).pow (r + 1))
  rw [← Real.exp_nat_mul] at L
  have eq : u ^ (r + 1) * ((max (1 - (r + 1 : ℝ) * x) 0) ^ r / r.factorial) / (r + 1) *
      Real.exp ((r + 1 : ℕ) * (-u * x)) = u ^ (r + 1) / (r + 1).factorial * (max (1 - (r + 1 : ℝ) *
      x) 0) ^ r * Real.exp (-(r + 1 : ℝ) * u * x) := by
    rw [Nat.factorial_succ]
    push_cast
    rw [show ((r : ℝ) + 1) * (-u * x) = -(r + 1 : ℝ) * u * x by ring]
    field_simp
  rw [eq] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold term
  rw [← pow_mul, mul_comm (k n) (r + 1), mul_pow, pow_succ (n : ℝ)]
  field_simp

private lemma diagonal : Tendsto (fun n : ℕ ↦ (n : ℝ) / n) atTop (𝓝 (1 : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

private lemma fit_top {k : ℕ → ℕ} {x : ℝ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 x))
    (hx : x < 1) : ∀ᶠ n in atTop, k n < n := by
  filter_upwards [hk.eventually_lt_const hx, eventually_gt_atTop 0] with n h hn
  rw [div_lt_one (by positivity)] at h
  exact_mod_cast h

private lemma rare_cut_aux {p : ℕ → I} {m : ℕ → ℕ} {u z : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 u)) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) /
        n) atTop (𝓝 z))
    (hz1 : z < 1) (R : ℕ) (bound : 1 < (R : ℝ) * z) :
    Tendsto (fun n ↦ cdf n (m n) (p n)) atTop (𝓝 (1 - Real.exp (-u) + ∑ r ∈ range R,
      (-1 : ℝ) ^ (r + 1) * (u ^ (r + 1) / (r + 1).factorial * (max (1 - (r + 1 : ℝ) * z) 0) ^ r *
          Real.exp (-(r + 1 : ℝ) * u * z)))) := by
  have A := (tendsto_const_nhds (x := (1 : ℝ))).sub (open_lim hp diagonal)
  rw [mul_one] at A
  have L := A.add (tendsto_finsetSum (range R) (fun r _ ↦
      (term_lim hp hm r).const_mul ((-1 : ℝ) ^ (r + 1))))
  apply L.congr'
  filter_upwards [fit_top hm hz1, (hm.const_mul (R : ℝ)).eventually_const_lt bound,
      eventually_ge_atTop 3] with n hn big size
  let : NeZero n := ⟨by omega⟩
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have rr : 0 < R := by
    by_contra! e
    rw [show R = 0 by omega] at bound
    norm_num at bound
  have gt : n < (R + 1) * (m n + 1) := by
    change 1 < (R : ℝ) * ((m n : ℝ) / n) at big
    rw [← mul_div_assoc, one_lt_div pos] at big
    have ne : n < R * m n := by
      exact_mod_cast big
    exact ne.trans_le (Nat.mul_le_mul (by omega) (by omega))
  exact (trunc size hn (p n) rr gt).symm

-- The cutoff can include a vanishing term: at $jz=1$ with $j\ge2$ the $j$th term is zero.
/-- **Largest component under rare cuts.** If $np_n\to\lambda$ and $m_n/n\to z\in(0,1)$, then
$\Pr(L_n\le m_n)\to1-e^{-\lambda}+\sum_{j=1}^{\lfloor1/z\rfloor+1}(-1)^j\frac{\lambda^j}{j!}
\max(1-jz,0)^{j-1}e^{-j\lambda z}$,
where $L_n$ is the number of vertices in the largest component of the $n$-cycle with each edge cut
independently with probability $p_n$.

Source: derived here from the finite disjoint-start formula, including the uncut case. -/
public theorem rare_cut_cdf {p : ℕ → I} {m : ℕ → ℕ} {u z : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 u))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 z)) (hz : 0 < z) (hz1 : z < 1) :
    Tendsto (fun n ↦ cdf n (m n) (p n)) atTop
      (𝓝 (1 - Real.exp (-u) + ∑ r ∈ range (⌊1 / z⌋₊ + 1), (-1 : ℝ) ^ (r + 1) *
        (u ^ (r + 1) / (r + 1).factorial * (max (1 - (r + 1 : ℝ) * z) 0) ^ r *
          Real.exp (-(r + 1 : ℝ) * u * z)))) := by
  apply rare_cut_aux hp hm hz1
  push_cast
  exact (div_lt_iff₀ hz).mp (Nat.lt_floor_add_one (1 / z))

/-- **Upper half of the rare-cut CDF.** If $np_n\to\lambda$ and $m_n/n\to z$ with $1/2\le z<1$, then
$\Pr(L_n\le m_n)\to1-e^{-\lambda}-\lambda e^{-\lambda z}$, where $L_n$ is the number of vertices in
the largest component of the $n$-cycle with each edge cut independently with probability $p_n$.

Source: derived here from the rare-cut distribution. -/
public theorem rare_cut_upper_half {p : ℕ → I} {m : ℕ → ℕ} {u z : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 u))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 z))
    (hz : 1 / 2 ≤ z) (hz1 : z < 1) :
    Tendsto (fun n ↦ cdf n (m n) (p n)) atTop
      (𝓝 (1 - Real.exp (-u) - u * Real.exp (-u * z))) := by
  have h := rare_cut_aux hp hm hz1 3 (by norm_num; linarith)
  norm_num [sum_range_succ, max_eq_right (by linarith : 1 - 2 * z ≤ 0),
    max_eq_right (by linarith : 1 - 3 * z ≤ 0)] at h
  convert h using 2
  rw [neg_mul, sub_eq_add_neg (1 - Real.exp (-u))]

/-- **Mass at full size in the rare-cut regime.** If each edge of the $n$-cycle is cut independently
with probability $p_n$ and $np_n\to\lambda$, then the probability that all $n$ vertices are
connected tends to $(1+\lambda)e^{-\lambda}$.

Source: derived here from the zero- and one-cut probabilities. -/
public theorem full_atom_limit {p : ℕ → I} {u : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n : ℕ ↦ (randomSubsetLaw (fun _ : Fin n ↦ p n)).real {b | largest b = n})
      atTop (𝓝 ((1 + u) * Real.exp (-u))) := by
  have tail : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 (1 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one]
    change 1 - 1 / (n : ℝ) = _
    field_simp
  have h := (open_lim hp diagonal).add (hp.mul (open_lim hp tail))
  rw [mul_one, ← one_add_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  let : NeZero n := ⟨by omega⟩
  exact (full_atom hn (p n)).symm

end

end MathlibExt.Probability.Percolation.CycleLargestComponents
