/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random edge cuts isolating the root of a recursive tree

On a finite ordered set of labels, sample a uniform recursive tree: each non-root
label independently chooses a smaller parent. While the root component has an edge,
cut one of its edges uniformly and discard the whole branch below the cut. A discarded
edge is never charged at a later step. `cutExpectation` gives the law on a fixed tree,
and `law` averages over the tree as well. Both act on tests of the full list of decrements.

The set $U$ made of the discarded labels **and their attachment parent** encodes the
split without choosing a root twice. The least element of $U$ is the attachment parent;
the next least is the cut child. Conditional on this set, both component trees are free
and uniform. For a cut of size $j$, there are therefore $\binom{s}{j+1}(j-1)!(s-j-1)!$
tree–edge pairs. This gives the decrement probability $s/((s-1)j(j+1))$ and the exact
regeneration of the future size chain.

For isolation from $n$ vertices, stop estimating increments once the component size is
at most $b=\lfloor n/(\log n)^2\rfloor$. Above $b$ the mean decrement is uniformly
asymptotic to $\log n$; its second moment is at most the current size. A centered sum
up to this cutoff has second moment equal to the expected sum of its conditional
variances. Below the cutoff even removing one vertex at a time costs at most $b$ cuts.
The same argument with a size-$j$ reward gives mean-square convergence both on the
$n/\log n$ scale and for the empirical frequencies among executed cuts.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, DOI 10.1017/CBO9781316339831 (not read; unverified),
[§20.2, printed p. 453](https://www.math.cmu.edu/~af1p/Book.pdf#page=463), for the tree
model, and [§20.5, pp. 474, 476](https://www.math.cmu.edu/~af1p/Book.pdf#page=484) for the
cutting literature and its coalescent connection. The section and page numbers are not
verified against this edition. Meir–Moon, *Cutting down recursive
trees* (not read; unverified). The split formulas and estimates below are derived here;
no coalescent branch lengths or second-order fluctuation law are claimed.
-/

noncomputable section
open Finset Function Equiv Filter Topology
namespace MathlibExt.Probability.RecursiveTreeRootIsolation

private def older (s : Finset ℕ) (x : ℕ) := ∃ y ∈ s, y < x

private instance (s : Finset ℕ) (x) : Decidable (older s x) := by
  unfold older
  infer_instance

/-- **Available parents.** Only the least label can use itself.

Source: Frieze–Karoński [§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified). -/
public def allowed (s : Finset ℕ) (x : ℕ) := s.filter (fun y ↦ y < x ∨ (y = x ∧ ¬ older s x))

/-- **Increasing recursive tree on a given label set.** The least label is the root
and points to itself; every other label chooses one of the smaller labels in the set.
Sampling uniformly from these histories is uniform recursive attachment.

Source: Frieze–Karoński [§20.2, p. 453](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified). -/
public abbrev Tree (s : Finset ℕ) := (x : s) → ↥(allowed s x)

/-- **Parent map.** Outside the label set the map fixes its argument. On the tree
the only loop denotes the root, not an edge available for cutting.

Source: parent encoding of the [§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified)
of Frieze–Karoński. -/
public def parent {s} (t : Tree s) (x : ℕ) := if h : x ∈ s then (t ⟨x, h⟩).val else x

private lemma par_mem {s} (t : Tree s) {x} (hx : x ∈ s) : parent t x ∈ s := by
  rw [parent, dite_eq_left hx]
  exact (mem_filter.mp (t ⟨x, hx⟩).2).1

private lemma par_lt {s} (t : Tree s) {x} (hx : x ∈ s) (o : older s x) : parent t x < x := by
  rw [parent, dite_eq_left hx]
  rcases (mem_filter.mp (t ⟨x, hx⟩).2).2 with l|⟨_, h⟩
  · exact l
  · contradiction

private lemma par_fix {s} (t : Tree s) {x} (hx : x ∈ s) (o : ¬ older s x) : parent t x = x := by
  rw [parent, dite_eq_left hx]
  rcases (mem_filter.mp (t ⟨x, hx⟩).2) with ⟨m, l|⟨h, _⟩⟩
  · exact (o ⟨_, m, l⟩).elim
  · exact h

private lemma par_le {s} (t : Tree s) (x) : parent t x ≤ x := by
  by_cases h : x ∈ s
  · by_cases o : older s x
    · exact (par_lt t h o).le
    · exact (par_fix t h o).le
  · simp [parent, h]

private lemma tree_ext {s} {a b : Tree s} (eq : ∀ x ∈ s, parent a x = parent b x) : a = b := by
  funext x
  apply Subtype.ext
  simpa only [parent, dite_eq_left x.2] using eq x x.2

private def make {s : Finset ℕ} (f : ℕ → ℕ) (cl : ∀ x ∈ s, f x ∈ s) (lt : ∀ x ∈ s, older s x →
    f x < x) (rt : ∀ x ∈ s, ¬ older s x → f x = x) : Tree s := fun x ↦ by
  refine ⟨f x, mem_filter.mpr ⟨cl _ x.2, ?_⟩⟩
  by_cases o : older s x
  · exact Or.inl (lt _ x.2 o)
  · exact Or.inr ⟨rt _ x.2 o, o⟩

private lemma pmake {s f cl lt rt x} (hx : x ∈ s) : parent (make (s := s) f cl lt rt) x = f x := by
  simp [parent, make, hx]

private def vertices (s : Finset ℕ) := s.filter (older s)

private lemma eligible {s : Finset ℕ} (h : s.Nonempty) : vertices s = s.erase (s.min' h) := by
  ext x
  simp only [vertices, mem_filter, mem_erase]
  constructor
  · rintro ⟨hx, y, hy, l⟩
    have v := min'_le s y hy
    exact ⟨by omega, hx⟩
  · rintro ⟨ne, hx⟩
    exact ⟨hx, _, min'_mem .., lt_of_le_of_ne (min'_le s x hx) ne.symm⟩

private lemma card_vertices {s : Finset ℕ} (h : s.Nonempty) : (vertices s).card = s.card - 1 := by
  rw [eligible h, card_erase_of_mem (min'_mem ..)]

private lemma card_tree (s : Finset ℕ) : Fintype.card (Tree s) = (s.card - 1).factorial := by
  change Fintype.card ((x : s) → ↥(allowed s x)) = _
  rw [Fintype.card_pi]
  let e := s.orderIsoOfFin rfl
  have row (i : Fin s.card) : Fintype.card (↥(allowed s (e i).val)) = max 1 i.val := by
    have less (j : Fin s.card) : (e j).val < (e i).val ↔ j < i := e.lt_iff_lt
    have old : older s (e i).val ↔ 0 < i.val := by
      constructor
      · rintro ⟨y, hy, l⟩
        obtain ⟨j, eq⟩ := e.surjective ⟨y, hy⟩
        have lt := (less j).mp (by simpa only [eq] using l)
        omega
      · intro h
        let z : Fin s.card := ⟨0, by omega⟩
        exact ⟨e z, (e z).2, (less z).mpr h⟩
    by_cases z : i.val = 0
    · have eq : allowed s (e i).val = {(e i).val} := by
        ext y
        simp only [allowed, mem_filter, mem_singleton]
        constructor
        · rintro ⟨hy, l|⟨eq, _⟩⟩
          · exact ((mt old.mp (by omega)) ⟨y, hy, l⟩).elim
          · exact eq
        · rintro rfl
          exact ⟨(e i).2, Or.inr ⟨rfl, mt old.mp (by omega)⟩⟩
      simp [eq, z]
    · let emb : Fin s.card ↪ ℕ := e.toEquiv.toEmbedding.trans (Embedding.subtype _)
      have eq : allowed s (e i).val = (Iio i).map emb := by
        ext y
        simp only [allowed, mem_filter, Finset.mem_map, mem_Iio]
        constructor
        · rintro ⟨hy, cond⟩
          obtain ⟨j, eq⟩ := e.surjective ⟨y, hy⟩
          have l := cond.resolve_right (fun h ↦ h.2 (old.mpr (by omega)))
          exact ⟨j, (less j).mp (by simpa only [eq] using l), congrArg Subtype.val eq⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨(e j).2, Or.inl ((less j).mpr hj)⟩
      rw [Fintype.card_coe, eq, card_map, Fin.card_Iio, max_eq_right (by omega)]
  rw [← e.toEquiv.prod_comp (fun x : s ↦ Fintype.card ↥(allowed s x))]
  change (∏ i : Fin s.card, Fintype.card ↥(allowed s (e i).val)) = _
  rw [prod_congr rfl (fun i _ ↦ row i)]
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ max 1 i)]
  generalize s.card = n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    cases n with | zero => simp | succ n => simp [Nat.factorial_succ, mul_comm]

/-- **Descendants reached through a label.** For a cuttable child this is exactly the
discarded branch, child included. The function also accepts the root, whose descendants
are the whole tree even though it has no parent edge to cut.

Source: derived for the random recursive tree of Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public def branch {s} (t : Tree s) (a : ℕ) :=
    s.filter (fun x ↦ a ∈ (range (x + 1)).image (fun j ↦ (parent t)^[j] x))

private lemma iter_le {s} (t : Tree s) (j x : ℕ) : (parent t)^[j] x ≤ x := by
  induction j with
  | zero =>
    rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    exact (par_le ..).trans ih

private lemma mem_branch {s} (t : Tree s) (a x) : x ∈ branch t a ↔ x ∈ s ∧ ∃ j :
    ℕ, (parent t)^[j] x = a := by
  simp only [branch, mem_filter, mem_image, mem_range]
  apply and_congr_right
  intro hx
  constructor
  · rintro ⟨j, _, e⟩
    exact ⟨j, e⟩
  · rintro ⟨j, e⟩
    have reaches (x : ℕ) (hx : x ∈ s) :
        (∃ j : ℕ, (parent t)^[j] x = a) → ∃ j < x + 1, (parent t)^[j] x = a := by
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        rintro ⟨j, e⟩
        by_cases self : parent t x = x
        · have z := (show IsFixedPt (parent t) x from self).iterate j
          exact ⟨0, by omega, z.symm.trans e⟩
        · cases j with
          | zero =>
            exact ⟨0, by omega, e⟩
          | succ j =>
            rw [iterate_succ_apply] at e
            have lt := lt_of_le_of_ne (par_le t x) self
            obtain ⟨k, hk, hit⟩ := ih _ lt (par_mem t hx) ⟨j, e⟩
            exact ⟨k + 1, by omega, (iterate_succ_apply ..).trans hit⟩
    exact reaches x hx ⟨j, e⟩

private lemma branch_self {s} (t : Tree s) {a} (ha : a ∈ s) : a ∈ branch t a :=
    (mem_branch ..).mpr ⟨ha, 0, rfl⟩

private lemma branch_min {s} {t : Tree s} {a x} (hx : x ∈ branch t a) : a ≤ x := by
  obtain ⟨_, j, e⟩ := (mem_branch ..).mp hx
  exact e ▸ iter_le t j x

private lemma branch_step {s} (t : Tree s) {a x} (hx : x ∈ s) (ne : x ≠ a) :
    parent t x ∈ branch t a ↔ x ∈ branch t a := by
  rw [mem_branch, mem_branch]
  constructor
  · rintro ⟨_, j, h⟩
    exact ⟨hx, j + 1, (iterate_succ_apply ..).trans h⟩
  · rintro ⟨_, j, h⟩
    cases j with | zero => exact (ne h).elim | succ j => exact ⟨par_mem t hx, j,
        by simpa only [iterate_succ_apply] using h⟩

private lemma rootChoice {s : Finset ℕ} (x : s) : s.min' ⟨x, x.2⟩ ∈ allowed s x := by
  let q := s.min' ⟨x, x.2⟩
  have h := min'_le s x x.2
  refine mem_filter.mpr ⟨min'_mem .., ?_⟩
  by_cases e : q = x.val
  · exact Or.inr ⟨e, fun ⟨y, hy, lt⟩ ↦ (not_lt_of_ge (e ▸ min'_le s y hy)) lt⟩
  · exact Or.inl (lt_of_le_of_ne h e)

private def part {s : Finset ℕ} (t : Tree s) (b : Finset ℕ) : Tree b := fun x ↦ if h :
    parent t x ∈ allowed b x then ⟨_, h⟩ else ⟨_, rootChoice x⟩

private lemma part_eq {s b} (t : Tree s) {x} (hx : x ∈ b) (h : parent t x ∈ allowed b x) :
    parent (part t b) x = parent t x := by
  simp [part, parent, dite_eq_left hx]
  split_ifs <;> simp_all [parent]

private def keep {s} (t : Tree s) (a : ℕ) := s \ branch t a

private lemma keep_par {s} (t : Tree s) (a) {x} (h : x ∈ keep t a) : parent t x ∈ keep t a := by
  obtain ⟨hx, no⟩ := mem_sdiff.mp h
  have ne : x ≠ a := fun e ↦ no (e ▸ branch_self t (e ▸ hx))
  exact mem_sdiff.mpr ⟨par_mem t hx, mt (branch_step t hx ne).mp no⟩

private lemma kept_eq {s} (t : Tree s) (a) {x} (h : x ∈ keep t a) :
    parent (part t (keep t a)) x = parent t x := by
  apply part_eq t h
  have hx := (mem_sdiff.mp h).1
  refine mem_filter.mpr ⟨keep_par t a h, ?_⟩
  by_cases o : older s x
  · exact Or.inl (par_lt t hx o)
  · exact Or.inr ⟨par_fix t hx o, fun ⟨y, hy, l⟩ ↦ o ⟨y, (mem_sdiff.mp hy).1, l⟩⟩

private lemma sub_eq {s} (t : Tree s) {a x} (ha : a ∈ s) (h : x ∈ branch t a) (ne : x ≠ a) :
    parent (part t (branch t a)) x = parent t x := by
  apply part_eq t h
  have hx := (mem_filter.mp h).1
  have lt := lt_of_le_of_ne (branch_min h) ne.symm
  exact mem_filter.mpr ⟨(branch_step t hx ne).mpr h, Or.inl (par_lt t hx ⟨a, ha, lt⟩)⟩

private lemma desc_criterion {s D} (t : Tree s) (a) (sub : D ⊆ s) (ha : a ∈ D) (inside : ∀ x ∈ D,
    x ≠ a → parent t x ∈ D ∧ parent t x < x) (outside :
    ∀ x ∈ s \ D, parent t x ∈ s \ D) : branch t a = D := by
  have pos (x : ℕ) (h : x ∈ D) : x ∈ branch t a := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases e : x = a
      · subst x
        exact branch_self t (sub ha)
      · obtain ⟨m, l⟩ := inside x h e
        exact (branch_step t (sub h) e).mp (ih _ l m)
  ext x
  constructor
  · intro h
    by_contra no
    obtain ⟨hx, j, e⟩ := (mem_branch ..).mp h
    have k (i : ℕ) : (parent t)^[i] x ∈ s \ D := by
      induction i with
      | zero =>
        exact mem_sdiff.mpr ⟨hx, no⟩
      | succ i ih =>
        rw [iterate_succ_apply']
        exact outside _ ih
    exact (mem_sdiff.mp (e ▸ k j)).2 ha
  · exact pos x

private lemma root_older {s D : Finset ℕ} {a q} (h : ∀ x ∈ D, a ≤ x) (hq : q ∈ s) (lt : q < a) {x} :
    older s x → older (s \ D) x := by
  rintro ⟨y, hy, l⟩
  by_cases d : y ∈ D
  · exact ⟨q, mem_sdiff.mpr ⟨hq, fun hq ↦ (not_le_of_gt lt) (h _ hq)⟩, lt_trans (lt_of_lt_of_le lt
        (h _ d)) l⟩
  · exact ⟨y, mem_sdiff.mpr ⟨hy, d⟩, l⟩

private def joinFn {s D : Finset ℕ} (a q : ℕ) (u : Tree (s \ D)) (v : Tree D) (x : ℕ) :=
    if x = a then q else if x ∈ D then parent v x else parent u x

private def join {s D : Finset ℕ} {a q} (sub : D ⊆ s) (ha : a ∈ D) (h : ∀ x ∈ D, a ≤
    x) (hq : q ∈ s) (lt : q < a) (u : Tree (s \ D)) (v : Tree D) : Tree s := by
  apply make (joinFn a q u v)
  · intro x hx
    by_cases e : x = a
    · simpa [joinFn, e] using hq
    by_cases d : x ∈ D
    · simpa [joinFn, e, d] using sub (par_mem v d)
    · simpa [joinFn, e, d] using (mem_sdiff.mp (par_mem u (mem_sdiff.mpr ⟨hx, d⟩))).1
  · intro x hx o
    by_cases e : x = a
    · simpa [joinFn, e] using lt
    by_cases d : x ∈ D
    · simpa [joinFn, e, d] using par_lt v d ⟨a, ha, lt_of_le_of_ne (h x d) (Ne.symm e)⟩
    · simpa [joinFn, e, d] using par_lt u (mem_sdiff.mpr ⟨hx, d⟩) (root_older h hq lt o)
  · intro x hx o
    have ne : x ≠ a := fun e ↦ o ⟨q, hq, e ▸ lt⟩
    have d : x ∉ D := fun d ↦ o ⟨q, hq, lt_of_lt_of_le lt (h x d)⟩
    simp [joinFn, ne, d, par_fix u (mem_sdiff.mpr ⟨hx, d⟩) (fun ⟨y, hy, l⟩ ↦ o ⟨y,
      (mem_sdiff.mp hy).1, l⟩)]

private lemma join_par {s D : Finset ℕ} {a q sub ha h hq lt} (u : Tree (s \ D)) (v : Tree D) {x}
    (hx : x ∈ s) : parent (join (a := a) (q := q) sub ha h hq lt u v) x = joinFn a q u v x :=
    pmake hx

private lemma join_branch {s D : Finset ℕ} {a q} (sub : D ⊆ s) (ha : a ∈ D) (h : ∀ x ∈ D, a ≤
    x) (hq : q ∈ s) (lt : q < a) (u : Tree (s \ D)) (v :
    Tree D) : branch (join sub ha h hq lt u v) a = D := by
  apply desc_criterion _ _ sub ha
  · intro x hx e
    rw [join_par _ _ (sub hx)]
    simp only [joinFn, ite_eq_right e, ite_eq_left hx]
    exact ⟨par_mem v hx, par_lt v hx ⟨a, ha, lt_of_le_of_ne (h _ hx) (Ne.symm e)⟩⟩
  · intro x hx
    obtain ⟨xs, d⟩ := mem_sdiff.mp hx
    rw [join_par _ _ xs]
    simpa [joinFn, d, show x ≠ a from fun e ↦ d (e ▸ ha)] using par_mem u hx

private def tag {s : Finset ℕ} (t : Tree s) (a : ℕ) := insert (parent t a) (branch t a)

private abbrev Draw (s : Finset ℕ) := Tree s × ↥(vertices s)

private lemma tag_data {s : Finset ℕ} (z : Draw s) : let a := z.2.val
let q := parent z.1 a
let D := branch z.1 a
q < a ∧ a ∈ D ∧ q ∉ D ∧ tag z.1 a ⊆ s ∧ 2 ≤ (tag z.1 a).card := by
  obtain ⟨ha, old⟩ := mem_filter.mp z.2.2
  have lt := par_lt z.1 ha old
  have mem := branch_self z.1 ha
  have out : parent z.1 z.2.val ∉ branch z.1 z.2.val := fun hx ↦ (not_le_of_gt lt) (branch_min hx)
  have co := card_pos.mpr (show (branch z.1 z.2.val).Nonempty from ⟨_, mem⟩)
  dsimp only
  unfold tag
  rw [card_insert_of_notMem out]
  exact ⟨lt, mem, out, insert_subset (par_mem z.1 ha) (filter_subset ..), by omega⟩

private def Tags (s : Finset ℕ) := s.powerset.filter (fun U ↦ 2 ≤ U.card)

private def low (U : Finset ℕ) := if h : U.Nonempty then U.min' h else 0

private def off (U : Finset ℕ) := U.erase (low U)

private lemma low_mem {U : Finset ℕ} (h : U.Nonempty) : low U ∈ U := by
  rw [low, dite_eq_left h]
  exact min'_mem ..

private lemma low_le {U : Finset ℕ} {x} (hx : x ∈ U) : low U ≤ x := by
  simp only [low, dite_eq_left (show U.Nonempty from ⟨x, hx⟩)]
  exact min'_le _ _ hx

private lemma low_tag {s} (z : Draw s) : low (tag z.1 z.2.val) = parent z.1 z.2.val := by
  obtain ⟨lt, mem, out, _, _⟩ := tag_data z
  let U := tag z.1 z.2.val
  have q : parent z.1 z.2.val ∈ U := mem_insert_self ..
  apply le_antisymm (low_le q)
  have h := low_mem (show U.Nonempty from ⟨_, q⟩)
  rcases mem_insert.mp h with e | b
  · exact e.ge
  · exact lt.le.trans (branch_min b)

private lemma off_tag {s} (z : Draw s) : off (tag z.1 z.2.val) = branch z.1 z.2.val := by
  obtain ⟨_, _, out, _, _⟩ := tag_data z
  rw [off, low_tag, tag, erase_insert out]

private lemma child_tag {s} (z : Draw s) : low (off (tag z.1 z.2.val)) = z.2.val := by
  rw [off_tag]
  have mem := (tag_data z).2.1
  exact le_antisymm (low_le mem) (branch_min (low_mem ⟨_, mem⟩))

private lemma tagFacts {s U} (h : U ∈ Tags s) :
    off U ⊆ s ∧ low (off U) ∈ off U ∧ low U ∈ s ∧ low U < low (off U) ∧ U = insert (low U)
    (off U) := by
  obtain ⟨sub, sz⟩ := mem_filter.mp h
  have us := mem_powerset.mp sub
  have ne := card_pos.mp (by omega : 0 < U.card)
  have q := low_mem ne
  have size : (off U).card = U.card - 1 := card_erase_of_mem q
  have a := low_mem (card_pos.mp (by omega : 0 < (off U).card))
  have w := mem_erase.mp a
  exact ⟨(erase_subset ..).trans us, a, us q, lt_of_le_of_ne (low_le w.2) w.1.symm,
      (insert_erase q).symm⟩

private def glue {s U} (h : U ∈ Tags s) (u : Tree (s \ off U)) (v : Tree (off U)) :=
    join (tagFacts h).1 (tagFacts h).2.1 (fun _ hx ↦ low_le hx) (tagFacts h).2.2.1
    (tagFacts h).2.2.2.1 u v

private lemma glue_branch {s U} (h : U ∈ Tags s) (u : Tree (s \ off U)) (v : Tree (off U)) :
    branch (glue h u v) (low (off U)) = off U := join_branch ..

private lemma glue_par {s U} (h : U ∈ Tags s) (u : Tree (s \ off U)) (v : Tree (off U)) {x}
    (hx : x ∈ s) : parent (glue h u v) x = joinFn (low (off U)) (low U) u v x := join_par _ _ hx

private def uncut {s U} (h : U ∈ Tags s) (u : Tree (s \ off U)) (v : Tree (off U)) :
    {z : Draw s // tag z.1 z.2.val = U} := by
  let a := low (off U)
  let q := low U
  obtain ⟨sub, ha, hq, lt, eq⟩ := tagFacts h
  have eligible : a ∈ vertices s := mem_filter.mpr ⟨sub ha, q, hq, lt⟩
  refine ⟨(glue h u v, ⟨a, eligible⟩), ?_⟩
  change insert (parent (glue h u v) a) (branch (glue h u v) a) = U
  rw [glue_branch, glue_par h u v (sub ha)]
  simpa [joinFn, a] using eq.symm

-- For a fixed set U including the attachment parent, split and rejoin are inverse.
private def cutEq {s U} (h : U ∈ Tags s) :
    {z : Draw s // tag z.1 z.2.val = U} ≃ Tree (s \ off U) × Tree (off U) where
  toFun z := (part z.1.1 _, part z.1.1 _)
  invFun z := uncut h z.1 z.2
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply tree_ext
      intro x hx
      change parent (glue h (part z.1.1 _) (part z.1.1 _)) x = parent z.1.1 x
      rw [glue_par h _ _ hx]
      have q := low_tag z.val
      have a := child_tag z.val
      have d := off_tag z.val
      rw [z.2] at q a d
      unfold joinFn
      by_cases e : x = z.1.2.val
      · simpa [a, e] using q
      · rw [ite_eq_right (show x ≠ low (off U) by rwa [a])]
        by_cases b : x ∈ branch z.1.1 z.1.2.val
        · rw [ite_eq_left (show x ∈ off U by rwa [d])]
          change parent (part z.1.1 (off U)) x = _
          rw [d]
          exact sub_eq _ (mem_filter.mp z.1.2.2).1 b e
        · rw [ite_eq_right (show x ∉ off U by rwa [d])]
          change parent (part z.1.1 (s \ off U)) x = _
          rw [d]
          exact kept_eq _ _ (mem_sdiff.mpr ⟨hx, b⟩)
    · apply Subtype.ext
      change low (off U) = z.1.2.val
      simpa only [z.2] using child_tag z.val
  right_inv := by
    rintro ⟨u, v⟩
    obtain ⟨sub, ha, hq, lt, eq⟩ := tagFacts h
    apply Prod.ext
    · apply tree_ext
      intro x hx
      have d := (mem_sdiff.mp hx).2
      have e : x ≠ low (off U) := fun e ↦ d (e ▸ ha)
      change parent (part (glue h u v) (s \ off U)) x = parent u x
      apply Eq.trans (part_eq _ hx ?_) ?_
      · rw [glue_par h u v (mem_sdiff.mp hx).1]
        simp only [joinFn, e, d, ite_false]
        simpa only [parent, dite_eq_left hx] using (u ⟨x, hx⟩).2
      · rw [glue_par h u v (mem_sdiff.mp hx).1]
        simp [joinFn, e, d]
    · apply tree_ext
      intro x hx
      change parent (part (glue h u v) (off U)) x = parent v x
      by_cases e : x = low (off U)
      · have no : ¬ older (off U) x := fun ⟨y, hy, lt⟩ ↦ (not_lt_of_ge (e ▸ low_le hy)) lt
        rw [par_fix _ hx no, par_fix _ hx no]
      · apply Eq.trans (part_eq _ hx ?_) ?_
        · rw [glue_par h u v (sub hx)]
          simp only [joinFn, e, hx, ite_false, ite_true]
          simpa only [parent, dite_eq_left hx] using (v ⟨x, hx⟩).2
        · rw [glue_par h u v (sub hx)]
          simp [joinFn, e, hx]

private def avg {α : Type*} [Fintype α] (F : α → ℝ) := (∑ x, F x) / (Fintype.card α : ℝ)

private lemma avg_const {α : Type*} [Fintype α] [Nonempty α] (a : ℝ) : avg (fun _ : α ↦ a) = a := by
  simp [avg, Fintype.card_ne_zero]

private lemma tags_ok {s} (z : Draw s) : tag z.1 z.2.val ∈ Tags s :=
    mem_filter.mpr ⟨mem_powerset.mpr (tag_data z).2.2.2.1, (tag_data z).2.2.2.2⟩

private lemma avg_next {s : Finset ℕ} (F : Draw s → ℝ) :
    avg (fun t : Tree s ↦ avg (fun a : vertices s ↦ F (t, a))) = avg F := by
  simp [avg, Fintype.sum_prod_type, Fintype.card_prod, sum_div, div_div, mul_comm]

private lemma fiber_sum {s U} (h : U ∈ Tags s) (F : Draw s → ℝ) :
    (∑ z : Draw s, if tag z.1 z.2.val = U then F z else 0) = ∑ u : Tree (s \ off U), ∑ v :
    Tree (off U), F (uncut h u v).val := by
  classical
  rw [← sum_filter, ← sum_attach]
  let e : ↥(univ.filter (fun z : Draw s ↦ tag z.1 z.2.val = U)) ≃ {z : Draw s // tag z.1 z.2.val =
      U} := Equiv.subtypeEquivRight (fun _ ↦ by simp)
  let iso := e.trans (cutEq h)
  simp only [attach_eq_univ]
  rw [← Equiv.sum_comp iso.symm (fun z ↦ F z.val), Fintype.sum_prod_type]
  rfl

private lemma total_sum {s : Finset ℕ} (F : Draw s → ℝ) : (∑ z, F z) = ∑ U ∈ Tags s, ∑ u :
    Tree (s \ off U), ∑ v : Tree (off U), if h : U ∈ Tags s then F (uncut h u v).val else 0 := by
  classical
  have row (z : Draw s) : F z = ∑ U ∈ Tags s, if tag z.1 z.2.val = U then F z else 0 := by
    simp [tags_ok z]
  rw [sum_congr rfl (fun z _ ↦ row z), sum_comm]
  apply sum_congr rfl
  intro U h
  simpa only [dite_eq_left h] using fiber_sum h F

private lemma retained {s U} (h : U ∈ Tags s) (u : Tree (s \ off U)) (v : Tree (off U)) :
    part (glue h u v) (s \ off U) = u := congrArg Prod.fst ((cutEq h).apply_symm_apply (u, v))

private lemma off_card {s U} (h : U ∈ Tags s) : (off U).card = U.card - 1 := by
  obtain ⟨_, hs⟩ := mem_filter.mp h
  exact card_erase_of_mem (low_mem (card_pos.mp (by omega)))

private lemma keep_card {s : Finset ℕ} (t : Tree s) (a : vertices s) :
    (keep t a.val).card = s.card - (branch t a.val).card := card_sdiff_of_subset (filter_subset ..)

private def prob (s j : ℕ) : ℝ := (s : ℝ) / (((s - 1 : ℕ) : ℝ) * (j : ℝ) * (j + 1 : ℝ))

private lemma den_pos {s : Finset ℕ} (size : 2 ≤ s.card) : 0 < (Fintype.card (Draw s) : ℝ) := by
  rw [Fintype.card_prod, card_tree, Fintype.card_coe, card_vertices (card_pos.mp (by omega))]
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (by omega : 0 < s.card - 1)

private lemma coef {s j : ℕ} (sz : 2 ≤ s) (lo : 0 < j) (lt : j < s) :
    ((s.choose (j + 1) : ℝ) * ((s - j - 1).factorial : ℝ) * (j - 1).factorial) /
    (((s - 1).factorial : ℝ) * ((s - 1 : ℕ) : ℝ)) = prob s j := by
  have fac := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ s by omega)
  rw [show s - (j + 1) = s - j - 1 by omega, Nat.factorial_succ, ← Nat.mul_factorial_pred
    (show j ≠ 0 by omega), ← Nat.mul_factorial_pred (show s ≠ 0 by omega)] at fac
  have eq := congrArg (Nat.cast (R := ℝ)) fac
  push_cast at eq
  unfold prob
  have a : ((s - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  linear_combination eq

private lemma sum_tags {s : Finset ℕ} (size : 2 ≤ s.card) (G : ℕ → ℝ) :
    (∑ U ∈ Tags s, G (U.card - 1)) = ∑ i :
    Fin (s.card - 1), ((s.card.choose (i.val + 2)) : ℝ) * G (i.val + 1) := by
  classical
  have row (U : Finset ℕ) (h : U ∈ Tags s) : G (U.card - 1) = ∑ i :
      Fin (s.card - 1), if U.card = i.val + 2 then G (i.val + 1) else 0 := by
    obtain ⟨sub, lo⟩ := mem_filter.mp h
    have hi := card_le_card (mem_powerset.mp sub)
    let a : Fin (s.card - 1) := ⟨U.card - 2, by omega⟩
    have mem : ∀ i : Fin (s.card - 1), U.card = i.val + 2 ↔ i = a := by
      intro i
      change _ ↔ i = ⟨U.card - 2, _⟩
      rw [Fin.ext_iff]
      dsimp
      omega
    simp_rw [mem]
    simp [a, show U.card - 2 + 1 = U.card - 1 by omega]
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have eq : (Tags s).filter (fun U ↦ U.card = i.val + 2) = s.powersetCard (i.val + 2) := by
    ext U
    simp [Tags, mem_powersetCard]
    omega
  rw [eq, card_powersetCard]

private lemma drop_pos {s} (t : Tree s) (a : vertices s) : 0 < (branch t a.val).card :=
    card_pos.mpr ⟨a.val, branch_self t (mem_filter.mp a.2).1⟩

private lemma keep_lt {s} (t : Tree s) (a : vertices s) : (keep t a.val).card < s.card := by
  rw [keep_card]
  have pos := drop_pos t a
  have hi := card_le_card (filter_subset (s := s) (fun x ↦ a.val ∈ (range (x + 1)).image (fun j ↦
      (parent t)^[j] x)))
  change (branch t a.val).card ≤ s.card at hi
  omega

private lemma keep_pos {s} (t : Tree s) (a : vertices s) : 0 < (keep t a.val).card := by
  apply card_pos.mpr
  have lt := par_lt t (mem_filter.mp a.2).1 (mem_filter.mp a.2).2
  exact ⟨parent t a.val, mem_sdiff.mpr ⟨par_mem t (mem_filter.mp a.2).1, fun h ↦
      (not_le_of_gt lt) (branch_min h)⟩⟩

/-- **Cut expectation on a fixed recursive tree.** Average the supplied function of
the decrement list over uniform successive cuts in the surviving root component.
Each cut removes a positive number of labels and only executed cuts enter the list.

Source: the model is Frieze–Karoński [§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified);
the recursive-tree cutting literature is discussed in §20.5. -/
public def cutExpectation {s : Finset ℕ} (t : Tree s) (F : List ℕ → ℝ) : ℝ :=
  if s.card ≤ 1 then F [] else avg (fun a : vertices s ↦ cutExpectation (part t (keep t a.val))
      (fun l ↦ F ((branch t a.val).card :: l)))
termination_by s.card
decreasing_by exact keep_lt t a

/-- **Uniform tree and cut law.** Average over all increasing parent histories
before choosing a uniformly random edge from the current root component at each step.

Source: Frieze–Karoński [§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified) for the tree. -/
public def law (s : Finset ℕ) (F : List ℕ → ℝ) := avg (fun t : Tree s ↦ cutExpectation t F)

private def E (n : ℕ) (F : List ℕ → ℝ) : ℝ := if _h : n ≤ 1 then F [] else ∑ i :
    Fin (n - 1), prob n (i.val + 1) * E (n - (i.val + 1)) (fun l ↦ F ((i.val + 1) :: l))
termination_by n
decreasing_by omega

-- Average first over the two component trees in each split fiber. The retained
-- tree enters with exactly its own uniform law, with the size as the only state.
private lemma fresh_law (s : Finset ℕ) (F : List ℕ → ℝ) : law s F = E s.card F := by
  classical
  generalize eq : s.card = n
  induction n using Nat.strong_induction_on generalizing s F with
  | ind n ih =>
    by_cases small : n ≤ 1
    · have row (t : Tree s) : cutExpectation t F = F [] := by
        rw [cutExpectation, ite_eq_left (by omega)]
      have : Nonempty (Tree s) := Fintype.card_pos_iff.mp
          (by rw [card_tree]; exact Nat.factorial_pos _)
      unfold law
      simp_rw [row]
      rw [avg_const, E, dite_eq_left small]
    have sz : 2 ≤ s.card := by
      omega
    let next (z : Draw s) := cutExpectation (part z.1 (keep z.1 z.2.val)) (fun l ↦
        F ((branch z.1 z.2.val).card :: l))
    have row (t : Tree s) : cutExpectation t F = avg (fun a : vertices s ↦ next (t, a)) := by
      rw [cutExpectation, ite_eq_right (by omega)]
    have st := total_sum next
    let G (j : ℕ) := ((s.card - j - 1).factorial : ℝ) * (j - 1).factorial * E (s.card - j) (fun l ↦
        F (j :: l))
    have one (U : Finset ℕ) (hu : U ∈ Tags s) :
        (∑ u : Tree (s \ off U), ∑ v : Tree (off U),
        if h : U ∈ Tags s then next (uncut h u v).val else 0) = G (U.card - 1) := by
      let D := off U
      let B := s \ D
      have ds := off_card hu
      have bs : B.card = s.card - D.card := card_sdiff_of_subset (tagFacts hu).1
      have gt := (mem_filter.mp hu).2
      have entry (u : Tree B) (v : Tree D) :
          next (uncut hu u v).val = cutExpectation u (fun l ↦ F (D.card :: l)) := by
        change cutExpectation (part (glue hu u v) (s \ branch (glue hu u v) (low (off U)))) (fun l ↦
            F ((branch (glue hu u v) (low (off U))).card :: l)) = _
        rw [glue_branch, retained]
      simp only [dite_eq_left hu]
      rw [sum_congr rfl (fun u _ ↦ sum_congr rfl (fun v _ ↦ entry u v))]
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      have less : B.card < n := by
        dsimp only [B, D] at bs ⊢
        have hi := card_le_card (tagFacts hu).1
        omega
      have av := ih B.card less B (fun l ↦ F (D.card :: l)) rfl
      have pos : (Fintype.card (Tree B) : ℝ) ≠ 0 := by
        rw [card_tree]
        positivity
      unfold law avg at av
      rw [div_eq_iff pos] at av
      change (Fintype.card (Tree D) : ℝ) * _ = G _
      rw [av, card_tree, card_tree, bs]
      dsimp only [D]
      rw [ds]
      unfold G
      ring
    rw [sum_congr rfl one, sum_tags sz G] at st
    unfold law
    simp_rw [row]
    rw [avg_next]
    unfold avg
    rw [st, Fintype.card_prod, card_tree, Fintype.card_coe, card_vertices (card_pos.mp (by omega)),
      Nat.cast_mul, sum_div, E, dite_eq_right small]
    subst n
    apply sum_congr rfl
    intro i _
    have l := i.isLt
    have cf := coef (s := s.card) (j := i.val + 1) sz (by omega) (by omega)
    unfold G
    rw [← cf]
    ring

private def Mix (s : ℕ) (f : ℕ → ℝ) := ∑ i : Fin (s - 1), prob s (i.val + 1) * f (i.val + 1)

private lemma ppos (s j) : 0 ≤ prob s j := by
  unfold prob
  positivity

private lemma mix_norm {s : ℕ} (hs : 2 ≤ s) : Mix s (fun _ ↦ 1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  unfold Mix
  simp only [mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ prob (k + 2) (j + 1))]
  have row (i : ℕ) : prob (k + 2) (i + 1) = ((k + 2 : ℝ) / (k + 1)) * ((i + 1 : ℝ)⁻¹ - (i +
      2 : ℝ)⁻¹) := by
    unfold prob
    rw [show k + 2 - 1 = k + 1 by omega]
    push_cast
    field_simp
    ring
  simp_rw [row]
  rw [← mul_sum]
  have tel := sum_range_sub' (fun i : ℕ ↦ (i + 1 : ℝ)⁻¹) (k + 1)
  push_cast at tel
  simp_rw [show ∀ i : ℕ, (i : ℝ) + 1 + 1 = i + 2 from fun i ↦ by ring] at tel
  rw [show k + 2 - 1 = k + 1 by omega, tel]
  field_simp
  ring

private lemma mix_add (n : ℕ) (f g : ℕ → ℝ) : Mix n (fun j ↦ f j + g j) = Mix n f + Mix n g := by
  simp [Mix, mul_add, sum_add_distrib]

private lemma mix_smul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) : Mix n (fun j ↦ c * f j) = c * Mix n f := by
  simp [Mix, mul_sum, mul_left_comm]

private lemma mix_const {n : ℕ} (h : 2 ≤ n) (c : ℝ) : Mix n (fun _ ↦ c) = c := by
  simpa only [mul_one, mix_norm h] using mix_smul n c (fun _ ↦ 1)

private lemma mix_mono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ j, 1 ≤ j → j < n → f j ≤ g j) :
    Mix n f ≤ Mix n g := by
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (ppos ..)
  exact h _ (by omega) (by have := j.isLt; omega)

private lemma mix_eq {n : ℕ} {f g : ℕ → ℝ} (h : ∀ j, 1 ≤ j → j < n → f j = g j) :
    Mix n f = Mix n g := le_antisymm (mix_mono (fun j a b ↦ (h j a b).le)) (mix_mono (fun j a b ↦
    (h j a b).symm.le))

private def mu (n : ℕ) := Mix n (fun j ↦ (j : ℝ))

private lemma drift {n : ℕ} (hn : 2 ≤ n) :
    mu n = (n : ℝ) / (n - 1 : ℝ) * ((harmonic n : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  unfold mu Mix
  rw [show k + 2 - 1 = k + 1 by omega, Fin.sum_univ_eq_sum_range (fun i ↦ prob (k + 2) (i + 1) *
    (i + 1 : ℕ))]
  have row (i : ℕ) : prob (k + 2) (i + 1) * (i + 1 : ℕ) = ((k + 2 : ℝ) / (k + 1)) * (i +
      2 : ℝ)⁻¹ := by
    unfold prob
    rw [show k + 2 - 1 = k + 1 by omega]
    push_cast
    field_simp
    ring
  simp_rw [row]
  rw [← mul_sum]
  have harm (k : ℕ) : (∑ i ∈ range (k + 1), (i + 2 : ℝ)⁻¹) = (harmonic (k + 2) : ℝ) - 1 := by
    induction k with
    | zero =>
      norm_num [harmonic_succ]
    | succ k ih =>
      rw [sum_range_succ, ih, harmonic_succ (k + 2)]
      push_cast
      ring
  rw [harm]
  push_cast
  ring

private lemma drift_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log n - 1 ≤ mu n ∧ mu n ≤ Real.log n + 1 := by
  have t : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have pos : (0 : ℝ) < n - 1 := by
    linarith
  have low := Real.log_le_log (by linarith : 0 < (n : ℝ)) (show (n : ℝ) ≤ n + 1 by linarith)
  have a := log_add_one_le_harmonic n
  have b := harmonic_le_one_add_log n
  push_cast at a
  have h1 : (1 : ℝ) ≤ harmonic n := by
    have hk (i : ℕ) : (1 : ℝ) ≤ harmonic (i + 1) := by
      induction i with
      | zero =>
        norm_num [harmonic_succ]
      | succ i ih =>
        rw [harmonic_succ (i + 1)]
        push_cast
        exact le_add_of_le_of_nonneg ih (by positivity)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact hk k
  rw [drift hn]
  constructor
  · apply le_trans _ (le_mul_of_one_le_left (sub_nonneg.mpr h1) ((one_le_div pos).mpr
        (by linarith)))
    linarith
  · have logle := Real.log_le_sub_one_of_pos (by linarith : 0 < (n : ℝ))
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    nlinarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n : (0 : ℝ) ≤ n), logle]

private lemma second {n : ℕ} (hn : 2 ≤ n) : Mix n (fun j ↦ (j : ℝ) ^ 2) ≤ n := by
  unfold Mix
  let c := (n : ℝ) / (n - 1 : ℝ)
  have row (i : Fin (n - 1)) : prob n (i.val + 1) * (i.val + 1 : ℕ) ^ 2 ≤ c := by
    unfold prob c
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    have z : (1 : ℝ) < n := by
      exact_mod_cast hn
    field_simp
    nlinarith only [Nat.cast_nonneg i.val (α := ℝ), Nat.cast_nonneg n (α := ℝ)]
  apply (sum_le_sum (fun i _ ↦ row i)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold c
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have z : (1 : ℝ) < n := by
    exact_mod_cast hn
  field_simp
  norm_num

private def Valid : ℕ → List ℕ → Prop
  | n, [] =>
    n ≤ 1
  | n, j :: l =>
    1 ≤ j ∧ j < n ∧ Valid (n - j) l

private lemma E_step {n : ℕ} (h : 2 ≤ n) (F) :
    E n F = Mix n (fun j ↦ E (n - j) (fun l ↦ F (j :: l))) := by
  rw [E, dite_eq_right (by omega)]
  rfl

private lemma E_small {n} (small : n ≤ 1) (f : List ℕ → ℝ) : E n f = f [] := by
  rw [E, dite_eq_left small]

private lemma E_mono {n : ℕ} {f g : List ℕ → ℝ} (h : ∀ l, Valid n l → f l ≤ g l) :
    E n f ≤ E n g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases small : n ≤ 1
    · rw [E, E, dite_eq_left small, dite_eq_left small]
      exact h [] small
    · rw [E_step (by omega), E_step (by omega)]
      apply mix_mono
      intro j lo lt
      exact ih (n - j) (by omega) (fun l hl ↦ h (j :: l) ⟨lo, lt, hl⟩)

private lemma E_eq {n} {f g : List ℕ → ℝ} (h : ∀ l, Valid n l → f l = g l) : E n f = E n g :=
    le_antisymm (E_mono (fun l hl ↦ (h l hl).le)) (E_mono (fun l hl ↦ (h l hl).symm.le))

private lemma E_const (n : ℕ) (c : ℝ) : E n (fun _ ↦ c) = c := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 1
    · rw [E, dite_eq_left h]
    · rw [E_step (by omega)]
      apply Eq.trans _ (mix_const (by omega : 2 ≤ n) c)
      apply mix_eq
      intro j a b
      exact ih (n - j) (by omega)

private lemma E_add (n : ℕ) (f g : List ℕ → ℝ) : E n (fun l ↦ f l + g l) = E n f + E n g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases h : n ≤ 1
    · simp only [E_small h]
    · rw [E_step (by omega), E_step (by omega) f, E_step (by omega) g, ← mix_add]
      apply mix_eq
      intro j lo lt
      exact ih _ (by omega) _ _

private lemma E_smul (n : ℕ) (c : ℝ) (f : List ℕ → ℝ) : E n (fun l ↦ c * f l) = c * E n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases h : n ≤ 1
    · simp only [E_small h]
    · rw [E_step (by omega), E_step (by omega) f, ← mix_smul]
      apply mix_eq
      intro j lo lt
      exact ih _ (by omega) _

private lemma E_aff (n : ℕ) (a b : ℝ) (f : List ℕ → ℝ) :
    E n (fun l ↦ a + b * f l) = a + b * E n f := by
  rw [E_add, E_const, E_smul]

private def acc (g : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] =>
    0
  | n, j :: l =>
    g n j + acc g (n - j) l

private lemma acc_bound {g h : ℕ → ℕ → ℝ} {N} (le : ∀ n ≤ N, ∀ j, 0 < j → j < n → g n j ≤
    h n j) {n} (hi : n ≤ N) (l : List ℕ) (v : Valid n l) : acc g n l ≤ acc h n l := by
  induction l generalizing n with
  | nil =>
    rfl
  | cons j l ih =>
    obtain ⟨lo, lt, p⟩ := v
    exact add_le_add (le _ hi _ lo lt) (ih (by omega) p)

private lemma acc_smul (g : ℕ → ℕ → ℝ) (a : ℝ) (n l) :
    acc (fun s j ↦ a * g s j) n l = a * acc g n l := by
  induction l generalizing n with
  | nil =>
    simp [acc]
  | cons j l ih =>
    simp [acc, ih, mul_add]

private lemma acc_mean {g : ℕ → ℕ → ℝ} {N} (zero : ∀ s, 2 ≤ s → s ≤ N → Mix s (g s) =
    0) {s} (hi : s ≤ N) : E s (acc g s) = 0 := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases small : s ≤ 1
    · rw [E, dite_eq_left small]
      rfl
    · rw [E_step (by omega), ← zero s (by omega) hi]
      apply mix_eq
      intro j lo lt
      change E (s - j) (fun l ↦ g s j + acc g (s - j) l) = _
      rw [E_add, E_const, ih (s - j) (by omega) (by omega), add_zero]

private lemma acc_var {g : ℕ → ℕ → ℝ} {N} (zero : ∀ s, 2 ≤ s → s ≤ N → Mix s (g s) =
    0) {s} (hi : s ≤ N) : E s (fun l ↦ (acc g s l) ^ 2) = E s (acc (fun n _ ↦ Mix n (fun j ↦
    (g n j) ^ 2)) s) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases small : s ≤ 1
    · rw [E, E, dite_eq_left small, dite_eq_left small]
      simp [acc]
    · rw [E_step (by omega), E_step (by omega)]
      have row (j) (lo : 1 ≤ j) (lt : j < s) :
          E (s - j) (fun l ↦ (acc g s (j :: l)) ^ 2) = (g s j) ^ 2 + E (s - j) (acc (fun n _ ↦
          Mix n (fun j ↦ (g n j) ^ 2)) (s - j)) := by
        have eq (l) : (acc g s (j :: l)) ^ 2 = (g s j) ^ 2 + (2 * g s j * acc g (s - j) l +
            (acc g (s - j) l) ^ 2) := by
          simp [acc]
          ring
        rw [E_eq (fun l _ ↦ eq l), E_add, E_const, E_add, E_smul, acc_mean zero (s :=
          s - j) (by omega), mul_zero, zero_add, ih (s - j) (by omega) (by omega)]
      rw [mix_eq row, mix_add]
      symm
      apply Eq.trans (mix_eq (g := fun j ↦ Mix s (fun j ↦ (g s j) ^ 2) + E (s - j) (acc (fun n _ ↦
          Mix n (fun j ↦ (g n j) ^ 2)) (s - j))) (fun j _ _ ↦ E_add _ _ _ |>.trans
          (by rw [E_const]))) _
      rw [mix_add, mix_const (by omega)]

private def stop (b : ℕ) (g : ℕ → ℕ → ℝ) (s j : ℕ) := if b < s then g s j else 0

private def cnt (b : ℕ) := acc (stop b (fun _ _ ↦ 1))

private def removed (b : ℕ) := acc (stop b (fun _ j ↦ (j : ℝ)))

private def center (b : ℕ) (f : ℕ → ℕ → ℝ) := stop b (fun s j ↦ f s j - Mix s (f s))

private def noise (b : ℕ) (f : ℕ → ℕ → ℝ) := acc (center b f)

private def comp (b : ℕ) (f : ℕ → ℕ → ℝ) := acc (stop b (fun s _ ↦ Mix s (f s)))

private lemma split_acc (b) (f : ℕ → ℕ → ℝ) (s l) :
    acc (stop b f) s l = noise b f s l + comp b f s l := by
  induction l generalizing s with
  | nil =>
    simp [noise, comp, acc]
  | cons j l ih =>
    change stop b f s j + acc (stop b f) (s - j) l = center b f s j + noise b f (s - j) l +
        (stop b (fun t _ ↦ Mix t (f t)) s j + comp b f (s - j) l)
    rw [ih]
    unfold center stop
    split_ifs <;> ring

private lemma mix_sub (s) (f g : ℕ → ℝ) : Mix s (fun j ↦ f j - g j) = Mix s f - Mix s g := by
  simp [Mix, mul_sub, sum_sub_distrib]

private lemma center0 {s} (sz : 2 ≤ s) (b) (f : ℕ → ℕ → ℝ) : Mix s (center b f s) = 0 := by
  by_cases h : b < s
  · change Mix s (fun j ↦ if b < s then f s j - Mix s (f s) else 0) = 0
    simp only [h, ite_true, mix_sub, mix_const sz, sub_self]
  · change Mix s (fun j ↦ if b < s then f s j - Mix s (f s) else 0) = 0
    simp only [h, ite_false, mix_const sz]

private lemma centered2 {s} (sz : 2 ≤ s) (f : ℕ → ℝ) :
    Mix s (fun j ↦ (f j - Mix s f) ^ 2) ≤ Mix s (fun j ↦ (f j) ^ 2) := by
  let m := Mix s f
  have row (j) : (f j - m) ^ 2 = (f j) ^ 2 - 2 * m * f j + m ^ 2 := by
    ring
  change Mix s (fun j ↦ (f j - m) ^ 2) ≤ _
  simp_rw [row]
  rw [mix_add, mix_sub, mix_smul, mix_const sz]
  change _ - 2 * m * m + m ^ 2 ≤ _
  nlinarith [sq_nonneg m]

-- Orthogonality follows from zero conditional mean by finite recursion.
private lemma variance_bound {N b : ℕ} {A : ℝ} (f : ℕ → ℕ → ℝ) (bounds : ∀ s, 2 ≤ s → s ≤ N →
    b < s → Mix s (fun j ↦ (f s j) ^ 2) ≤ A) : E N (fun l ↦ (noise b f N l) ^ 2) ≤ A *
    E N (cnt b N) := by
  rw [← E_smul]
  change E N (fun l ↦ (acc (center b f) N l) ^ 2) ≤ _
  rw [acc_var (N := N) (fun s sz _ ↦ center0 sz b f) le_rfl]
  apply E_mono
  intro l hl
  unfold cnt
  rw [← acc_smul (stop b (fun _ _ ↦ 1))]
  apply acc_bound (N := N) _ le_rfl l hl
  intro s hi j lo lt
  have sz : 2 ≤ s := by
    omega
  by_cases h : b < s
  · simp only [center, stop, h, ite_true, mul_one]
    exact (centered2 sz _).trans (bounds s sz hi h)
  · simp [center, stop, h, mix_const sz]

private lemma stopped_zero {b n} (lo : n ≤ b) (f : ℕ → ℕ → ℝ) (l : List ℕ) :
    acc (stop b f) n l = 0 := by
  induction l generalizing n with
  | nil =>
    rfl
  | cons j l ih =>
    simp [acc, stop, not_lt.mpr lo, ih (show n - j ≤ b by omega)]

private lemma amount {b n} (b1 : 1 ≤ b) (l : List ℕ) (v : Valid n l) :
    removed b n l ≤ n ∧ (n : ℝ) ≤ removed b n l + b := by
  induction l generalizing n with
  | nil =>
    change n ≤ 1 at v
    change (0 : ℝ) ≤ n ∧ (n : ℝ) ≤ 0 + b
    exact ⟨Nat.cast_nonneg _, by simpa using (show (n : ℝ) ≤ b by exact_mod_cast (show n ≤
        b by omega))⟩
  | cons j l ih =>
    obtain ⟨lo, lt, h⟩ := v
    by_cases small : n ≤ b
    · unfold removed
      rw [stopped_zero small, zero_add]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast small⟩
    · obtain ⟨a, c⟩ := ih h
      rw [Nat.cast_sub lt.le] at a c
      change stop b _ n j + removed b (n - j) l ≤ _ ∧ _ ≤ (stop b _ n j + removed b (n - j) l) + _
      simp only [stop, ite_eq_left (Nat.lt_of_not_ge small)]
      constructor <;> linarith

private def stat (w : ℕ → ℝ) (l : List ℕ) := (l.map w).sum

private lemma stat_bounds {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) {n} (l : List ℕ)
    (v : Valid n l) : 0 ≤ stat w l ∧ stat w l ≤ n := by
  induction l generalizing n with
  | nil =>
    simp [stat]
  | cons j l ih =>
    obtain ⟨lo, lt, h⟩ := v
    obtain ⟨a, b⟩ := ih h
    rw [Nat.cast_sub lt.le] at b
    change 0 ≤ w j + stat w l ∧ w j + stat w l ≤ _
    exact ⟨add_nonneg (hw _).1 a, by linarith [(hw j).2, show (1 : ℝ) ≤ j by exact_mod_cast lo]⟩

private lemma remainder {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) {b n} (l : List ℕ)
    (v : Valid n l) : 0 ≤ stat w l - acc (stop b (fun _ j ↦ w j)) n l ∧ stat w l - acc
    (stop b (fun _ j ↦ w j)) n l ≤ b := by
  by_cases small : n ≤ b
  · rw [stopped_zero small, sub_zero]
    exact ⟨(stat_bounds hw l v).1, (stat_bounds hw l v).2.trans (by exact_mod_cast small)⟩
  induction l generalizing n with
  | nil =>
    simp [stat, acc]
  | cons j l ih =>
    obtain ⟨lo, lt, h⟩ := v
    change 0 ≤ (w j + stat w l) - (stop b _ n j + acc _ (n - j) l) ∧ (w j +
        stat w l) - (stop b _ n j + acc _ (n - j) l) ≤ (b : ℝ)
    simp only [stop, ite_eq_left (Nat.lt_of_not_ge small), add_sub_add_left_eq_sub]
    by_cases e : n - j ≤ b
    · rw [stopped_zero e, sub_zero]
      exact ⟨(stat_bounds hw _ h).1, (stat_bounds hw _ h).2.trans (by exact_mod_cast e)⟩
    · exact ih h e

private lemma count_drift {b N} {L : ℝ} (good : ∀ s, b < s → s ≤ N → L / 2 ≤
    mu s) (l) (h : Valid N l) : L / 2 * cnt b N l ≤ comp b (fun _ j ↦ (j : ℝ)) N l := by
  unfold cnt comp
  rw [← acc_smul]
  apply acc_bound (N := N) _ le_rfl l h
  intro s hi j lo lt
  by_cases b0 : b < s
  · simpa only [stop, ite_eq_left b0, mul_one, mu] using good s b0 hi
  · simp [stop, b0]

private lemma expected_cuts {b N} (b1 : 1 ≤ b) {L : ℝ} (lp : 0 < L) (good : ∀ s, b < s → s ≤ N → L /
    2 ≤ mu s) : E N (cnt b N) ≤ 2 * N / L := by
  let f (_ j : ℕ) : ℝ := j
  have zero := acc_mean (g := center b f) (N := N) (fun s sz _ ↦ center0 sz b f) (s := N) le_rfl
  have bd : E N (fun l ↦ L / 2 * cnt b N l + noise b f N l) ≤ (N : ℝ) := by
    apply le_trans (E_mono (g := fun _ ↦ (N : ℝ)) _) (E_const N _).le
    intro l h
    have a := count_drift good l h
    have d := split_acc b f N l
    change removed b N l = _ at d
    change _ ≤ comp b f N l at a
    linarith [(amount b1 l h).1]
  rw [E_add, E_smul, show E N (noise b f N) = 0 from zero, add_zero] at bd
  apply (le_div_iff₀ lp).mpr
  linarith

private lemma signal {b} (L c : ℝ) (w : ℕ → ℝ) (n l) :
    acc (stop b (fun _ j ↦ L * w j - c * j)) n l = L * acc (stop b (fun _ j ↦ w j)) n l - c *
    removed b n l := by
  induction l generalizing n with
  | nil =>
    simp [acc, removed]
  | cons j l ih =>
    change stop b _ n j + acc _ (n - j) l = L * (stop b _ n j + acc _ (n - j) l) - c *
        (stop b _ n j + removed b (n - j) l)
    rw [ih]
    simp only [stop]
    split_ifs <;> ring

private lemma comp_bound {b N} {d : ℝ} {g : ℕ → ℕ → ℝ} (bd : ∀ s, b < s → s ≤ N → |Mix s (g s)| ≤
    d) (l) (v : Valid N l) : |comp b g N l| ≤ d * cnt b N l := by
  have two {s} (hi : s ≤ N) (l) (v : Valid s l) :
      -d * cnt b s l ≤ comp b g s l ∧ comp b g s l ≤ d * cnt b s l := by
    unfold cnt comp
    rw [← acc_smul, ← acc_smul]
    constructor <;> apply acc_bound (N := N) _ hi l v <;> intro s hi j lo lt <;> by_cases h :
        b < s <;> simp only [stop, h, ite_true, ite_false, mul_one, mul_zero] <;>
        first | exact (abs_le.mp (bd s h hi)).1 | exact (abs_le.mp (bd s h hi)).2 | rfl
  obtain ⟨a, b⟩ := two le_rfl l v
  apply abs_le.mpr
  exact ⟨by linarith, b⟩

private def risk (N : ℕ) (L c : ℝ) (w : ℕ → ℝ) := E N (fun l ↦ (L * stat w l / (N : ℝ) - c) ^ 2)

private lemma risk_nonneg (N L c w) : 0 ≤ risk N L c w := by
  rw [← E_const N 0]
  exact E_mono (fun _ _ ↦ sq_nonneg _)

-- Two compensated sums are needed: the removed population controls the stopping
-- time, and the chosen reward controls the error in the statistic itself.
private lemma risk_bound {N b : ℕ} {L c d : ℝ} (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (hc : 0 ≤
    c ∧ c ≤ 1) (n0 : 0 < N) (b1 : 1 ≤ b) (lp : 0 < L) (d0 : 0 ≤ d) (dl : d ≤ L) (good :
    ∀ s, b < s → s ≤ N → L / 2 ≤ mu s) (near :
    ∀ s, b < s → s ≤ N → |L * Mix s w - c * mu s| ≤ d) : risk N L c w ≤ (12 * L / N + 36 / L) + 3 *
    (2 * d / L + (L + 1) * b / N) ^ 2 := by
  let f (_ j : ℕ) : ℝ := j
  let g (_ j : ℕ) := L * w j - c * j
  let Y := noise b f N
  let X := noise b g N
  let A := cnt b N
  let e := (2 * d / L) * (N : ℝ) + (L + 1) * b
  have np : 0 < (N : ℝ) := Nat.cast_pos.mpr n0
  have av := expected_cuts (N := N) b1 lp good
  have y2 : E N (fun l ↦ (Y l) ^ 2) ≤ (N : ℝ) * E N A :=
      variance_bound f (fun s sz hi _ ↦ (second sz).trans (by exact_mod_cast hi))
  have one {s : ℕ} (sz : 2 ≤ s) (hi : s ≤ N) : Mix s (fun j ↦ (g s j) ^ 2) ≤ 2 * L ^ 2 + 2 * N := by
    have bd (j : ℕ) : (g s j) ^ 2 ≤ 2 * L ^ 2 + 2 * (j : ℝ) ^ 2 := by
      unfold g
      have a := hw j
      have lj := mul_nonneg lp.le a.1
      have ll := mul_le_of_le_one_right lp.le a.2
      have cj := mul_nonneg hc.1 (Nat.cast_nonneg j)
      have cl := mul_le_of_le_one_left (Nat.cast_nonneg j) hc.2
      nlinarith only [sq_le_sq' (by linarith : -L ≤ L * w j) ll,
        sq_le_sq' (by linarith : -(j : ℝ) ≤ c * j) cl, mul_nonneg lj cj,
        sq_nonneg L, sq_nonneg (j : ℝ)]
    have h := mix_mono (n := s) (fun j _ _ ↦ bd j)
    rw [mix_add, mix_const sz, mix_smul] at h
    linarith [second sz, show (s : ℝ) ≤ N by exact_mod_cast hi]
  have x2 : E N (fun l ↦ (X l) ^ 2) ≤ (2 * L ^ 2 + 2 * N) * E N A :=
      variance_bound g (fun _ sz hi _ ↦ one sz hi)
  have pp : 0 ≤ e := by
    unfold e
    positivity
  have path (l : List ℕ) (v : Valid N l) :
      (L * stat w l - c * (N : ℝ)) ^ 2 ≤ 3 * (X l) ^ 2 + 12 * (Y l) ^ 2 + 3 * e ^ 2 := by
    have a := count_drift good l v
    have y := split_acc b f N l
    change removed b N l = Y l + comp b f N l at y
    change L / 2 * A l ≤ comp b f N l at a
    obtain ⟨dlow, dhi⟩ := amount b1 l v
    have amt : L * (A l) ≤ 2 * ((N : ℝ)+|Y l|) := by
      linarith only [a, y, dlow, neg_abs_le (Y l)]
    have a2 : d * A l ≤ (2 * d / L) * (N : ℝ) + 2*|Y l| := by
      have bd := mul_le_mul_of_nonneg_left amt (div_nonneg d0 lp.le)
      have r : d / L ≤ 1 := (div_le_one lp).mpr dl
      have rt := mul_le_mul_of_nonneg_right r (abs_nonneg (Y l))
      field_simp at bd rt ⊢
      nlinarith only [bd, rt, mul_nonneg (abs_nonneg (Y l)) (sub_nonneg.mpr dl)]
    have mid := comp_bound (b := b) (g := g) (d := d) (N := N) (fun s hs hn ↦
        by change |Mix s (fun j ↦ L * w j - c * j)| ≤ d; rw [mix_sub, mix_smul,
        mix_smul]; exact near s hs hn) l v
    have xc := split_acc b g N l
    have sig := signal (b := b) L c w N l
    change acc (stop b g) N l = _ at sig
    rw [xc] at sig
    change X l + comp b g N l = _ at sig
    have rem := remainder (b := b) hw l v
    have lr := mul_le_mul_of_nonneg_left rem.2 lp.le
    have l0 := mul_nonneg lp.le rem.1
    have c0 := mul_nonneg hc.1 (sub_nonneg.mpr dlow)
    have cr : c * ((N : ℝ) - removed b N l) ≤ b :=
        (mul_le_of_le_one_left (sub_nonneg.mpr dlow) hc.2).trans (by linarith)
    have err : |L * stat w l - c * N| ≤ |X l|+2*|Y l|+e := by
      apply abs_le.mpr
      dsimp only [e]
      obtain ⟨m1, m2⟩ := abs_le.mp mid
      constructor <;> nlinarith only [sig, a2, m1, m2, lr, l0, c0, cr, le_abs_self (X l),
          neg_abs_le (X l), show 0 ≤ L * b by positivity, show (0 : ℝ) ≤ b by positivity]
    have sq := sq_le_sq' (le_trans (neg_le_neg err) (neg_abs_le _)) ((le_abs_self _).trans err)
    nlinarith only [sq, sq_nonneg (|X l|-2*|Y l|), sq_nonneg (|X l|-e), sq_nonneg (2*|Y l|-e),
        sq_abs (X l), sq_abs (Y l)]
  have bd := E_mono (n := N) path
  rw [E_add, E_add, E_smul, E_smul, E_const] at bd
  have h1 := mul_le_mul_of_nonneg_left av (show 0 ≤ (2 * L ^ 2 + 2 * N : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left av np.le
  have r : risk N L c w = E N (fun l ↦ (L * stat w l - c * N) ^ 2) / (N : ℝ) ^ 2 := by
    unfold risk
    rw [div_eq_inv_mul, ← E_smul]
    apply E_eq
    intro l _
    field_simp
  rw [r]
  apply (div_le_iff₀ (sq_pos_of_pos np)).mpr
  have pre : E N (fun l ↦ (L * stat w l - c * N) ^ 2) ≤ (3 * (2 * L ^ 2 + 2 * N) + 12 * N) * (2 *
      N / L) + 3 * e ^ 2 := by
    linarith only [bd, x2, y2, h1, h2]
  apply pre.trans_eq
  unfold e
  field_simp
  ring

private def L (n : ℕ) := Real.log n

private def B (n : ℕ) := ⌊(n : ℝ) / (L n) ^ 2⌋₊

private def delta (n : ℕ) := 2 * Real.log (L n) + 2

private lemma log_top : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma logpow (j : ℕ) : Tendsto (fun n : ℕ ↦ (L n) ^ j / n) atTop (𝓝 0) := by
  simpa [L, Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma delta_small : Tendsto (fun n ↦ delta n / L n) atTop (𝓝 0) := by
  have z := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp log_top
  have i := tendsto_inv_atTop_zero.comp log_top
  have h := (z.const_mul 2).add (i.const_mul 2)
  norm_num at h
  apply h.congr'
  filter_upwards with n
  dsimp [delta]
  ring

private lemma cutoff_large : ∀ᶠ n : ℕ in atTop, 1 ≤ L n ∧ L n ≤ (B n : ℝ) ∧ 0 ≤ delta n ∧ delta n ≤
    L n / 2 ∧ 0 < n := by
  filter_upwards [log_top.eventually_ge_atTop 1, (logpow 3).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 2), delta_small.eventually_lt_const (by norm_num : (0 : ℝ) < 1 /
      2), eventually_gt_atTop 0] with n ln cube small pos
  have lpos : 0 < L n := by
    linarith
  have c := (div_lt_iff₀ (Nat.cast_pos.mpr pos)).mp cube
  have twice : 2 * L n ≤ (n : ℝ) / (L n) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos lpos)).mpr (by nlinarith only [c])
  have fl := Nat.lt_floor_add_one ((n : ℝ) / (L n) ^ 2)
  change _ < (B n : ℝ) + 1 at fl
  exact ⟨ln, by linarith, by unfold delta; linarith [Real.log_nonneg ln],
      by linarith [(div_lt_iff₀ lpos).mp small], pos⟩

private lemma small_tail : Tendsto (fun n ↦ (L n + 1) * (B n : ℝ) / n) atTop (𝓝 0) := by
  have iv := tendsto_inv_atTop_zero.comp log_top
  have z := iv.add (iv.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0), add_zero] at z
  apply squeeze_zero' _ _ z
  · filter_upwards [cutoff_large] with n h
    apply div_nonneg (mul_nonneg (by linarith [h.1]) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · filter_upwards [cutoff_large] with n h
    have pos : 0 < L n := by
      linarith [h.1]
    have bound : (B n : ℝ) ≤ (n : ℝ) / (L n) ^ 2 := Nat.floor_le (by positivity)
    change _ ≤ (L n)⁻¹ + ((L n)⁻¹) ^ 2
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤
        L n + 1)) (Nat.cast_nonneg n)) _
    field_simp [Nat.cast_ne_zero.mpr h.2.2.2.2.ne', pos.ne']
    rfl

private lemma local_drift {n s : ℕ} (ln : 1 ≤ L n) (n0 : 0 < n) (dl : delta n ≤ L n /
    2) (hb : B n < s) (hi : s ≤ n) (sz : 2 ≤ s) : L n / 2 ≤ mu s ∧ |L n - mu s| ≤ delta n - 1 := by
  have pos : 0 < L n := by
    linarith
  have a : (n : ℝ) / (L n) ^ 2 < (s : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hb)
  have le := Real.log_le_log (div_pos (Nat.cast_pos.mpr n0) (sq_pos_of_pos pos)) a.le
  rw [Real.log_div (Nat.cast_ne_zero.mpr n0.ne') (pow_ne_zero _ pos.ne'), Real.log_pow] at le
  change L n-↑(2 : ℕ) * Real.log (L n) ≤ Real.log (s : ℝ) at le
  norm_num only [Nat.cast_ofNat] at le
  have u : Real.log s ≤ L n := Real.log_le_log (by exact_mod_cast (show 0 < s by omega))
      (by exact_mod_cast hi)
  obtain ⟨lo, up⟩ := drift_bounds sz
  unfold delta at dl ⊢
  have logpos := Real.log_nonneg ln
  constructor
  · linarith
  · apply abs_le.mpr
    constructor <;> linarith

private lemma limit_reward (w : ℕ → ℝ) {c : ℝ} (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (hc : 0 ≤ c ∧ c ≤
    1) (rates : ∀ᶠ n : ℕ in atTop, ∀ s, B n < s → s ≤ n → |Mix s w - c| ≤ 1 /
    (s - 1 : ℝ)) : Tendsto (fun n ↦ risk n (L n) c w) atTop (𝓝 0) := by
  have l : Tendsto (fun n : ℕ ↦ L n / n) atTop (𝓝 0) := by
    simpa only [pow_one] using logpow 1
  have inv := tendsto_inv_atTop_zero.comp log_top
  have z := ((l.const_mul 12).add (inv.const_mul 36)).add
      ((((delta_small.const_mul 2).add small_tail).pow 2).const_mul 3)
  norm_num at z
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ risk_nonneg ..)) _ z
  filter_upwards [cutoff_large, rates] with n ⟨ln, lb, d0, dl, np⟩ rat
  have b1 : 1 ≤ B n := by
    exact_mod_cast ln.trans lb
  have lp : 0 < L n := by
    linarith
  refine (risk_bound w hw hc np b1 lp d0 (by linarith) (fun s hb hi ↦ (local_drift ln np dl hb hi
      (by omega)).1) ?_).trans_eq ?_
  · intro s hb hi
    have s1 : (1 : ℝ) < s := by
      exact_mod_cast (show 1 < s by omega)
    have lden : L n ≤ (s : ℝ) - 1 := by
      have h : (B n : ℝ) + 1 ≤ s := by
        exact_mod_cast Nat.succ_le_of_lt hb
      linarith
    have w0 := mul_le_mul_of_nonneg_left (rat s hb hi) lp.le
    have w1 : L n * (1 / ((s : ℝ) - 1)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one (by linarith)).mpr lden
    have dr := (local_drift ln np dl hb hi (by omega)).2
    rw [show L n * Mix s w - c * mu s = L n * (Mix s w - c) + c * (L n - mu s) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg lp.le, abs_of_nonneg hc.1]
    have co := mul_le_of_le_one_left (abs_nonneg (L n - mu s)) hc.2
    linarith
  · ring

private lemma atom_mix {j s : ℕ} (lo : 0 < j) (lt : j < s) :
    Mix s (fun k ↦ if k = j then 1 else 0) = prob s j := by
  let x : Fin (s - 1) := ⟨j - 1, by omega⟩
  have test (i : Fin (s - 1)) : i.val + 1 = j ↔ i = x := by
    change _ ↔ i = ⟨j - 1, _⟩
    rw [Fin.ext_iff]
    dsimp
    omega
  unfold Mix
  simp_rw [test]
  rw [sum_eq_single x]
  · simp [x, show j - 1 + 1 = j by omega]
  · intro i _ h
    simp [h]
  · simp

private def freq (j : ℕ) : ℝ := 1 / ((j : ℝ) * (j + 1))

private lemma freq_bounds {j} (j1 : 1 ≤ j) : 0 ≤ freq j ∧ freq j ≤ 1 := by
  have h : (1 : ℝ) ≤ j := by
    exact_mod_cast j1
  unfold freq
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    nlinarith

private lemma indicator_limit {j} (j1 : 1 ≤ j) :
    Tendsto (fun n ↦ risk n (L n) (freq j) (fun k ↦ if k = j then 1 else 0)) atTop (𝓝 0) := by
  apply limit_reward _ (fun k ↦ by split_ifs <;> norm_num) (freq_bounds j1)
  filter_upwards [cutoff_large, log_top.eventually_ge_atTop (j : ℝ)] with n ⟨ln, lb, _, _, _⟩ h
  intro s hs _
  have lt : j < s := by
    have b : j ≤ B n := by
      exact_mod_cast h.trans lb
    omega
  have z : (1 : ℝ) < s := by
    exact_mod_cast (show 1 < s by omega)
  rw [atom_mix j1 lt]
  have e : prob s j - freq j = freq j / (s - 1 : ℝ) := by
    unfold prob freq
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    field_simp
    ring
  rw [e, abs_of_nonneg (div_nonneg (freq_bounds j1).1 (by linarith))]
  exact div_le_div_of_nonneg_right (freq_bounds j1).2 (by linarith)

private def parentsBelow (s D : Finset ℕ) := s.filter (fun q ↦ q < low D)

private lemma specTag {s D : Finset ℕ} (sub : D ⊆ s) (ne : D.Nonempty) (q : parentsBelow s D) :
    insert q.val D ∈ Tags s := by
  obtain ⟨qs, lt⟩ := mem_filter.mp q.2
  have no : q.val ∉ D := fun h ↦ (not_le_of_gt lt) (low_le h)
  exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset qs sub),
      by rw [card_insert_of_notMem no]; have := card_pos.mpr ne; omega⟩

private lemma specOff {s D : Finset ℕ} (q : parentsBelow s D) : off (insert q.val D) = D := by
  have lt := (mem_filter.mp q.2).2
  have no : q.val ∉ D := fun h ↦ (not_le_of_gt lt) (low_le h)
  have loweq : low (insert q.val D) = q.val := by
    apply le_antisymm (low_le (mem_insert_self ..))
    have e := low_mem (show (insert q.val D).Nonempty from ⟨_, mem_insert_self ..⟩)
    rcases mem_insert.mp e with h | h
    · exact h.ge
    · exact lt.le.trans (low_le h)
  rw [off, loweq, erase_insert no]

private def chooseParent {s D : Finset ℕ} (z : {z : Draw s // branch z.1 z.2.val = D}) :
    parentsBelow s D := by
  have q := low_tag z.val
  have a := child_tag z.val
  rw [off_tag, z.2] at a
  obtain ⟨lt, _, _, _, _⟩ := tag_data z.val
  exact ⟨parent z.1.1 z.1.2.val, mem_filter.mpr ⟨par_mem _ (mem_filter.mp z.1.2.2).1, a.symm ▸ lt⟩⟩

private def fixedSplit {s D : Finset ℕ} :
    {z : Draw s // branch z.1 z.2.val = D} ≃ (q : ↥(parentsBelow s D)) × {z : Draw s //
    tag z.1 z.2.val = insert q.val D} where
  toFun z := ⟨chooseParent z, z.val, by
    change insert (parent _ _) _ = insert (parent _ _) D
    rw [z.2]⟩
  invFun z := ⟨z.2.val, by have e := (off_tag z.2.val).symm; rw [z.2.2, specOff] at e; exact e⟩
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨q, ⟨v, h⟩⟩ := z
    have offeq : branch v.1 v.2.val = D := by
      rw [← off_tag, h, specOff]
    have eq : chooseParent ⟨v, offeq⟩ = q := by
      apply Subtype.ext
      change parent v.1 v.2.val = q.val
      rw [← low_tag, h]
      apply le_antisymm (low_le (mem_insert_self ..))
      have e := low_mem (show (insert q.val D).Nonempty from ⟨_, mem_insert_self ..⟩)
      rcases mem_insert.mp e with e | e
      · exact e.ge
      · exact (mem_filter.mp q.2).2.le.trans (low_le e)
    apply Sigma.ext eq
    apply (Subtype.heq_iff_coe_eq ?_).mpr
    · rfl
    · intro x
      change (tag _ _ = insert (chooseParent ⟨v, offeq⟩).val D) ↔ (tag _ _ = insert q.val D)
      rw [eq]

/-- **Allowable attachment labels.** The discarded set attaches by its smallest
label, whose parent was an older vertex in the retained part.

Source: derived from recursive attachment in Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public def attachmentLabels (s D : Finset ℕ) := parentsBelow s D

/-- **Cuttable edges.** Index an edge by its child; only non-root labels have an edge.

Source: derived for the [§20.2 tree](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified) of
Frieze–Karoński. -/
public def children (s : Finset ℕ) := vertices s

/-- **Coordinates given the detached label set.** Remember the attachment parent and
the two increasing trees, with the old edge replaced by a root loop in the discarded
tree. Conditional independence and uniformity apply only to a possible detached set:
there must be a retained label older than its least label. Otherwise both sides of the
bijection are empty, and there is no conditional law. For a possible set the product
also gives uniform component trees after fixing any eligible parent.

Source: the splitting law is derived here. Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified) supplies the tree model. -/
public def splitCoordinates {s D : Finset ℕ} (sub : D ⊆ s) (ne : D.Nonempty) :
    {z : Tree s × ↥(children s) // branch z.1 z.2.val = D} ≃ ↥(attachmentLabels s D) ×
    (Tree (s \ D) × Tree D) := by
  let F (b : Finset ℕ) := Tree (s \ b) × Tree b
  let e (q : parentsBelow s D) := (cutEq (specTag sub ne q)).trans (Equiv.cast (congrArg F
      (specOff q)))
  exact (fixedSplit (s := s) (D := D)).trans ((Equiv.sigmaCongrRight e).trans
      (Equiv.sigmaEquivProd _ _))

private lemma stat_one (l : List ℕ) : stat (fun _ ↦ 1) l = (l.length : ℝ) := by
  induction l with
  | nil =>
    simp [stat]
  | cons j l ih =>
    change 1 + stat _ l = _
    rw [ih, List.length_cons, Nat.cast_succ]
    ring

private lemma stat_atom (j) (l : List ℕ) :
    stat (fun k ↦ if k = j then 1 else 0) l = (l.count j : ℝ) := by
  induction l with
  | nil =>
    simp [stat]
  | cons k l ih =>
    change (if k = j then 1 else 0) + stat _ l = _
    rw [ih, List.count_cons]
    by_cases eq : k = j <;> simp [eq, add_comm]

private lemma one_limit : Tendsto (fun n ↦ risk n (L n) 1 (fun _ ↦ 1)) atTop (𝓝 0) := by
  apply limit_reward _ (by norm_num) (by norm_num)
  filter_upwards [cutoff_large] with n h
  intro s hb _
  have b : (1 : ℝ) ≤ B n := h.1.trans h.2.1
  have b1 : 1 ≤ B n := by
    exact_mod_cast b
  have lo : 2 ≤ s := by
    omega
  rw [mix_norm lo, sub_self, abs_zero]
  have hp : (1 : ℝ) < s := by
    exact_mod_cast (show 1 < s by omega)
  positivity

/-- **Root-size transition for any future statistic.** A cut removes $j$ vertices
with mass $s/((s-1)j(j+1))$, for $1\le j < s$. Conditional on that step the
continuation is a fresh recursive tree on $s-j$ labels, not an unrestricted iid decrement.

Source: derived here for Frieze–Karoński [§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified);
§20.5 discusses the cutting literature. -/
public theorem cut_recursion (s : Finset ℕ) (sz : 2 ≤ s.card) (F : List ℕ → ℝ) :
    law s F = ∑ i : Fin (s.card - 1),
      let j := i.val + 1
      (s.card : ℝ) / (((s.card - 1 : ℕ) : ℝ) * (j : ℝ) * (j + 1 : ℝ)) *
        law (range (s.card - j)) (fun l ↦ F (j :: l)) := by
  rw [fresh_law, E_step sz]
  unfold Mix
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [fresh_law, card_range]
  rfl

/-- **First detached size.** This is the law of an actual uniform edge in a
uniform recursive tree, before any averaging over a later cut sequence.

Source: derived here for Frieze–Karoński's
[§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public theorem first_drop (s : Finset ℕ) {j : ℕ} (lo : 1 ≤ j) (hi : j < s.card) :
    law s (fun l ↦ if l.head? = some j then 1 else 0) =
      (s.card : ℝ) / (((s.card - 1 : ℕ) : ℝ) * (j : ℝ) * (j + 1 : ℝ)) := by
  rw [fresh_law, E_step (by omega)]
  apply Eq.trans _ (atom_mix lo hi)
  apply mix_eq
  intro k _ _
  change E (s.card - k) (fun _ ↦ if some k = some j then 1 else 0) = _
  rw [E_const]
  simp

/-- **Mean-square isolation count.** In a recursive tree on $n$ vertices, the
number of executed cuts divided by $n/\log n$ tends to one in mean square. The
root loop is never cut and skipped edges in discarded components are not counted.

Source: derived here for the
[§20.2 recursive tree](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified)
of Frieze–Karoński; see the cutting discussion in §20.5. -/
public theorem isolation_mean_square :
    Tendsto (fun n : ℕ ↦ law (range n) (fun l ↦ (Real.log n * l.length / n - 1) ^ 2)) atTop
    (𝓝 0) := by
  simpa only [fresh_law, card_range, risk, stat_one, L] using one_limit

/-- **Fixed positive decrement counts in mean square.** For fixed `j ≥ 1`, executed cuts that
remove $j$ vertices give the proportion $1/(j(j+1))$ on the same $n/\log n$ scale.

Source: derived here for Frieze–Karoński's
[§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public theorem size_mean_square {j : ℕ} (j1 : 1 ≤ j) :
    Tendsto (fun n : ℕ ↦ law (range n) (fun l ↦
      (Real.log n * l.count j / n - 1 / ((j : ℝ) * (j + 1))) ^ 2)) atTop (𝓝 0) := by
  simpa only [fresh_law, card_range, risk, stat_atom, L, freq] using indicator_limit j1

private lemma fraction_sq (n j : ℕ) :
    E n (fun l ↦ ((l.count j : ℝ) / l.length - freq j) ^ 2) ≤ 2 * risk n (L n) (freq j) (fun k ↦
    if k = j then 1 else 0) + 2 * risk n (L n) 1 (fun _ ↦ 1) := by
  unfold risk
  simp_rw [stat_atom, stat_one]
  rw [← E_smul, ← E_smul, ← E_add]
  apply E_mono
  intro l _
  let r := (l.count j : ℝ) / l.length
  let x := L n * l.length / n
  let y := L n * l.count j / n
  have eq : r * x = y := by
    by_cases z : l.length = 0
    · have h := List.length_eq_zero_iff.mp z
      subst l
      simp [r, x, y]
    · dsimp [r, x, y]
      field_simp [Nat.cast_ne_zero.mpr z]
  have r0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have r1 : r ≤ 1 := by
    by_cases z : l.length = 0
    · simp [r, z]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z))).mpr
          (by exact_mod_cast List.count_le_length ..)
  change (r - freq j) ^ 2 ≤ 2 * (y - freq j) ^ 2 + 2 * (x - 1) ^ 2
  have a := sq_le_sq' (by linarith : -(1 : ℝ) ≤ r) r1
  have b := mul_le_mul_of_nonneg_right a (sq_nonneg (1 - x))
  rw [← eq]
  nlinarith only [sq_nonneg (r * (1 - x) - (r * x - freq j)), b]

/-- **Empirical decrement frequencies.** For fixed `j ≥ 1`, among the executed cuts the fraction
removing $j$ vertices converges to $1/(j(j+1))$ in mean square (hence in probability).
The conclusion does not identify the finite decrements as iid.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public theorem empirical_mean_square {j : ℕ} (j1 : 1 ≤ j) :
    Tendsto (fun n : ℕ ↦ law (range n) (fun l ↦
      ((l.count j : ℝ) / l.length - 1 / ((j : ℝ) * (j + 1))) ^ 2)) atTop (𝓝 0) := by
  have z := ((indicator_limit j1).const_mul 2).add (one_limit.const_mul 2)
  norm_num at z
  apply squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) z
  · rw [fresh_law, card_range, ← E_const n 0]
    apply E_mono
    intro l _
    positivity
  · rw [fresh_law, card_range]
    exact fraction_sq n j

/-- **Label-preserving restriction.** Retain the old parent whenever admissible on
the new labels, otherwise use their root. On the retained and detached components
of an actual cut, only the cut edge changes its parent.

Source: derived here from the
[§20.2 recursive tree](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified)
of Frieze–Karoński. -/
public def restrictTree {s} (t : Tree s) (b : Finset ℕ) : Tree b := part t b

private lemma transportParts {s : Finset ℕ} (t : Tree s) {A B : Finset ℕ} (e : A = B) :
    Equiv.cast (congrArg (fun d ↦ Tree (s \ d) × Tree d) e) (part t (s \ A), part t A) =
    (part t (s \ B), part t B) := by
  subst B
  rfl

/-- **Reading the split coordinates.** The first coordinate is the actual former
parent of the cut child, and the two trees are restrictions of the sampled tree.
Thus the product law concerns the sampled components, not two abstract trees of
the right sizes.

Source: derived for Frieze–Karoński [§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified). -/
public theorem split_values {s D : Finset ℕ} (sub : D ⊆ s) (ne : D.Nonempty)
    (z : {z : Tree s × ↥(children s) // branch z.1 z.2.val = D}) :
    (splitCoordinates sub ne z).1.val = parent z.1.1 z.1.2.val ∧ (splitCoordinates sub ne z).2 =
    (restrictTree z.1.1 (s \ D), restrictTree z.1.1 D) :=
    ⟨rfl, transportParts z.1.1 (specOff (chooseParent z))⟩

/-- **Graph after removing a parent edge.** Vertices are the occupied labels. Suppress the
chosen label's outgoing arc and forget orientation. At the root, or at an absent label,
no edge of the simple graph is removed.

Source: this cut graph is derived for the
[§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified)
of Frieze–Karoński. -/
@[expose] public def cutGraph {s} (t : Tree s) (a : ℕ) :=
    SimpleGraph.fromRel (fun x y : s ↦ x.val ≠ a ∧ parent t x = y.val)

private lemma reach_root {s} (t : Tree s) (x : ℕ) (hx : x ∈ s) : ∃ i :
    ℕ, (parent t)^[i] x = low s := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases e : x = low s
    · exact ⟨0, e⟩
    · have lt := lt_of_le_of_ne (low_le hx) (Ne.symm e)
      have step := par_lt t hx ⟨low s, low_mem ⟨x, hx⟩, lt⟩
      obtain ⟨i, hit⟩ := ih _ step (par_mem t hx)
      exact ⟨i + 1, (iterate_succ_apply ..).trans hit⟩

/-- **Root component after the cut.** A vertex survives exactly when the path of
parents from it never reaches the chosen child. The other side reaches the child
in the cut graph, so no other retained edges can join the two sides.

Source: derived here for Frieze–Karoński's
[§20.2 tree](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public theorem cut_components {s : Finset ℕ} (t : Tree s) (a : children s) (x : s) :
    ∃ r c : s, r.val = s.min' ⟨x.val, x.2⟩ ∧ c.val = a.val ∧
      ((cutGraph t a.val).Reachable x r ↔ x.val ∉ branch t a.val) ∧
      ((cutGraph t a.val).Reachable x c ↔ x.val ∈ branch t a.val) := by
  classical
  let G := cutGraph t a.val
  let c : s := ⟨a.val, (mem_filter.mp (show a.val ∈ vertices s from a.2)).1⟩
  let r : s := ⟨low s, low_mem ⟨x, x.2⟩⟩
  refine ⟨r, c, by simp [r, low, show s.Nonempty from ⟨x, x.2⟩], rfl, ?_⟩
  change (G.Reachable x r ↔ _) ∧ (G.Reachable x c ↔ _)
  have mem := branch_self t c.2
  have lt := par_lt t c.2 (mem_filter.mp (show a.val ∈ vertices s from a.2)).2
  have no : r.val ∉ branch t a.val := fun h ↦
      (not_le_of_gt lt) ((branch_min h).trans (low_le (par_mem t c.2)))
  have edge {u v : s} (h : G.Adj u v) : u.val ∈ branch t a.val ↔ v.val ∈ branch t a.val := by
    rcases h.2 with ⟨ne, h⟩|⟨ne, h⟩
    · exact h ▸ (branch_step t u.2 ne).symm
    · exact h ▸ (branch_step t v.2 ne)
  have pres {u v : s} (h : G.Reachable u v) : u.val ∈ branch t a.val ↔ v.val ∈ branch t a.val := by
    obtain ⟨p⟩ := h
    induction p with | nil => rfl | cons h _ ih => exact (edge h).trans ih
  have walk (u v : s) (j : ℕ) (hit : (parent t)^[j] u.val = v.val) (avoid : ∀ i < j,
      (parent t)^[i] u.val ≠ a.val) : G.Reachable u v := by
    induction j generalizing u with
    | zero =>
      exact (Subtype.ext hit : u = v) ▸ .refl _
    | succ j ih =>
      let y : s := ⟨parent t u.val, par_mem t u.2⟩
      have w := ih y (by simpa only [iterate_succ_apply] using hit) (fun i hi ↦ by
        change (parent t)^[i] (parent t u.val) ≠ a.val
        rw [← iterate_succ_apply]
        exact avoid _ (by omega))
      by_cases eq : u = y
      · exact eq.symm ▸ w
      · exact (show G.Adj u y from ⟨eq, Or.inl ⟨avoid 0 (by omega), rfl⟩⟩).reachable.trans w
  constructor
  · refine ⟨fun h ↦ mt (pres h).mp no, fun h ↦ ?_⟩
    obtain ⟨j, hj⟩ := reach_root t x.val x.2
    exact walk x r j hj (fun i _ e ↦ h ((mem_branch ..).mpr ⟨x.2, i, e⟩))
  · refine ⟨fun h ↦ (pres h).mpr mem, fun h ↦ ?_⟩
    have hit := ((mem_branch ..).mp h).2
    exact walk x c (Nat.find hit) (Nat.find_spec hit) (fun i hi ↦ Nat.find_min hit hi)

/-- **Empirical law in probability.** For fixed `j ≥ 1` and any fixed positive tolerance, the
probability that the fraction of size-$j$ cuts differs from $1/(j(j+1))$ by at
least that tolerance tends to zero.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public theorem empirical_probability {j : ℕ} (j1 : 1 ≤ j) {ε : ℝ} (ep : 0 < ε) :
    Tendsto (fun n : ℕ ↦ law (range n) (fun l ↦
      if ε ≤ |(l.count j : ℝ) / l.length - 1 / ((j : ℝ) * (j + 1))| then (1 : ℝ) else 0))
      atTop (𝓝 0) := by
  have z := (empirical_mean_square j1).div_const (ε ^ 2)
  rw [zero_div] at z
  apply squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) z
  · rw [fresh_law, card_range]
    apply (E_const n 0).symm.le.trans
    apply E_mono
    intro l _
    split_ifs <;> norm_num
  · simp only [fresh_law, card_range, div_eq_inv_mul _ (ε ^ 2), ← E_smul]
    apply E_mono
    intro l _
    split_ifs with h
    · apply (le_inv_mul_iff₀ (sq_pos_of_pos ep)).mpr
      rw [mul_one]
      exact (sq_le_sq₀ ep.le (abs_nonneg _)).mpr h |>.trans_eq (sq_abs _)
    · positivity

/-- **Terminal law.** A singleton root or empty label set makes no further cuts.

Source: derived from the cutting process for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public theorem stopped {s : Finset ℕ} (h : s.card ≤ 1) (F : List ℕ → ℝ) : law s F = F [] := by
  rw [fresh_law, E_small h]

/-- **Isolation count generating polynomial.** The exponent is the number of
executed cuts, not the number of original edges exposed in a priority ordering.

Source: derived for Frieze–Karoński's
[§20.2 tree model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public def countPGF (n : ℕ) (z : ℝ) := law (range n) (fun l ↦ z ^ l.length)

/-- **Finite isolation-count recursion.** One factor of $z$ pays for the first cut;
its decrement selects the fresh continuation. This determines the whole finite law.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public theorem pgf_succ (n : ℕ) (z : ℝ) :
    countPGF (n + 2) z = ∑ j ∈ range (n + 1),
      (n + 2 : ℝ) / ((n + 1 : ℝ) * (j + 1 : ℝ) * (j + 2 : ℝ)) * z * countPGF (n + 1 - j) z := by
  unfold countPGF
  rw [cut_recursion _ (by simp), card_range, Fin.sum_univ_eq_sum_range (fun i ↦ (↑(n + 2) : ℝ) /
    (((n + 2 - 1 : ℕ) : ℝ) * (i + 1 : ℕ) * ((i + 1 : ℕ) + 1 : ℝ)) * law (range (n + 2 - (i +
    1))) (fun l ↦ z ^ ((i + 1) :: l).length))]
  simp only [show n + 2 - 1 = n + 1 by omega]
  apply sum_congr rfl
  intro j _
  rw [show n + 2 - (j + 1) = n + 1 - j by omega]
  simp only [fresh_law, card_range, List.length_cons, pow_succ']
  rw [E_smul]
  push_cast
  ring

/-- **Terminal generating polynomial.** A solitary root needs zero cuts.

Source: derived from the [§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified). -/
public theorem pgf_one (z : ℝ) : countPGF 1 z = 1 := by
  unfold countPGF
  rw [stopped (by simp)]
  simp

private lemma rel_old {s d : Finset ℕ} (e : s ≃o d) (x : s) :
    older s x.val ↔ older d (e x).val := by
  constructor
  · rintro ⟨y, hy, lt⟩
    exact ⟨_, (e ⟨y, hy⟩).2, e.lt_iff_lt.mpr (show (⟨y, hy⟩ : s) < x from lt)⟩
  · rintro ⟨y, hy, lt⟩
    obtain ⟨z, eq⟩ := e.surjective ⟨y, hy⟩
    exact ⟨_, z.2, e.lt_iff_lt.mp (show e z < e x by rw [eq]; exact lt)⟩

private def liftTree {s d : Finset ℕ} (e : s ≃o d) (t : Tree s) : Tree d := fun x ↦ by
  let v := e.symm x
  let y : s := ⟨parent t v, par_mem t v.2⟩
  refine ⟨(e y).val, mem_filter.mpr ⟨(e y).2, ?_⟩⟩
  by_cases o : older s v.val
  · left
    have h : y < v := par_lt t v.2 o
    change e y < x
    exact e.apply_symm_apply x ▸ e.lt_iff_lt.mpr h
  · have h : y = v := Subtype.ext (par_fix t v.2 o)
    refine Or.inr ⟨by simp [h, v], ?_⟩
    simpa only [v, e.apply_symm_apply] using mt (rel_old e v).mpr o

private lemma lift_par {s d : Finset ℕ} (e : s ≃o d) (t : Tree s) (v : s) :
    parent (liftTree e t) (e v).val = (e ⟨parent t v, par_mem t v.2⟩).val := by
  suffices eq : (t (e.symm (e v))).val = (t v).val by
    simpa [parent, liftTree, (e v).2, v.2] using eq
  exact congrArg (fun z : s ↦ (t z).val) (e.symm_apply_apply v)

/-- **Relabeling each component.** An order isomorphism transports uniform parent
histories bijectively. Applied to either component of a cut, it identifies the tree
on those labels with a uniform recursive tree on the standard ordered labels.

Source: derived here from the Frieze–Karoński
[§20.2 attachment model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
(not read; unverified). -/
public def relabel {s d : Finset ℕ} (e : s ≃o d) : Tree s ≃ Tree d where
  toFun := liftTree e
  invFun := liftTree e.symm
  left_inv t := by
    apply tree_ext; intro x hx
    let v : s := ⟨x, hx⟩
    have h := lift_par e.symm (liftTree e t) (e v)
    rw [e.symm_apply_apply] at h
    apply h.trans
    have eq : (⟨parent (liftTree e t) (e v).val, par_mem _ (e v).2⟩ : d) =
        e ⟨parent t v, par_mem t v.2⟩ := Subtype.ext (lift_par e t v)
    rw [eq, e.symm_apply_apply]
  right_inv t := by
    apply tree_ext; intro x hx
    let v : d := ⟨x, hx⟩
    have h := lift_par e (liftTree e.symm t) (e.symm v)
    rw [e.apply_symm_apply] at h
    apply h.trans
    have eq : (⟨parent (liftTree e.symm t) (e.symm v).val, par_mem _ (e.symm v).2⟩ : s) =
        e.symm ⟨parent t v, par_mem t v.2⟩ := Subtype.ext (lift_par e.symm t v)
    rw [eq, e.apply_symm_apply]

/-- **One-step drift.** With $s$ labels remaining the mean detached size is
$s(H_s-1)/(s-1)$. This expectation is logarithmic rather than constant.

Source: derived here for the Frieze–Karoński
[§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) (not read; unverified). -/
public theorem mean_first_size {s : Finset ℕ} (sz : 2 ≤ s.card) :
    law s (fun l ↦ (l.headD 0 : ℝ)) =
      (s.card : ℝ) / (s.card - 1 : ℝ) * ((harmonic s.card : ℝ) - 1) := by
  rw [fresh_law, E_step sz, ← drift sz]
  apply mix_eq
  intro j _ _
  simpa only [List.headD_cons] using E_const (s.card - j) (j : ℝ)

end MathlibExt.Probability.RecursiveTreeRootIsolation
