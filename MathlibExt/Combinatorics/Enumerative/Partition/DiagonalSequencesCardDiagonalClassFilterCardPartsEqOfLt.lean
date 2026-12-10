/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequences
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# Partitions in a diagonal class with more parts than the initial staircase

Let `α` be a partition of `n` with diagonal sequence `δ(α) = (d_j)_{j ≥ 1}`, set `d_0 = 0`, and
let `q` and `L` be natural numbers with `d_j = j` for all `1 ≤ j ≤ q`, `d_{q+1} ≠ q + 1`,
`d_L ≠ 0` and `d_{L+1} = 0`. Put `b_i = max(d_i - d_{i+1}, 0)`. For every `k > q`, the number of
partitions of `n` with exactly `k` parts whose diagonal sequence equals `δ(α)` is
`C(b_{k-1} + b_k, b_{k-1} + 1) ∏_{i=q}^{k-2} C(b_i + b_{i+1} + 1, b_i + 1) ∏_{i=k}^{L-1}
C(b_i + b_{i+1}, b_i)`, where `C(a, b)` is a binomial coefficient. For `k > L` both sides are `0`.

## Proof outline

Row `i` of a partition, counted from `0`, ends on the diagonal `α_i + i`, where `α_i = 0` for
the rows past the last part. For the rows `0, …, L` these ends form a word whose steps go up by
at most one and which ends at `L`. The diagonal sequence fixes the multiset of its letters,
`b_m + 1` copies of each `m` with `q ≤ m ≤ L`, and every such arrangement comes from exactly one
partition of the class.

For `q < k ≤ L`, a partition of the class has exactly `k` parts when its rows `k, …, L` are
empty, so that its word ends with `k, k + 1, …, L`, and its row `k - 1` is not, so that the
letter just before this suffix is at least `k`. Removing the suffix and appending the letter
`k + 1` gives a word that ends at `k + 1`: the last step goes up by at most one exactly when the
letter before it is at least `k`. Its letters are `b_m + 1` copies of each `m` with `q ≤ m < k`,
`b_m` copies of each `m` with `k ≤ m ≤ L`, and the final `k + 1`. In such a word, deleting the
smallest letter `a < k` leaves a word of the same kind, and the deleted copies stand in blocks
immediately before the letters `a + 1`. So deleting `q, …, k - 1` in turn multiplies the count
by the numbers of ways to distribute their copies into these blocks:
`C(b_a + b_{a+1} + 1, b_a + 1)` for `a ≤ k - 2`, and `C(b_{k-1} + b_k, b_{k-1} + 1)` for
`a = k - 1`, which is `0` when there are no letters `k`. What remains are the arrangements of
`b_m` copies of each `m` with `k ≤ m ≤ L` whose steps go up by at most one, followed by
`k + 1`, and there are `∏_{i=k}^{L-1} C(b_i + b_{i+1}, b_i)` of them. For `k > L` no partition of
the class has `k` parts, since its row `L` is empty, and `b_k = 0`.

Neubauer and Vargas prove the count by induction on `n`, removing the first column; the proof
here instead counts the words of row ends directly.

## References

* Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*, INTEGERS 25
  (2025), Article A60, pp. 1–17, Proposition 9 (p. 10). The words of row ends play the role of
  the vn-arrangements of its Section 4 (Proposition 6, p. 8, and the proof of Proposition 8,
  p. 10).
* The private helpers here from `lt_count_rows` through `drop_rowEnds_eq_range_iff` (the
  row-end words, their bijection with a diagonal class, peeling the smallest letter, and the
  count of arrangements with no prescribed last letter) are adapted from the private proofs of
  `diagonalSequence_max_eq_min_and_multiset`, `card_diagonalClass_eq_prod_choose` and
  `card_diagonalClass_filter_card_parts_eq_q` in
  `MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences`.
-/

namespace MetaMathlibExt

namespace card_diagonalClass_filter_card_parts_eq_of_lt

open Finset

-- The rows meeting a fixed column form an initial segment of the row indices.
private theorem lt_count_rows {f : ℕ → ℕ} (hf : Antitone f) (n i b : ℕ) :
    i < ((Multiset.range n).map f).countP (b ≤ ·) ↔ i < n ∧ b ≤ f i := by
  rw [Multiset.countP_map]
  change i < ((range n).filter fun j => b ≤ f j).card ↔ _
  constructor
  · intro h
    have hin := (card_filter_le (range n) (fun j => b ≤ f j)).trans_eq (card_range n)
    refine ⟨by omega, ?_⟩
    by_contra! hlt
    have hsub : ((range n).filter fun j => b ≤ f j) ⊆ range i := by
      intro j hj
      apply mem_range.mpr
      by_contra! hle
      exact hlt.not_ge ((mem_filter.mp hj).2.trans (hf hle))
    have := (card_le_card hsub).trans_eq (card_range i)
    omega
  · rintro ⟨hin, hb⟩
    have hsub : range (i + 1) ⊆ (range n).filter fun j => b ≤ f j := by
      intro j hj
      have hji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
      exact mem_filter.mpr ⟨mem_range.mpr (hji.trans_lt hin), hb.trans (hf hji)⟩
    simpa using card_le_card hsub

/-! ### Words whose steps go up by at most one -/

-- Steps of the word go up by at most one.
private abbrev Vn (w : List ℕ) : Prop := w.IsChain fun x y => y ≤ x + 1

-- The words with letters `F`, steps up by at most one, and last letter `top`.
private def words (F : Multiset ℕ) (top : ℕ) : Set (List ℕ) :=
  {w | (w : Multiset ℕ) = F ∧ Vn w ∧ w.getLast? = some top}

-- The weak compositions of `n` into `k` parts.
private def comps (n k : ℕ) : Set (List ℕ) := {g | g.length = k ∧ g.sum = n}

private def incHead : List ℕ → List ℕ
  | [] => []
  | g :: gs => (g + 1) :: gs

private theorem incHead_injective : Function.Injective incHead := by
  intro g h hgh
  cases g <;> cases h <;> simp_all [incHead]

private theorem ncard_comps (k : ℕ) : ∀ n, (comps n (k + 1)).ncard = (n + k).choose n := by
  induction k with
  | zero =>
    intro n
    have : comps n 1 = {[n]} := by
      ext g
      simp only [comps, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_one_iff]
      constructor
      · rintro ⟨⟨a, rfl⟩, h⟩
        simp_all
      · rintro rfl
        exact ⟨⟨n, rfl⟩, by simp⟩
    simp [this]
  | succ k ihk =>
    intro n
    induction n with
    | zero =>
      have : comps 0 (k + 1 + 1) = {List.replicate (k + 2) 0} := by
        ext g
        simp only [comps, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.sum_eq_zero_iff,
          List.eq_replicate_iff]
      simp [this]
    | succ n ihn =>
      have hsplit : comps (n + 1) (k + 1 + 1) =
          (List.cons 0 '' comps (n + 1) (k + 1)) ∪ (incHead '' comps n (k + 1 + 1)) := by
        ext g
        simp only [comps, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hlen, hsum⟩
          match g, hlen, hsum with
          | 0 :: g', hlen, hsum =>
            exact Or.inl ⟨g', ⟨by simpa using hlen, by simpa using hsum⟩, rfl⟩
          | (x + 1) :: g', hlen, hsum =>
            refine Or.inr ⟨x :: g', ⟨by simpa using hlen, ?_⟩, rfl⟩
            simp only [List.sum_cons] at hsum ⊢
            omega
        · rintro (⟨g', ⟨hlen, hsum⟩, rfl⟩ | ⟨g', ⟨hlen, hsum⟩, rfl⟩)
          · exact ⟨by simpa using hlen, by simpa using hsum⟩
          · match g', hlen, hsum with
            | x :: g'', hlen, hsum =>
              refine ⟨by simpa [incHead] using hlen, ?_⟩
              simp only [incHead, List.sum_cons] at hsum ⊢
              omega
      have hA := ihk (n + 1)
      have hB := ihn
      have hA' : (List.cons 0 '' comps (n + 1) (k + 1)).ncard = (n + 1 + k).choose (n + 1) := by
        rw [Set.ncard_image_of_injective _ (List.cons_injective), hA]
      have hB' : (incHead '' comps n (k + 1 + 1)).ncard = (n + (k + 1)).choose n := by
        rw [Set.ncard_image_of_injective _ incHead_injective, hB]
      have hposA : 0 < (List.cons 0 '' comps (n + 1) (k + 1)).ncard := by
        rw [hA']
        exact Nat.choose_pos (by omega)
      have hposB : 0 < (incHead '' comps n (k + 1 + 1)).ncard := by
        rw [hB']
        exact Nat.choose_pos (by omega)
      rw [hsplit, Set.ncard_union_eq ?_ (Set.finite_of_ncard_pos hposA)
        (Set.finite_of_ncard_pos hposB), hA', hB']
      · rw [show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, Nat.choose_succ_succ,
          show n + 1 + k = n + k + 1 by omega, show n + (k + 1) = n + k + 1 by omega,
          Nat.succ_eq_add_one]
        omega
      · rw [Set.disjoint_left]
        rintro g ⟨g', _, rfl⟩ ⟨g'', _, h⟩
        cases g'' <;> simp [incHead] at h

/-! ### Peeling off the smallest letter -/

-- For each occurrence of `a + 1`, the number of letters `a` immediately before it.
private def runs (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if y = a then incHead (runs a ys) else if y = a + 1 then 0 :: runs a ys
      else runs a ys

-- Put `g j` letters `a` immediately before the `j`-th occurrence of `a + 1`.
private def expand (a : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | y :: ys, g => if y = a + 1 then List.replicate (g.headD 0) a ++ y :: expand a ys g.tail
      else y :: expand a ys g

private theorem length_runs (a : ℕ) (w : List ℕ) : (runs a w).length = w.count (a + 1) := by
  induction w with
  | nil => rfl
  | cons y ys ih =>
    by_cases h1 : y = a
    · subst h1
      have : (runs y ys).length = (incHead (runs y ys)).length := by
        cases runs y ys <;> rfl
      simp [runs, ← this, ih]
    · by_cases h2 : y = a + 1
      · subst h2
        simp [runs, ih]
      · simp [runs, h1, h2, ih]

-- Words in which every letter is at least `a` and the last letter is not `a`.
private def Good (a : ℕ) (w : List ℕ) : Prop :=
  Vn w ∧ (∀ x ∈ w, a ≤ x) ∧ ∀ x ∈ w.getLast?, x ≠ a

private theorem Good.tail {a y : ℕ} {ys : List ℕ} (h : Good a (y :: ys)) : Good a ys := by
  refine ⟨(List.isChain_cons.mp h.1).2, fun x hx => h.2.1 x (List.mem_cons_of_mem _ hx), ?_⟩
  intro x hx
  apply h.2.2 x
  rw [List.getLast?_cons, hx]
  rfl

private theorem Good.ne_nil {a y : ℕ} {ys : List ℕ} (h : Good a (y :: ys)) (hy : y = a) :
    ys ≠ [] := by
  rintro rfl
  exact h.2.2 y rfl hy

private theorem Good.head_le {a y : ℕ} {ys : List ℕ} (h : Good a (y :: ys)) (hy : y = a) :
    ∀ x ∈ ys.head?, x ≤ a + 1 := by
  intro x hx
  have := (List.isChain_cons.mp h.1).1 x hx
  omega

-- After a block of letters `a`, the next letter other than `a` is `a + 1`.
private theorem head?_filter {a : ℕ} : ∀ {ys : List ℕ}, Good a ys → ys ≠ [] →
    (∀ x ∈ ys.head?, x ≤ a + 1) → (ys.filter (· ≠ a)).head? = some (a + 1)
  | [], _, hne, _ => absurd rfl hne
  | z :: zs, hg, _, hh => by
    by_cases hz : z = a
    · rw [List.filter_cons, ite_eq_right (by simpa using hz)]
      exact head?_filter hg.tail (hg.ne_nil hz) (hg.head_le hz)
    · have hle := hh z rfl
      have hge := hg.2.1 z List.mem_cons_self
      have hza : z = a + 1 := by omega
      rw [List.filter_cons, ite_eq_left (by simpa using hz)]
      simp [hza]

private theorem runs_ne_nil {a : ℕ} {ys : List ℕ} (hg : Good a ys) (hne : ys ≠ [])
    (hh : ∀ x ∈ ys.head?, x ≤ a + 1) : runs a ys ≠ [] := by
  have hmem : a + 1 ∈ ys :=
    (List.mem_filter.mp (List.mem_of_mem_head? (head?_filter hg hne hh))).1
  intro h
  have := length_runs a ys
  rw [h, List.length_nil] at this
  exact (List.count_pos_iff.mpr hmem).ne this

private theorem sum_runs {a : ℕ} : ∀ {w : List ℕ}, Good a w → (runs a w).sum = w.count a
  | [], _ => rfl
  | y :: ys, hg => by
    by_cases h1 : y = a
    · subst h1
      have hne := runs_ne_nil hg.tail (hg.ne_nil rfl) (hg.head_le rfl)
      have ih := sum_runs hg.tail
      obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil hne
      simp only [runs, List.count_cons, beq_self_eq_true, ite_true]
      rw [hgs] at ih ⊢
      simp only [incHead, List.sum_cons] at ih ⊢
      omega
    · by_cases h2 : y = a + 1
      · subst h2
        simp [runs, sum_runs hg.tail]
      · simp [runs, h1, h2, sum_runs hg.tail]

private theorem expand_succ {a : ℕ} {w : List ℕ} (hw : w.head? = some (a + 1)) (g : ℕ)
    (gs : List ℕ) : expand a w ((g + 1) :: gs) = a :: expand a w (g :: gs) := by
  cases w with
  | nil => simp at hw
  | cons x xs =>
    obtain rfl : x = a + 1 := by simpa using hw
    simp [expand, List.replicate_succ]

private theorem expand_filter_runs {a : ℕ} : ∀ {w : List ℕ}, Good a w →
    expand a (w.filter (· ≠ a)) (runs a w) = w
  | [], _ => rfl
  | y :: ys, hg => by
    by_cases h1 : y = a
    · subst h1
      have hne := runs_ne_nil hg.tail (hg.ne_nil rfl) (hg.head_le rfl)
      have hhead := head?_filter hg.tail (hg.ne_nil rfl) (hg.head_le rfl)
      have ih := expand_filter_runs hg.tail
      obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil hne
      rw [List.filter_cons, ite_eq_right (by simp), runs, ite_eq_left rfl, hgs, incHead,
        expand_succ hhead, ← hgs, ih]
    · by_cases h2 : y = a + 1
      · subst h2
        rw [List.filter_cons, ite_eq_left (by simp), runs, ite_eq_right h1,
          ite_eq_left rfl, expand, ite_eq_left rfl, List.headD_cons, List.tail_cons,
          List.replicate_zero, List.nil_append, expand_filter_runs hg.tail]
      · rw [List.filter_cons, ite_eq_left (by simpa using h1), runs, ite_eq_right h1,
          ite_eq_right h2, expand, ite_eq_right h2, expand_filter_runs hg.tail]

private theorem filter_expand {a : ℕ} : ∀ {w : List ℕ} (g : List ℕ), (∀ x ∈ w, a + 1 ≤ x) →
    (expand a w g).filter (· ≠ a) = w
  | [], _, _ => rfl
  | y :: ys, g, hw => by
    have hy : y ≠ a := by have := hw y List.mem_cons_self; omega
    have ih (g' : List ℕ) := filter_expand (a := a) (w := ys) g'
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    by_cases h : y = a + 1
    · rw [expand, ite_eq_left h, List.filter_append, List.filter_cons,
        ite_eq_left (by simpa using hy), ih, List.filter_eq_nil_iff.mpr (by simp)]
      rfl
    · rw [expand, ite_eq_right h, List.filter_cons, ite_eq_left (by simpa using hy), ih]

private theorem runs_replicate_append (a n : ℕ) (l : List ℕ) :
    runs a (List.replicate n a ++ l) = incHead^[n] (runs a l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, runs, ite_eq_left rfl, ih,
      Function.iterate_succ_apply']

private theorem incHead_iterate (n : ℕ) (gs : List ℕ) : incHead^[n] (0 :: gs) = n :: gs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, incHead]

private theorem runs_expand {a : ℕ} : ∀ {w : List ℕ} {g : List ℕ}, (∀ x ∈ w, a + 1 ≤ x) →
    g.length = w.count (a + 1) → runs a (expand a w g) = g
  | [], g, _, hg => by
    rw [List.count_nil, List.length_eq_zero_iff] at hg
    subst hg
    rfl
  | y :: ys, g, hw, hg => by
    have hy : y ≠ a := by have := hw y List.mem_cons_self; omega
    have hw' : ∀ x ∈ ys, a + 1 ≤ x := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    by_cases h : y = a + 1
    · subst h
      rw [List.count_cons, ite_eq_left (by simp)] at hg
      cases g with
      | nil => simp at hg
      | cons g0 gs =>
        rw [expand, ite_eq_left rfl, runs_replicate_append, runs, ite_eq_right hy,
          ite_eq_left rfl, List.tail_cons, runs_expand hw' (by simpa using hg), List.headD_cons]
        exact incHead_iterate g0 gs
    · rw [List.count_cons, ite_eq_right (by simpa using h), Nat.add_zero] at hg
      rw [expand, ite_eq_right h, runs, ite_eq_right hy, ite_eq_right h, runs_expand hw' hg]

private theorem coe_expand {a : ℕ} : ∀ {w : List ℕ} {g : List ℕ}, g.length = w.count (a + 1) →
    (expand a w g : Multiset ℕ) = w + Multiset.replicate g.sum a
  | [], g, hg => by
    rw [List.count_nil, List.length_eq_zero_iff] at hg
    subst hg
    rfl
  | y :: ys, g, hg => by
    by_cases h : y = a + 1
    · subst h
      rw [List.count_cons, ite_eq_left (by simp)] at hg
      cases g with
      | nil => simp at hg
      | cons g0 gs =>
        rw [expand, ite_eq_left rfl, ← Multiset.coe_add, ← Multiset.cons_coe, List.tail_cons,
          coe_expand (by simpa using hg)]
        simp only [List.headD_cons, List.sum_cons, Multiset.coe_replicate,
          ← Multiset.cons_coe, Multiset.replicate_add]
        rw [Multiset.add_cons, Multiset.cons_add, add_left_comm]
    · rw [List.count_cons, ite_eq_right (by simpa using h), Nat.add_zero] at hg
      rw [expand, ite_eq_right h, ← Multiset.cons_coe, coe_expand hg, ← Multiset.cons_coe,
        Multiset.cons_add]

private theorem vn_replicate_append (a n : ℕ) {l : List ℕ} (hl : Vn l)
    (hh : ∀ x ∈ l.head?, x ≤ a + 1) : Vn (List.replicate n a ++ l) := by
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    apply List.IsChain.cons ih
    intro x hx
    cases n with
    | zero => exact hh x (by simpa using hx)
    | succ n =>
      rw [List.replicate_succ, List.cons_append] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      omega

private theorem vn_expand {a : ℕ} : ∀ {w : List ℕ} (g : List ℕ), Vn w → (∀ x ∈ w, a + 1 ≤ x) →
    Vn (expand a w g) ∧ ∀ x ∈ (expand a w g).head?, x = a ∨ x ∈ w.head?
  | [], _, _, _ => ⟨List.isChain_nil, by simp [expand]⟩
  | y :: ys, g, hv, hw => by
    have hy := hw y List.mem_cons_self
    have hw' : ∀ x ∈ ys, a + 1 ≤ x := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hv' := (List.isChain_cons.mp hv).2
    have hstep := (List.isChain_cons.mp hv).1
    by_cases h : y = a + 1
    · obtain ⟨ih1, ih2⟩ := vn_expand (a := a) g.tail hv' hw'
      have htail : Vn (y :: expand a ys g.tail) := by
        apply List.IsChain.cons ih1
        intro x hx
        rcases ih2 x hx with rfl | hx'
        · omega
        · exact hstep x hx'
      rw [expand, ite_eq_left h]
      refine ⟨vn_replicate_append a _ htail (by simp [h]), ?_⟩
      intro x hx
      cases hg : g.headD 0 with
      | zero => simp_all
      | succ m =>
        rw [hg, List.replicate_succ, List.cons_append] at hx
        simp_all
    · obtain ⟨ih1, ih2⟩ := vn_expand (a := a) g hv' hw'
      rw [expand, ite_eq_right h]
      refine ⟨List.IsChain.cons ih1 ?_, by simp⟩
      intro x hx
      rcases ih2 x hx with rfl | hx'
      · omega
      · exact hstep x hx'

private theorem getLast?_expand {a : ℕ} : ∀ (w g : List ℕ),
    (expand a w g).getLast? = w.getLast?
  | [], _ => rfl
  | y :: ys, g => by
    by_cases h : y = a + 1
    · rw [expand, ite_eq_left h, List.getLast?_append, List.getLast?_cons, List.getLast?_cons,
        getLast?_expand ys]
      rfl
    · rw [expand, ite_eq_right h, List.getLast?_cons, List.getLast?_cons, getLast?_expand ys]

private theorem vn_filter {a : ℕ} : ∀ {w : List ℕ}, Vn w → (∀ x ∈ w, a ≤ x) →
    Vn (w.filter (· ≠ a)) ∧ ∀ y, (∀ x ∈ w.head?, x ≤ y + 1) →
      ∀ x ∈ (w.filter (· ≠ a)).head?, x ≤ max y a + 1
  | [], _, _ => ⟨List.isChain_nil, by simp⟩
  | z :: zs, hv, hw => by
    have hz := hw z List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := vn_filter (a := a) (List.isChain_cons.mp hv).2
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hstep := (List.isChain_cons.mp hv).1
    by_cases h : z = a
    · rw [List.filter_cons, ite_eq_right (by simpa using h)]
      refine ⟨ih1, fun y hy x hx => ?_⟩
      have := ih2 z hstep x hx
      have := hy z rfl
      omega
    · rw [List.filter_cons, ite_eq_left (by simpa using h)]
      refine ⟨List.IsChain.cons ih1 fun x hx => ?_, fun y hy x hx => ?_⟩
      · have := ih2 z hstep x hx
        omega
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        have := hy z rfl
        omega

private theorem getLast?_filter_ne {a top : ℕ} {w : List ℕ} (hw : w.getLast? = some top)
    (htop : top ≠ a) : (w.filter (· ≠ a)).getLast? = some top := by
  rw [List.getLast?_filter]
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hw
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  simp [htop]

private theorem ncard_words_peel (a c top : ℕ) (F : Multiset ℕ) (htop : a + 1 ≤ top)
    (hF : ∀ x ∈ F, a + 1 ≤ x) :
    (words (Multiset.replicate c a + F) top).ncard =
      (words F top).ncard * (comps c (F.count (a + 1))).ncard := by
  rw [← Set.ncard_prod]
  have hgood : ∀ w ∈ words (Multiset.replicate c a + F) top, Good a w := by
    rintro w ⟨hcoe, hv, hlast⟩
    refine ⟨hv, fun x hx => ?_, fun x hx => ?_⟩
    · have hx' : x ∈ (w : Multiset ℕ) := Multiset.mem_coe.mpr hx
      rw [hcoe, Multiset.mem_add] at hx'
      rcases hx' with hx' | hx'
      · rw [Multiset.eq_of_mem_replicate hx']
      · have := hF x hx'
        omega
    · rw [hlast, Option.mem_def, Option.some.injEq] at hx
      omega
  apply Set.ncard_congr (fun w _ => (w.filter (· ≠ a), runs a w))
  · rintro w hw
    obtain ⟨hcoe, hv, hlast⟩ := hw
    have hg := hgood w ⟨hcoe, hv, hlast⟩
    refine ⟨⟨?_, (vn_filter hv hg.2.1).1, getLast?_filter_ne hlast (by omega)⟩, ?_, ?_⟩
    · rw [← Multiset.filter_coe, hcoe, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun x hx => by simp [Multiset.eq_of_mem_replicate hx]),
        Multiset.filter_eq_self.mpr (fun x hx => by have := hF x hx; simp; omega), zero_add]
    · rw [length_runs, ← Multiset.coe_count, hcoe, Multiset.count_add,
        Multiset.count_replicate, ite_eq_right (by omega), zero_add]
    · rw [sum_runs hg, ← Multiset.coe_count, hcoe, Multiset.count_add,
        Multiset.count_replicate_self, Multiset.count_eq_zero.mpr
          (fun hx => by have := hF a hx; omega), add_zero]
  · intro w₁ w₂ hw₁ hw₂ h
    simp only [Prod.mk.injEq] at h
    rw [← expand_filter_runs (hgood w₁ hw₁), ← expand_filter_runs (hgood w₂ hw₂), h.1, h.2]
  · rintro ⟨w, g⟩ ⟨⟨hcoe, hv, hlast⟩, hlen, hsum⟩
    have hw : ∀ x ∈ w, a + 1 ≤ x := fun x hx => hF x (by rw [← hcoe]; exact hx)
    have hlen' : g.length = w.count (a + 1) := by rw [hlen, ← Multiset.coe_count, hcoe]
    refine ⟨expand a w g, ⟨?_, (vn_expand g hv hw).1, by rw [getLast?_expand, hlast]⟩, ?_⟩
    · rw [coe_expand hlen', hcoe, hsum, add_comm]
    · simp only [Prod.mk.injEq]
      exact ⟨filter_expand g hw, runs_expand hw hlen'⟩

-- Unlike `words`, these arrangements have no prescribed last letter.
private def freeWords (F : Multiset ℕ) : Set (List ℕ) :=
  {w | (w : Multiset ℕ) = F ∧ Vn w}

-- A sentinel `a + 1` makes a trailing run of `a`s peel just like the other runs.
private theorem ncard_freeWords_eq_words (a : ℕ) (F : Multiset ℕ) (hF : ∀ x ∈ F, a ≤ x) :
    (freeWords F).ncard = (words (F + {a + 1}) (a + 1)).ncard := by
  apply Set.ncard_congr (fun w _ => w ++ [a + 1])
  · rintro w ⟨hcoe, hv⟩
    refine ⟨by rw [← Multiset.coe_add, hcoe, Multiset.coe_singleton], ?_, by simp⟩
    apply hv.append (by simp)
    intro x hx y hy
    have hxF : x ∈ F := hcoe ▸ Multiset.mem_coe.mpr (List.mem_of_mem_getLast? hx)
    have := hF x hxF
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    omega
  · intro u v _ _ h
    exact (List.append_left_inj _).mp h
  · rintro w ⟨hcoe, hv, hlast⟩
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [← Multiset.coe_add, Multiset.coe_singleton, add_left_inj] at hcoe
    exact ⟨u, ⟨hcoe, hv.left_of_append⟩, rfl⟩

private theorem ncard_freeWords (r : ℕ) : ∀ (a : ℕ) (b : ℕ → ℕ),
    (freeWords (∑ m ∈ Icc a (a + r), Multiset.replicate (b m) m)).ncard =
      ∏ m ∈ Ico a (a + r), (b m + b (m + 1)).choose (b m) := by
  induction r with
  | zero =>
    intro a b
    simp only [Nat.add_zero, Icc_self, sum_singleton, Ico_self, prod_empty]
    have h : freeWords (Multiset.replicate (b a) a) = {List.replicate (b a) a} := by
      ext w
      simp only [freeWords, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hcoe, _⟩
        rw [← Multiset.coe_replicate, Multiset.coe_eq_coe] at hcoe
        exact List.perm_replicate.mp hcoe
      · rintro rfl
        refine ⟨Multiset.coe_replicate _ _, List.isChain_iff_getElem.mpr fun i hi => ?_⟩
        simp
    rw [h, Set.ncard_singleton]
  | succ r ih =>
    intro a b
    have hIcc : Icc a (a + (r + 1)) = insert a (Icc (a + 1) (a + 1 + r)) := by
      ext m
      simp only [mem_insert, mem_Icc]
      omega
    have hIco : Ico a (a + (r + 1)) = insert a (Ico (a + 1) (a + 1 + r)) := by
      ext m
      simp only [mem_insert, mem_Ico]
      omega
    let F := ∑ m ∈ Icc (a + 1) (a + 1 + r), Multiset.replicate (b m) m
    have hF : ∀ x ∈ F, a + 1 ≤ x := by
      intro x hx
      obtain ⟨m, hm, hxm⟩ := Multiset.mem_sum.mp hx
      rw [Multiset.eq_of_mem_replicate hxm]
      exact (mem_Icc.mp hm).1
    have hcount : F.count (a + 1) = b (a + 1) := by
      dsimp only [F]
      rw [Multiset.count_sum', sum_eq_single (a + 1)]
      · simp
      · intro m _ hm
        rw [Multiset.count_replicate, ite_eq_right hm]
      · intro h
        exact absurd (by simp : a + 1 ∈ Icc (a + 1) (a + 1 + r)) h
    have hall : ∀ x ∈ Multiset.replicate (b a) a + F, a ≤ x := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · rw [Multiset.eq_of_mem_replicate hx]
      · exact (hF x hx).trans' (Nat.le_succ a)
    have hsentinel : ∀ x ∈ F + {a + 1}, a + 1 ≤ x := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact hF x hx
      · rw [Multiset.mem_singleton.mp hx]
    rw [hIcc, sum_insert (by simp), hIco, prod_insert (by simp)]
    change (freeWords (Multiset.replicate (b a) a + F)).ncard = _
    rw [ncard_freeWords_eq_words a _ hall, add_assoc, ncard_words_peel a (b a) _ _ le_rfl hsentinel,
      ← ncard_freeWords_eq_words a F (fun x hx => (hF x hx).trans' (Nat.le_succ a)),
      Multiset.count_add, hcount, Multiset.count_singleton_self, ncard_comps, mul_comm]
    rw [ih a.succ b]

/-! ### From partitions to words -/

open YoungDiagram

private theorem coe_rowLens {n : ℕ} (β : Nat.Partition n) :
    ((ofPartition β).rowLens : Multiset ℕ) = β.parts := by
  rw [rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

private theorem rowLen_eq_zero {μ : YoungDiagram} {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra h
  exact absurd (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)))
    (not_lt.mpr hi)

-- The diagonal sequence counts the rows `i < k` whose last cell lies on a diagonal `≥ k`.
private theorem diagonalSequence_eq {n : ℕ} (β : Nat.Partition n) (k : ℕ) :
    diagonalSequence β.parts k =
      ((range k).filter fun i => k ≤ (ofPartition β).rowLen i + i).card := by
  have hrows : Icc 1 k = (range k).map (addRightEmbedding 1) := by
    ext i
    simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
    constructor
    · intro h
      exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have hparts : β.parts = (Multiset.range ((ofPartition β).colLen 0)).map
      (ofPartition β).rowLen := by
    rw [← coe_rowLens, rowLens, ← Multiset.map_coe, Multiset.coe_range]
  rw [diagonalSequence, hrows, filter_map, card_map, hparts]
  congr 1
  apply filter_congr
  intro i hi
  have hik := mem_range.mp hi
  simp only [Function.comp_apply, addRightEmbedding_apply]
  rw [show k + 1 - (i + 1) = k - i by omega, Nat.add_one_le_iff,
    lt_count_rows
      (fun _ _ h => (ofPartition β).rowLen_anti _ _ h)]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    refine ⟨?_, by omega⟩
    by_contra hc
    rw [rowLen_eq_zero (not_lt.mp hc)] at h
    omega

-- The diagonals on which the rows `0, …, L` end.
private def rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ) : List ℕ :=
  (List.range (L + 1)).map fun i => (ofPartition β).rowLen i + i

private theorem length_rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ) :
    (rowEnds β L).length = L + 1 := by
  simp [rowEnds]

private theorem getElem_rowEnds {n : ℕ} (β : Nat.Partition n) (L i : ℕ)
    (hi : i < (rowEnds β L).length) :
    (rowEnds β L)[i] = (ofPartition β).rowLen i + i := by
  simp [rowEnds]

private theorem vn_rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ) : Vn (rowEnds β L) := by
  refine List.isChain_iff_getElem.mpr fun i hi => ?_
  rw [getElem_rowEnds, getElem_rowEnds]
  have := (ofPartition β).rowLen_anti i (i + 1) (by omega)
  omega

private theorem getLast?_rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ) :
    (rowEnds β L).getLast? = some ((ofPartition β).rowLen L + L) := by
  simp [rowEnds, List.getLast?_map, List.getLast?_range]

private theorem add_le_of_diagonalSequence {n : ℕ} {β : Nat.Partition n} {L : ℕ}
    (h : diagonalSequence β.parts (L + 1) = 0) {i : ℕ} (hi : i ≤ L) :
    (ofPartition β).rowLen i + i ≤ L := by
  rw [diagonalSequence_eq, card_eq_zero, filter_eq_empty_iff] at h
  have := h (mem_range.mpr (by omega : i < L + 1))
  omega

private theorem rowLen_eq_zero_of_diagonalSequence {n : ℕ} {β : Nat.Partition n} {L : ℕ}
    (h : diagonalSequence β.parts (L + 1) = 0) {i : ℕ} (hi : L ≤ i) :
    (ofPartition β).rowLen i = 0 := by
  have h1 := add_le_of_diagonalSequence h le_rfl
  have h2 := (ofPartition β).rowLen_anti L i hi
  omega

-- Among the letters at least `k`, the rows `i < k` give `d_k`; each row `i ≥ k` is one more.
private theorem countP_rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ)
    (hfit : ∀ i, L < i → (ofPartition β).rowLen i = 0) (k : ℕ) :
    (rowEnds β L : Multiset ℕ).countP (k ≤ ·) = diagonalSequence β.parts k + (L + 1 - k) := by
  rw [rowEnds, ← Multiset.map_coe, Multiset.coe_range, Multiset.countP_map,
    diagonalSequence_eq]
  change ((range (L + 1)).filter fun i => k ≤ (ofPartition β).rowLen i + i).card = _
  have hsplit : (range (L + 1)).filter (fun i => k ≤ (ofPartition β).rowLen i + i) =
      (range k).filter (fun i => k ≤ (ofPartition β).rowLen i + i) ∪ Ico k (L + 1) := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hik : i < k
      · exact Or.inl ⟨hik, h2⟩
      · exact Or.inr ⟨by omega, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨?_, h2⟩
        by_contra hc
        have := hfit i (by omega)
        omega
      · exact ⟨h2, by omega⟩
  rw [hsplit, card_union_of_disjoint, Nat.card_Ico]
  rw [disjoint_left]
  intro i h1 h2
  simp only [mem_filter, mem_range, mem_Ico] at h1 h2
  omega

private theorem countP_le_eq (M : Multiset ℕ) (m : ℕ) :
    M.countP (m ≤ ·) = M.count m + M.countP (m + 1 ≤ ·) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    rw [Multiset.countP_cons, Multiset.count_cons, Multiset.countP_cons, ih]
    split_ifs <;> omega

private theorem eq_of_countP_le {M N : Multiset ℕ}
    (h : ∀ k, M.countP (k ≤ ·) = N.countP (k ≤ ·)) : M = N := by
  ext m
  have h1 := countP_le_eq M m
  have h2 := countP_le_eq N m
  have h3 := h m
  have h4 := h (m + 1)
  omega

private theorem sum_map_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

private theorem card_eq_sum_rowLen {μ : YoungDiagram} {N : ℕ}
    (h : ∀ i, N ≤ i → μ.rowLen i = 0) : μ.card = ∑ i ∈ range N, μ.rowLen i := by
  have hcol : μ.colLen 0 ≤ N := by
    by_contra hc
    have hmem : (N, 0) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
    have := mem_iff_lt_rowLen.mp hmem
    rw [h N le_rfl] at this
    omega
  rw [← sum_rowLens_eq_card, rowLens, sum_map_range]
  apply sum_subset (range_subset_range.mpr hcol)
  intro i _ hi
  exact rowLen_eq_zero (not_lt.mp (by simpa using hi))

private theorem getElem_le_add {w : List ℕ} (hw : Vn w) {i : ℕ} :
    ∀ {j : ℕ} (hij : i ≤ j) (hj : j < w.length), w[j] ≤ w[i]'(by omega) + (j - i)
  | 0, hij, hj => by
    obtain rfl : i = 0 := by omega
    omega
  | j + 1, hij, hj => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · omega
    · have ih := getElem_le_add hw (i := i) (j := j) (by omega) (by omega)
      have hs := List.isChain_iff_getElem.mp hw j hj
      omega

private theorem rowLen_ofRowLens_getD {l : List ℕ} (hl : l.SortedGE) (i : ℕ) :
    (ofRowLens l hl).rowLen i = l.getD i 0 := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact rowLen_ofRowLens ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    by_contra h
    have hmem := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
    rw [mem_ofRowLens] at hmem
    obtain ⟨h', _⟩ := hmem
    exact hi h'

-- The partitions in the class of `p` correspond to the words with the letters of
-- `rowEnds p L` that end at `L`.
private theorem rowEnds_bijOn {n : ℕ} (p : Nat.Partition n) (L : ℕ)
    (hL' : diagonalSequence p.parts (L + 1) = 0) :
    Set.BijOn (fun β => rowEnds β L) (↑(diagonalClass p) : Set (Nat.Partition n))
      (words (rowEnds p L) L) := by
  have hfit : ∀ {β : Nat.Partition n}, β ∈ diagonalClass p →
      ∀ i, L ≤ i → (ofPartition β).rowLen i = 0 := by
    intro β hβ i hi
    rw [mem_diagonalClass_iff] at hβ
    exact rowLen_eq_zero_of_diagonalSequence (by rw [hβ]; exact hL') hi
  have hfitp : ∀ i, L ≤ i → (ofPartition p).rowLen i = 0 :=
    fun i hi => rowLen_eq_zero_of_diagonalSequence hL' hi
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    have hβ' := mem_diagonalClass_iff.mp hβ
    refine ⟨eq_of_countP_le fun k => ?_, vn_rowEnds β L, ?_⟩
    · rw [countP_rowEnds β L (fun i hi => hfit hβ i hi.le),
        countP_rowEnds p L (fun i hi => hfitp i hi.le), hβ']
    · rw [getLast?_rowEnds, hfit hβ L le_rfl, Nat.zero_add]
  · intro β hβ γ hγ h
    have hrow : ∀ i, (ofPartition β).rowLen i = (ofPartition γ).rowLen i := by
      intro i
      by_cases hi : i ≤ L
      · have h1 := getElem_rowEnds β L i (by rw [length_rowEnds]; omega)
        have h2 := getElem_rowEnds γ L i (by rw [length_rowEnds]; omega)
        simp only [h] at h1
        omega
      · rw [hfit hβ i (by omega), hfit hγ i (by omega)]
    have hμ : ofPartition β = ofPartition γ := by
      apply YoungDiagram.ext
      ext ⟨i, j⟩
      change (i, j) ∈ ofPartition β ↔ (i, j) ∈ ofPartition γ
      rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, hrow]
    exact Nat.Partition.ext (by rw [← coe_rowLens, ← coe_rowLens γ, hμ])
  · rintro w ⟨hcoe, hv, hlast⟩
    have hlen : w.length = L + 1 := by
      rw [← Multiset.coe_card, hcoe, Multiset.coe_card, length_rowEnds]
    have hwL : w[L]'(by omega) = L := by
      rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    have hge : ∀ i (hi : i < w.length), i ≤ w[i] := by
      intro i hi
      have := getElem_le_add hv (i := i) (j := L) (by omega) (by omega)
      omega
    set f : ℕ → ℕ := fun i => w.getD i 0 - i with hf
    have hanti : Antitone f := by
      intro i j hij
      simp only [hf]
      by_cases hj : j < w.length
      · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
        have := getElem_le_add hv hij hj
        omega
      · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
        omega
    set l := (List.range (L + 1)).map f with hl
    have hsorted : l.SortedGE := by
      apply List.Pairwise.sortedGE
      rw [hl, List.pairwise_map]
      exact List.pairwise_lt_range.imp fun hij => hanti hij.le
    set μ := ofRowLens l hsorted
    have hrow : ∀ i, μ.rowLen i = if i < L + 1 then w.getD i 0 - i else 0 := by
      intro i
      rw [rowLen_ofRowLens_getD]
      split_ifs with hi
      · rw [List.getD_eq_getElem _ _ (by simpa [hl] using hi)]
        simp [hl, hf]
      · rw [List.getD_eq_default _ _ (by simp [hl]; omega)]
    have hcard : μ.card = n := by
      have hzero : ∀ i, L + 1 ≤ i → μ.rowLen i = 0 := fun i hi => by
        rw [hrow, ite_eq_right (by omega)]
      have hzerop : ∀ i, L + 1 ≤ i → (ofPartition p).rowLen i = 0 :=
        fun i hi => hfitp i (by omega)
      rw [card_eq_sum_rowLen hzero]
      have hn := card_eq_sum_rowLen hzerop
      rw [card_ofPartition] at hn
      have hsum : w.sum = (rowEnds p L).sum := by
        rw [← Multiset.sum_coe, hcoe, Multiset.sum_coe]
      have hw : w = (List.range (L + 1)).map fun i => w.getD i 0 := by
        apply List.ext_getElem (by simp [hlen])
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ h1]
      rw [hw, rowEnds, sum_map_range, sum_map_range, sum_add_distrib] at hsum
      have h1 : ∑ i ∈ range (L + 1), μ.rowLen i + ∑ i ∈ range (L + 1), i =
          ∑ i ∈ range (L + 1), w.getD i 0 := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [hrow, ite_eq_left hi', List.getD_eq_getElem _ _ (by omega)]
        have := hge i (by omega)
        omega
      omega
    set β := μ.toPartition hcard
    have hμβ : ofPartition β = μ := ofPartition_toPartition hcard
    have hends : rowEnds β L = w := by
      apply List.ext_getElem (by rw [length_rowEnds, hlen])
      intro i h1 h2
      rw [getElem_rowEnds, hμβ, hrow, ite_eq_left (by rw [length_rowEnds] at h1; exact h1),
        List.getD_eq_getElem _ _ h2]
      have := hge i h2
      omega
    refine ⟨β, mem_diagonalClass_iff.mpr (funext fun k => ?_), hends⟩
    have hfitβ : ∀ i, L < i → (ofPartition β).rowLen i = 0 := by
      intro i hi
      rw [hμβ, hrow, ite_eq_right (by omega)]
    have h1 := countP_rowEnds β L hfitβ k
    have h2 := countP_rowEnds p L (fun i hi => hfitp i hi.le) k
    rw [hends, hcoe] at h1
    omega

private theorem getLast?_cons_of_ne_nil {y : ℕ} {ys : List ℕ} (h : ys ≠ []) :
    (y :: ys).getLast? = ys.getLast? := by
  rw [List.getLast?_cons]
  cases hl : ys.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h
  | some t => rfl

-- A word whose steps go up by at most one and which ends at `top` takes every value between
-- any of its letters and `top`.
private theorem mem_of_le_of_le {m top : ℕ} : ∀ {w : List ℕ} {x : ℕ}, Vn w → x ∈ w →
    w.getLast? = some top → x ≤ m → m ≤ top → m ∈ w
  | [], _, _, hx, _, _, _ => absurd hx List.not_mem_nil
  | y :: ys, x, hv, hx, hlast, hxm, hmt => by
    rcases List.mem_cons.mp hx with rfl | hx
    · by_cases hm : m = x
      · exact hm ▸ List.mem_cons_self
      · have hne : ys ≠ [] := by
          rintro rfl
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          omega
        obtain ⟨z, zs, hzs⟩ := List.exists_cons_of_ne_nil hne
        have hz : z ≤ x + 1 := (List.isChain_cons.mp hv).1 z (by simp [hzs])
        apply List.mem_cons_of_mem
        apply mem_of_le_of_le (List.isChain_cons.mp hv).2 (x := z) (by simp [hzs])
          (by rw [← getLast?_cons_of_ne_nil hne]; exact hlast) (by omega) hmt
    · have hne : ys ≠ [] := List.ne_nil_of_mem hx
      exact List.mem_cons_of_mem _ (mem_of_le_of_le (List.isChain_cons.mp hv).2 hx
        (by rw [← getLast?_cons_of_ne_nil hne]; exact hlast) hxm hmt)

private theorem staircase_le_last {n : ℕ} {p : Nat.Partition n} {q L : ℕ}
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j)
    (hL' : diagonalSequence p.parts (L + 1) = 0) : q ≤ L := by
  by_contra h
  have := hq (L + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  omega

-- Each letter on the decreasing side occurs once more than the drop of the diagonal sequence.
private theorem rowEnds_eq_sum_replicate {n : ℕ} (p : Nat.Partition n) (q L : ℕ)
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) :
    (rowEnds p L : Multiset ℕ) = ∑ m ∈ Icc q L, Multiset.replicate
      (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1) + 1) m := by
  have hfitp : ∀ i, L ≤ i → (ofPartition p).rowLen i = 0 :=
    fun i hi => rowLen_eq_zero_of_diagonalSequence hL' hi
  have hqL := staircase_le_last hq hL'
  -- Every letter of the word of `p` lies between `q` and `L`.
  have hmem : ∀ x ∈ rowEnds p L, q ≤ x ∧ x ≤ L := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    refine ⟨?_, add_le_of_diagonalSequence hL' (by omega)⟩
    by_cases hiq : i < q
    · have hdq : diagonalSequence p.parts q = q := hq q (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [diagonalSequence_eq] at hdq
      exact filter_card_eq (hdq.trans (card_range q).symm) i (mem_range.mpr hiq)
    · omega
  -- Some letter is at most `q`.
  obtain ⟨i₀, hi₀, hv₀⟩ : ∃ i < q + 1, (ofPartition p).rowLen i + i ≤ q := by
    by_contra! h
    have hall : ∀ i ∈ range (q + 1), q + 1 ≤ (ofPartition p).rowLen i + i :=
      fun i hi => h i (mem_range.mp hi)
    exact hq' (by rw [diagonalSequence_eq, filter_true_of_mem hall, card_range])
  have hx₀ : (ofPartition p).rowLen i₀ + i₀ ∈ rowEnds p L :=
    List.mem_map.mpr ⟨i₀, List.mem_range.mpr (by omega), rfl⟩
  have hlastp : (rowEnds p L).getLast? = some L := by
    rw [getLast?_rowEnds, hfitp L le_rfl, Nat.zero_add]
  have hcount : ∀ m ≤ L, (rowEnds p L : Multiset ℕ).count m =
      diagonalSequence p.parts m + 1 - diagonalSequence p.parts (m + 1) := by
    intro m hm
    have h1 := countP_rowEnds p L (fun i hi => hfitp i hi.le) m
    have h2 := countP_rowEnds p L (fun i hi => hfitp i hi.le) (m + 1)
    have h3 := countP_le_eq (rowEnds p L : Multiset ℕ) m
    omega
  -- After the staircase the diagonal sequence does not increase.
  have hanti : ∀ m ∈ Icc q L, diagonalSequence p.parts (m + 1) ≤ diagonalSequence p.parts m := by
    intro m hm
    obtain ⟨hqm, hmL⟩ := mem_Icc.mp hm
    rcases eq_or_lt_of_le hmL with rfl | hmL'
    · rw [hL']
      exact (Nat.pos_of_ne_zero hL).le
    have hin := mem_of_le_of_le (vn_rowEnds p L) hx₀ hlastp (by omega) hmL'.le
    have h1 := hcount m hmL'.le
    have h2 : 0 < (rowEnds p L : Multiset ℕ).count m :=
      Multiset.count_pos.mpr (Multiset.mem_coe.mpr hin)
    omega
  ext m
  rw [Multiset.count_sum']
  by_cases hm : m ∈ Icc q L
  · rw [sum_eq_single m (fun j _ hj => by rw [Multiset.count_replicate, ite_eq_right hj])
      (fun h => absurd hm h), Multiset.count_replicate_self, hcount m (mem_Icc.mp hm).2]
    have := hanti m hm
    omega
  · rw [sum_eq_zero (fun j hj => by
      rw [Multiset.count_replicate, ite_eq_right (by rintro rfl; exact hm hj)])]
    rw [Multiset.count_eq_zero, Multiset.mem_coe]
    intro hin
    exact hm (mem_Icc.mpr (hmem m hin))

private theorem colLen_zero_eq_card_parts {n : ℕ} (β : Nat.Partition n) :
    (ofPartition β).colLen 0 = β.parts.card := by
  rw [← length_rowLens, ← coe_rowLens, Multiset.coe_card]

-- The zero rows contribute the fixed suffix `q, q + 1, …, L`.
private theorem drop_rowEnds_eq_range_iff {n : ℕ} (β : Nat.Partition n) {q L : ℕ} (hqL : q ≤ L) :
    (rowEnds β L).drop q = List.range' q (L + 1 - q) ↔ β.parts.card ≤ q := by
  constructor
  · intro h
    have hi : q < (rowEnds β L).length := by rw [length_rowEnds]; omega
    have hhead := congrArg List.head? h
    rw [List.drop_eq_getElem_cons hi, List.head?_cons, List.head?_range',
      ite_eq_right (by omega), Option.some.injEq, getElem_rowEnds] at hhead
    by_contra! hc
    have hpos := mem_iff_lt_rowLen.mp
      (mem_iff_lt_colLen.mpr (by simpa only [colLen_zero_eq_card_parts] using hc) :
        (q, 0) ∈ ofPartition β)
    omega
  · intro h
    apply List.ext_getElem (by rw [List.length_drop, length_rowEnds, List.length_range'])
    intro i _ _
    rw [List.getElem_drop, getElem_rowEnds, List.getElem_range'_1,
      rowLen_eq_zero (by rw [colLen_zero_eq_card_parts]; omega), Nat.zero_add]

/-! ### Partitions with exactly `k` parts -/

-- Past the last nonzero diagonal, every diagonal is empty.
private theorem diagonalSequence_eq_zero_of_lt {n : ℕ} {p : Nat.Partition n} {L : ℕ}
    (hL' : diagonalSequence p.parts (L + 1) = 0) {m : ℕ} (hm : L < m) :
    diagonalSequence p.parts m = 0 := by
  rw [diagonalSequence_eq, card_eq_zero, filter_eq_empty_iff]
  intro i hi hle
  have hi' := mem_range.mp hi
  by_cases hiL : i ≤ L
  · have := add_le_of_diagonalSequence hL' hiL
    omega
  · have := rowLen_eq_zero_of_diagonalSequence hL' (show L ≤ i by omega)
    omega

-- Row `i` is nonempty exactly when there are more than `i` parts.
private theorem pos_rowLen_iff {n : ℕ} (β : Nat.Partition n) (i : ℕ) :
    0 < (ofPartition β).rowLen i ↔ i < β.parts.card := by
  rw [← colLen_zero_eq_card_parts, ← mem_iff_lt_rowLen, mem_iff_lt_colLen]

-- A partition whose diagonal `L + 1` is empty has at most `L` parts.
private theorem card_parts_le_of_diagonalSequence {n : ℕ} {β : Nat.Partition n} {L : ℕ}
    (h : diagonalSequence β.parts (L + 1) = 0) : β.parts.card ≤ L := by
  by_contra! hc
  exact ((pos_rowLen_iff β L).mpr hc).ne' (rowLen_eq_zero_of_diagonalSequence h le_rfl)

-- The row-end letters of `p` are those of the rows before `k`, namely `b_m + 1` copies of each
-- `m < k` and `b_m` copies of each `m ≥ k`, and one copy of each of `k, …, L`.
private theorem rowEnds_eq_add_Icc {n : ℕ} (p : Nat.Partition n) (q L k : ℕ)
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) (hqk : q ≤ k) (hkL : k ≤ L) :
    (rowEnds p L : Multiset ℕ) =
      (∑ m ∈ Ico q k, Multiset.replicate
          (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1) + 1) m +
        ∑ m ∈ Icc k L, Multiset.replicate
          (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1)) m) + (Icc k L).val := by
  rw [rowEnds_eq_sum_replicate p q L hq hq' hL hL', ← Ico_add_one_right_eq_Icc q L,
    ← sum_Ico_consecutive _ hqk (show k ≤ L + 1 by omega), Ico_add_one_right_eq_Icc k L,
    ← sum_multiset_singleton (Icc k L),
    add_assoc (∑ m ∈ Ico q k, Multiset.replicate
      (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1) + 1) m),
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [Multiset.replicate_add, Multiset.replicate_one]

-- A partition of the class with exactly `k` parts has the suffix `k, …, L` of row ends, and the
-- end of its row `k - 1` is at least `k`. Removing the suffix and appending the letter `k + 1`
-- matches these partitions with the words ending at `k + 1`.
private theorem card_diagonalClass_filter_eq_ncard_words {n : ℕ} (p : Nat.Partition n)
    {L k : ℕ} (hL' : diagonalSequence p.parts (L + 1) = 0) (hk : 0 < k) (hkL : k ≤ L)
    (B : Multiset ℕ) (hB : (rowEnds p L : Multiset ℕ) = B + (Icc k L).val) :
    ((diagonalClass p).filter fun β => β.parts.card = k).card =
      (words (B + {k + 1}) (k + 1)).ncard := by
  let t := List.range' k (L + 1 - k)
  have ht : (t : Multiset ℕ) = (Icc k L).val := by
    have heq : t.toFinset = Icc k L := by
      ext m
      simp only [t, List.mem_toFinset, List.mem_range', Nat.one_mul, mem_Icc]
      exact ⟨fun ⟨i, _, _⟩ => by omega, fun h => ⟨m - k, by omega, by omega⟩⟩
    rw [← heq, List.toFinset_val, List.dedup_eq_self.mpr (by simp [t, List.nodup_range'])]
  rw [← ht] at hB
  have hlenB : B.card = k := by
    have h := congrArg Multiset.card hB
    simp only [Multiset.coe_card, length_rowEnds, Multiset.card_add, t, List.length_range'] at h
    omega
  have htlast : t.getLast? = some L := by
    rw [List.getLast?_eq_getElem?, show t.length - 1 = L - k by simp [t]; omega,
      List.getElem?_eq_getElem (by simp [t]; omega)]
    simp only [t, List.getElem_range'_1]
    congr 1
    omega
  have hthead : t.head? = some k := by
    change (List.range' k (L + 1 - k)).head? = some k
    rw [List.head?_range', ite_eq_right (by omega)]
  have htchain : Vn t := by
    apply List.isChain_iff_getElem.mpr
    intro i _
    simp only [t, List.getElem_range'_1]
    omega
  have hsplit (β : Nat.Partition n) (hβ : β.parts.card ≤ k) :
      (rowEnds β L).take k ++ t = rowEnds β L := by
    change (rowEnds β L).take k ++ List.range' k (L + 1 - k) = rowEnds β L
    rw [← (drop_rowEnds_eq_range_iff β hkL).mpr hβ, List.take_append_drop]
  have hlastTake (β : Nat.Partition n) : ((rowEnds β L).take k).getLast? =
      some ((ofPartition β).rowLen (k - 1) + (k - 1)) := by
    rw [List.getLast?_take, ite_eq_right hk.ne',
      List.getElem?_eq_getElem (by rw [length_rowEnds]; omega), Option.some_or, getElem_rowEnds]
  have hb := rowEnds_bijOn p L hL'
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun β _ => (rowEnds β L).take k ++ [k + 1])
  · intro β hβ
    obtain ⟨hβ, hcard⟩ := mem_filter.mp hβ
    obtain ⟨hcoe, hv, _⟩ := hb.mapsTo hβ
    have he := congrArg (fun w : List ℕ => (w : Multiset ℕ)) (hsplit β hcard.le)
    rw [← Multiset.coe_add, hcoe, hB, add_left_inj] at he
    have hrow : 0 < (ofPartition β).rowLen (k - 1) := (pos_rowLen_iff β (k - 1)).mpr (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [← Multiset.coe_add, he, Multiset.coe_singleton]
    · refine (hv.take k).append (List.isChain_singleton _) ?_
      intro x hx y hy
      rw [hlastTake β, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      omega
    · simp
  · intro β γ hβ hγ heq
    obtain ⟨hβ, hβk⟩ := mem_filter.mp hβ
    obtain ⟨hγ, hγk⟩ := mem_filter.mp hγ
    apply hb.injOn hβ hγ
    change rowEnds β L = rowEnds γ L
    rw [← hsplit β hβk.le, ← hsplit γ hγk.le, (List.append_left_inj _).mp heq]
  · rintro w ⟨hcoe, hv, hlast⟩
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [← Multiset.coe_add, Multiset.coe_singleton, add_left_inj] at hcoe
    have hulen : u.length = k := by rw [← Multiset.coe_card, hcoe, hlenB]
    obtain ⟨hvu, -, hjoin⟩ := List.isChain_append.mp hv
    obtain ⟨x, hx⟩ : ∃ x, u.getLast? = some x := Option.ne_none_iff_exists'.mp fun h => by
      rw [List.getLast?_eq_none_iff] at h
      rw [h, List.length_nil] at hulen
      omega
    have hxk : k ≤ x := by
      have := hjoin x hx (k + 1) rfl
      omega
    have hchain : Vn (u ++ t) := by
      apply hvu.append htchain
      intro x' hx' y hy
      rw [hx, Option.mem_def, Option.some.injEq] at hx'
      rw [hthead, Option.mem_def, Option.some.injEq] at hy
      omega
    obtain ⟨β, hβ, hends⟩ := hb.surjOn (a := u ++ t)
      ⟨by rw [← Multiset.coe_add, hcoe, hB], hchain, by simp [List.getLast?_append, htlast]⟩
    change rowEnds β L = u ++ t at hends
    have hle : β.parts.card ≤ k := (drop_rowEnds_eq_range_iff β hkL).mp (by
      rw [hends, List.drop_left' hulen])
    have hge : k ≤ β.parts.card := by
      have h1 := hlastTake β
      rw [hends, List.take_left' hulen, hx, Option.some.injEq] at h1
      have h2 := (pos_rowLen_iff β (k - 1)).mp (by omega)
      omega
    exact ⟨β, mem_filter.mpr ⟨hβ, le_antisymm hle hge⟩, by rw [hends, List.take_left' hulen]⟩

/-! ### Counting the words -/

-- Delete the letters `a, …, a + r - 1` in turn from words that end above all of them.
private theorem ncard_words_peel_Ico (r : ℕ) : ∀ (a : ℕ) (c : ℕ → ℕ) (H : Multiset ℕ)
    (top : ℕ), (∀ x ∈ H, a + r ≤ x) → a + r ≤ top → H.count (a + r) = c (a + r) →
    (words (∑ m ∈ Ico a (a + r), Multiset.replicate (c m) m + H) top).ncard =
      (words H top).ncard * ∏ m ∈ Ico a (a + r), (comps (c m) (c (m + 1))).ncard := by
  induction r with
  | zero =>
    intro a c H top _ _ _
    simp
  | succ r ih =>
    intro a c H top hH htop hcount
    have hIco : Ico a (a + (r + 1)) = insert a (Ico (a + 1) (a + 1 + r)) := by
      ext m
      simp only [mem_insert, mem_Ico]
      omega
    have hF : ∀ x ∈ ∑ m ∈ Ico (a + 1) (a + 1 + r), Multiset.replicate (c m) m + H,
        a + 1 ≤ x := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · obtain ⟨m, hm, hxm⟩ := Multiset.mem_sum.mp hx
        rw [Multiset.eq_of_mem_replicate hxm]
        exact (mem_Ico.mp hm).1
      · have := hH x hx
        omega
    have hcountF :
        (∑ m ∈ Ico (a + 1) (a + 1 + r), Multiset.replicate (c m) m + H).count (a + 1) =
          c (a + 1) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simpa using hcount
      · rw [Multiset.count_add, Multiset.count_sum', sum_eq_single (a + 1)]
        · rw [Multiset.count_replicate_self,
            Multiset.count_eq_zero.mpr fun hx => by have := hH _ hx; omega, Nat.add_zero]
        · intro m _ hm
          rw [Multiset.count_replicate, ite_eq_right hm]
        · intro h
          exact absurd (mem_Ico.mpr ⟨le_rfl, by omega⟩) h
    rw [hIco, sum_insert (by simp), prod_insert (by simp),
      add_assoc (Multiset.replicate (c a) a), ncard_words_peel a (c a) top _ (by omega) hF,
      hcountF, ih (a + 1) c H top (fun x hx => by have := hH x hx; omega) (by omega)
        (by rw [show a + 1 + r = a + (r + 1) by omega]; exact hcount)]
    ring

-- The block counts: below `k - 1` both neighbours carry an extra copy, and at `k - 1` the
-- `b_k` letters `k` give the blocks, so there are none when `b_k = 0`.
private theorem prod_ncard_comps {q j : ℕ} (hqj : q ≤ j) (b c : ℕ → ℕ)
    (hc : ∀ m ≤ j, c m = b m + 1) (hcj : c (j + 1) = b (j + 1)) :
    ∏ m ∈ Ico q (j + 1), (comps (c m) (c (m + 1))).ncard =
      (b j + b (j + 1)).choose (b j + 1) *
        ∏ m ∈ Ico q j, (b m + b (m + 1) + 1).choose (b m + 1) := by
  rw [prod_Ico_succ_top hqj, mul_comm, hc j le_rfl, hcj]
  congr 1
  · rcases Nat.eq_zero_or_pos (b (j + 1)) with h0 | hpos
    · have hempty : comps (b j + 1) 0 = ∅ := by
        ext g
        simp only [comps, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hlen
        rw [List.length_eq_zero_iff.mp hlen]
        simp
      rw [h0, hempty, Set.ncard_empty, Nat.add_zero, Nat.choose_succ_self]
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hi, ncard_comps i (b j + 1)]
      congr 1
      omega
  · apply prod_congr rfl
    intro m hm
    have hm' := mem_Ico.mp hm
    rw [hc m (by omega), hc (m + 1) (by omega), ncard_comps (b (m + 1)) (b m + 1)]
    congr 1
    omega

-- The count of the words for `k = j + 1`: delete the letters `q, …, j`, then remove the final
-- letter `j + 2` from an arrangement of letters at least `j + 1`.
private theorem ncard_words_eq {q j L : ℕ} (hqj : q ≤ j) (hjL : j + 1 ≤ L) (b : ℕ → ℕ) :
    (words (∑ m ∈ Ico q (j + 1), Multiset.replicate (b m + 1) m +
        ∑ m ∈ Icc (j + 1) L, Multiset.replicate (b m) m + {j + 1 + 1}) (j + 1 + 1)).ncard =
      (b j + b (j + 1)).choose (b j + 1) *
        (∏ i ∈ Ico q j, (b i + b (i + 1) + 1).choose (b i + 1)) *
        ∏ i ∈ Ico (j + 1) L, (b i + b (i + 1)).choose (b i) := by
  set c : ℕ → ℕ := fun m => if m ≤ j then b m + 1 else b m with hcdef
  have hc : ∀ m ≤ j, c m = b m + 1 := fun m hm => by simp [hcdef, hm]
  have hcj : c (j + 1) = b (j + 1) := by simp [hcdef]
  set G := ∑ m ∈ Icc (j + 1) L, Multiset.replicate (b m) m with hGdef
  have hG : ∀ x ∈ G, j + 1 ≤ x := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := Multiset.mem_sum.mp hx
    rw [Multiset.eq_of_mem_replicate hxm]
    exact (mem_Icc.mp hm).1
  have hA : ∑ m ∈ Ico q (j + 1), Multiset.replicate (b m + 1) m =
      ∑ m ∈ Ico q (q + (j + 1 - q)), Multiset.replicate (c m) m := by
    rw [show q + (j + 1 - q) = j + 1 by omega]
    exact sum_congr rfl fun m hm => by rw [hc m (by have := (mem_Ico.mp hm).2; omega)]
  have hcount : (G + {j + 1 + 1}).count (q + (j + 1 - q)) = c (q + (j + 1 - q)) := by
    rw [show q + (j + 1 - q) = j + 1 by omega, hcj, Multiset.count_add, hGdef,
      Multiset.count_sum', sum_eq_single (j + 1)]
    · simp
    · intro m _ hm
      rw [Multiset.count_replicate, ite_eq_right hm]
    · intro h
      exact absurd (mem_Icc.mpr ⟨le_rfl, hjL⟩) h
  rw [hA, add_assoc, ncard_words_peel_Ico (j + 1 - q) q c (G + {j + 1 + 1}) (j + 1 + 1)
      (fun x hx => by
        rcases Multiset.mem_add.mp hx with hx | hx
        · have := hG x hx
          omega
        · rw [Multiset.mem_singleton.mp hx]
          omega)
      (by omega) hcount,
    show q + (j + 1 - q) = j + 1 by omega, prod_ncard_comps hqj b c hc hcj,
    ← ncard_freeWords_eq_words (j + 1) G hG]
  have hfree := ncard_freeWords (L - (j + 1)) (j + 1) b
  rw [show j + 1 + (L - (j + 1)) = L by omega, ← hGdef] at hfree
  rw [hfree]
  ring

end card_diagonalClass_filter_card_parts_eq_of_lt

open card_diagonalClass_filter_card_parts_eq_of_lt Finset in
/-- **Partitions in a diagonal class with more parts than the initial staircase.** Let $\alpha$
be a partition of $n$ with diagonal sequence $\delta(\alpha) = (d_j)_{j \ge 1}$, set $d_0 = 0$,
and let $q, L \ge 0$ be integers with $d_j = j$ for all $1 \le j \le q$, $d_{q+1} \ne q + 1$,
$d_L \ne 0$ and $d_{L+1} = 0$. Put $b_i = \max(d_i - d_{i+1}, 0)$. Then for every $k > q$ the
number of partitions of $n$ with exactly $k$ parts whose diagonal sequence equals
$\delta(\alpha)$ is
$$\binom{b_{k-1} + b_k}{b_{k-1} + 1} \prod_{i=q}^{k-2} \binom{b_i + b_{i+1} + 1}{b_i + 1}
\prod_{i=k}^{L-1} \binom{b_i + b_{i+1}}{b_i}.$$

For $k > L$ both sides are $0$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 9. -/
public theorem card_diagonalClass_filter_card_parts_eq_of_lt {n : ℕ}
    (p : Nat.Partition n) (q L k : ℕ)
    (hq : ∀ j ∈ Finset.Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) (hk : q < k) :
    ((diagonalClass p).filter fun β => β.parts.card = k).card =
      ((diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k) +
            (diagonalSequence p.parts k - diagonalSequence p.parts (k + 1))).choose
          (diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k + 1) *
        (∏ i ∈ Finset.Ico q (k - 1),
          ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
              (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2)) + 1).choose
            (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1) + 1)) *
        ∏ i ∈ Finset.Ico k L,
          ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
              (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2))).choose
            (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) := by
  by_cases hkL : k ≤ L
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, card_diagonalClass_filter_eq_ncard_words p hL' (Nat.succ_pos j) hkL _
      (rowEnds_eq_add_Icc p q L (j + 1) hq hq' hL hL' hk.le hkL),
      ncard_words_eq (by omega) hkL
        (fun m => diagonalSequence p.parts m - diagonalSequence p.parts (m + 1))]
  · have hzero : ((diagonalClass p).filter fun β => β.parts.card = k) = ∅ := by
      rw [filter_eq_empty_iff]
      intro β hβ hcard
      have h := card_parts_le_of_diagonalSequence (L := L) (β := β)
        (by rw [mem_diagonalClass_iff.mp hβ]; exact hL')
      omega
    rw [hzero, card_empty, diagonalSequence_eq_zero_of_lt hL' (show L < k by omega),
      diagonalSequence_eq_zero_of_lt hL' (show L < k + 1 by omega)]
    simp

end MetaMathlibExt
