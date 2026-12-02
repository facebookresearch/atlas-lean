/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Metric
import CSLibExt.Bioinformatics.Filtering.QGramLemma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Filter

/-!
# k-mer spectrum bound for semi-global edit distance

Strings are lists over an alphabet `α` with decidable equality, and their `k`-mers are their
windows of `k` consecutive letters, one for each offset `i` with `i + k ≤ |s|`
(`DeBruijn.kmers`). The `k`-mer spectrum `spectrum k s` of a string `s` is the integer vector
indexed by the words `w : Fin k → α` whose entry at `w` counts the occurrences of `w` among these
windows. For an integer vector `v` indexed by a finite type, `pos v` is the sum of its positive
entries and `neg v` the sum of its negative entries. The edit distance is the unit-cost
Levenshtein distance returned by `Cslib.Algorithms.Lean.editDistance`, and a substring is a
contiguous one (`List.IsInfix`, written `s₁ <:+: s₂`).

Ghodsi, Liu and Pop compare the spectra of two sequences to discard, before any dynamic
programming, a pair that cannot align within `d` edits: a substitution, an insertion or a deletion
touches at most `k` windows, so `d` edits change the spectrum by at most `k d` in each direction,
and every window of a substring is a window of the whole string.

## Main results

The spectrum results take a finite alphabet (`Fintype α`).

* `pos_spectrum`: if `k ≤ |s|`, then `pos (spectrum k s) = |s| - k + 1`; also
  `neg_spectrum`: `neg (spectrum k s) = 0`.
* `pos_spectrum_sub_le`, `le_neg_spectrum_sub` (Observation 1): for `k ≥ 1`,
  `pos (spectrum k s₁ - spectrum k s₂) ≤ k d` and `-(k d) ≤ neg (spectrum k s₁ - spectrum k s₂)`,
  where `d` is the edit distance from `s₁` to `s₂`.
* `neg_spectrum_sub_eq_zero_of_isInfix` (Observation 2): if `s₁` is a substring of `s₂`, then
  `neg (spectrum k s₂ - spectrum k s₁) = 0` for every `k`.
* `pos_spectrum_sub_le_of_isInfix` (Lemma 1): for `k ≥ 1`, if `s*` is a substring of `s₂`, then
  `pos (spectrum k s₁ - spectrum k s₂) ≤ k d`, where `d` is the edit distance from `s₁` to `s*`.
* `not_exists_isInfix_editDistance_le` (the filter): if
  `pos (spectrum k q - spectrum k s) > k d` for some `k ≥ 1`, then every substring of `s` is at
  edit distance more than `d` from `q`: no semi-global alignment of `q` into `s` has edit
  distance at most `d`.
* `not_exists_isInfix_editDistance_le_of_sum`: the filter on a group: if
  `pos (spectrum k q - ∑ i ∈ T, spectrum k (S i)) > k d` for some `k ≥ 1`, then no string `S i`
  with `i ∈ T` holds a substring at edit distance at most `d` from `q`.
* `semiGlobal_spectrum_bound`: the first five together.

## Implementation notes

The bounds need `k ≥ 1`: every string `s` has `|s| + 1` empty windows, so for `k = 0` deleting
a letter changes the spectrum by one while `k d = 0`. Observation 2 holds for every `k`. The
count `|s| - k + 1` is for `k ≤ |s|`: a string shorter than `k` has no window and spectrum `0`,
while `|s| - k + 1 < 0` once `k > |s| + 1`. The finiteness of `α` is used only to sum over the
words of length `k`.

`pos (spectrum k s₁ - spectrum k s₂)` is the number of windows of `s₁`, counted with
multiplicity, that the windows of `s₂` do not account for: the size of the multiset difference
of the two multisets of windows (`pos_spectrum_sub_eq_card`, and `neg_spectrum_sub_eq_neg_card`
for `neg`). An optimal edit script from `s₁` to `s₂`
(`editDistance_script_applies`) passes through intermediate strings, each obtained from the
previous one by one unit-cost step. A substitution is a Hamming-distance-one change, and the
`q`-gram lemma (`QGramLemma.sub_add_one_le_card_qGram_eq_add_mul`) shows that it spoils at most
`k` aligned windows. For an insertion or a deletion between `u` and `v`, both strings contain
the windows of `u` and those of `v` (`k ≥ 1`), and each has at most `k` windows besides. The
size of a multiset difference satisfies the triangle inequality, which adds up the steps; the
edit distance is symmetric (`editDistance_comm`), which gives the bound on `neg`.

A semi-global alignment of `q` into `s` aligns all of `q` with a substring of `s`, with free end
gaps in `s`; its least unit cost is the least edit distance from `q` to a substring of `s`, so
the filter is stated with substrings and `editDistance` directly.

## References

* M. Ghodsi, B. Liu and M. Pop, *DNACLUST: accurate and efficient clustering of phylogenetic
  marker genes*, BMC Bioinformatics 12 (2011), 271, section "Word-based Filter":
  Observations 1 and 2, Lemma 1 and the filter stated after it.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Filtering.KmerSpectrumFilter

open Finset
open Cslib.Algorithms.Lean (editDistance EditScript EditStep editDistance_script_applies
  editDistance_script_cost editDistance_comm)
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open Cslib.Bioinformatics.Filtering.QGramLemma (qGram qGram_apply
  sub_add_one_le_card_qGram_eq_add_mul)

variable {α : Type*}

/-- **The k-mer spectrum of a string.** For a natural number $k$ and a string
$s = s_0 s_1 \cdots s_{n-1}$, a list over a type $\alpha$ with decidable equality, the $k$-mer
spectrum of $s$ is the integer vector indexed by the words $w$ of length $k$ over $\alpha$ (maps
$\{0, \dots, k - 1\} \to \alpha$) whose entry at $w$ is the number of occurrences of $w$ in $s$:
the number of offsets $i$ with $i + k \le n$ at which the window $s_i s_{i+1} \cdots s_{i+k-1}$ of
$s$ is $w$.

Source: M. Ghodsi, B. Liu and M. Pop, BMC Bioinformatics 12 (2011), 271, section "Word-based
Filter". -/
def spectrum [DecidableEq α] (k : ℕ) (s : List α) (w : Fin k → α) : ℤ :=
  Multiset.count (List.ofFn w) (kmers k s : Multiset (List α))

-- The sum of the positive entries of an integer vector `v` indexed by a finite type.
def pos {ι : Type*} [Fintype ι] (v : ι → ℤ) : ℤ :=
  ∑ i, max (v i) 0

-- The sum of the negative entries of an integer vector `v` indexed by a finite type.
def neg {ι : Type*} [Fintype ι] (v : ι → ℤ) : ℤ :=
  ∑ i, min (v i) 0

-- The `k`-mers of `s`, as a multiset.
local notation "𝒦" k:max s:max => Multiset.ofList (kmers k s)

theorem spectrum_nonneg [DecidableEq α] (k : ℕ) (s : List α) (w : Fin k → α) :
    0 ≤ spectrum k s w :=
  Int.natCast_nonneg _

/-! ### The windows of a concatenation -/

private lemma length_of_mem_kmers {k : ℕ} {s w : List α} (hw : w ∈ kmers k s) :
    w.length = k := by
  simp only [kmers, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  simp only [List.length_take, List.length_drop]
  omega

private lemma card_kmers (k : ℕ) (s : List α) : Multiset.card (𝒦 k s) = s.length + 1 - k := by
  simp [kmers]

-- The windows of `u ++ v` that start early enough to end inside `u` are the windows of `u`.
private lemma take_kmers_append (k : ℕ) (u v : List α) :
    (kmers k (u ++ v)).take (u.length + 1 - k) = kmers k u := by
  apply List.ext_getElem
  · simp only [kmers, List.length_take, List.length_map, List.length_range, List.length_append]
    omega
  · intro i h₁ h₂
    simp only [kmers, List.length_map, List.length_range] at h₂
    simp only [kmers, List.getElem_take, List.getElem_map, List.getElem_range]
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

-- The windows of `u ++ v` that start inside `v` are the windows of `v`.
private lemma drop_kmers_append (k : ℕ) (u v : List α) :
    (kmers k (u ++ v)).drop u.length = kmers k v := by
  apply List.ext_getElem
  · simp only [kmers, List.length_drop, List.length_map, List.length_range, List.length_append]
    omega
  · intro i h₁ h₂
    simp only [kmers, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]

private lemma kmers_le_append_left (k : ℕ) (u v : List α) : 𝒦 k u ≤ 𝒦 k (u ++ v) := by
  rw [← take_kmers_append k u v]
  exact Multiset.coe_le.mpr (List.take_sublist _ _).subperm

private lemma kmers_le_append_right (k : ℕ) (u v : List α) : 𝒦 k v ≤ 𝒦 k (u ++ v) := by
  rw [← drop_kmers_append k u v]
  exact Multiset.coe_le.mpr (List.drop_sublist _ _).subperm

-- For `k ≥ 1` the windows of `u` and those of `v` are different windows of `u ++ v`.
private lemma kmers_add_le {k : ℕ} (hk : 0 < k) (u v : List α) :
    𝒦 k u + 𝒦 k v ≤ 𝒦 k (u ++ v) := by
  rw [← take_kmers_append k u v, ← drop_kmers_append k u v, Multiset.coe_add]
  have h := (List.take_sublist_take_left (l := kmers k (u ++ v))
    (show u.length + 1 - k ≤ u.length by omega)).append
      (List.Sublist.refl ((kmers k (u ++ v)).drop u.length))
  rw [List.take_append_drop] at h
  exact Multiset.coe_le.mpr h.subperm

private lemma kmers_le_of_isInfix (k : ℕ) {s t : List α} (h : s <:+: t) : 𝒦 k s ≤ 𝒦 k t := by
  obtain ⟨p, q, rfl⟩ := h
  rw [List.append_assoc]
  exact (kmers_le_append_left k s q).trans (kmers_le_append_right k p (s ++ q))

/-! ### One edit changes at most `k` windows -/

private lemma card_sub_le_of_le {β : Type*} [DecidableEq β] {A B P : Multiset β} (hA : P ≤ A)
    (hB : P ≤ B) : Multiset.card (A - B) ≤ Multiset.card A - Multiset.card P := by
  rw [← Multiset.card_sub hA]
  exact Multiset.card_le_card (tsub_le_tsub_left hB A)

private lemma card_sub_le_add {β : Type*} [DecidableEq β] (A B C : Multiset β) :
    Multiset.card (A - C) ≤ Multiset.card (A - B) + Multiset.card (B - C) := by
  rw [← Multiset.card_add]
  exact Multiset.card_le_card tsub_le_tsub_add_tsub

private lemma kmers_add_le_cons {k : ℕ} (hk : 0 < k) (u v : List α) (a : α) :
    𝒦 k u + 𝒦 k v ≤ 𝒦 k (u ++ a :: v) :=
  (add_le_add le_rfl (kmers_le_append_right k [a] v)).trans (kmers_add_le hk u (a :: v))

-- Deleting a letter loses at most the `k` windows that contain it.
private lemma card_kmers_sub_delete [DecidableEq α] {k : ℕ} (hk : 0 < k) (u v : List α)
    (a : α) : Multiset.card (𝒦 k (u ++ a :: v) - 𝒦 k (u ++ v)) ≤ k := by
  refine (card_sub_le_of_le (kmers_add_le_cons hk u v a) (kmers_add_le hk u v)).trans ?_
  simp only [Multiset.card_add, card_kmers, List.length_append, List.length_cons]
  omega

-- Inserting a letter loses at most the `k - 1` windows that span the insertion point.
private lemma card_kmers_sub_insert [DecidableEq α] {k : ℕ} (hk : 0 < k) (u v : List α)
    (a : α) : Multiset.card (𝒦 k (u ++ v) - 𝒦 k (u ++ a :: v)) ≤ k := by
  refine (card_sub_le_of_le (kmers_add_le hk u v) (kmers_add_le_cons hk u v a)).trans ?_
  simp only [Multiset.card_add, card_kmers, List.length_append]
  omega

-- The windows of `List.ofFn x` are the `q`-grams of `x`.
private lemma kmers_ofFn {n : ℕ} (x : Fin n → α) (k : ℕ) :
    kmers k (List.ofFn x) = List.ofFn fun i : Fin (n + 1 - k) => List.ofFn (qGram x k i) := by
  apply List.ext_getElem
  · simp [kmers]
  · intro i h₁ h₂
    simp only [List.length_ofFn] at h₂
    simp only [kmers, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro j hj₁ hj₂
      simp [qGram_apply]

private lemma card_map_sub_map_le {ι β : Type*} [Fintype ι] [DecidableEq β] (F G : ι → β) :
    Multiset.card ((univ : Finset ι).val.map F - (univ : Finset ι).val.map G) ≤
      #{i | ¬F i = G i} := by
  have hmap : ((univ : Finset ι).val.filter fun i => F i = G i).map F =
      ((univ : Finset ι).val.filter fun i => F i = G i).map G :=
    Multiset.map_congr rfl fun i hi => (Multiset.mem_filter.mp hi).2
  calc Multiset.card ((univ : Finset ι).val.map F - (univ : Finset ι).val.map G)
      = Multiset.card (((univ : Finset ι).val.filter fun i => ¬F i = G i).map F -
          ((univ : Finset ι).val.filter fun i => ¬F i = G i).map G) := by
        conv_lhs => rw [← Multiset.filter_add_not (fun i => F i = G i) (univ : Finset ι).val,
          Multiset.map_add, Multiset.map_add, hmap, add_tsub_add_eq_tsub_left]
    _ ≤ Multiset.card (((univ : Finset ι).val.filter fun i => ¬F i = G i).map F) :=
        Multiset.card_le_card tsub_le_self
    _ = #{i | ¬F i = G i} := by rw [Multiset.card_map]; rfl

-- The `q`-gram lemma: for words at Hamming distance at most `d`, at most `d k` windows of the
-- first are missing from the second.
private lemma card_kmers_ofFn_sub_le [DecidableEq α] {n d : ℕ} (k : ℕ) {x y : Fin n → α}
    (hxy : hammingDist x y ≤ d) :
    Multiset.card (𝒦 k (List.ofFn x) - 𝒦 k (List.ofFn y)) ≤ d * k := by
  rw [kmers_ofFn, kmers_ofFn, ← Fin.univ_val_map, ← Fin.univ_val_map]
  refine (card_map_sub_map_le _ _).trans ?_
  simp only [List.ofFn_inj]
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1 - k))))
    fun i => qGram x k i = qGram y k i
  rw [card_univ, Fintype.card_fin] at hsplit
  by_cases hkn : k ≤ n
  · have h := sub_add_one_le_card_qGram_eq_add_mul hkn hxy
    omega
  · omega

-- Substituting a letter loses at most the `k` windows that contain it.
private lemma card_kmers_sub_substitute [DecidableEq α] (k : ℕ) (u v : List α) (a b : α) :
    Multiset.card (𝒦 k (u ++ a :: v) - 𝒦 k (u ++ b :: v)) ≤ k := by
  have hlen : (u ++ b :: v).length = (u ++ a :: v).length := by simp
  have hxy : hammingDist (fun i : Fin (u ++ a :: v).length => (u ++ a :: v)[i.val])
      (fun i : Fin (u ++ a :: v).length => (u ++ b :: v)[i.val]'(i.2.trans_eq hlen.symm)) ≤ 1 := by
    unfold hammingDist
    refine (card_le_card fun i hi => ?_).trans
      (card_singleton (⟨u.length, by simp⟩ : Fin (u ++ a :: v).length)).le
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [mem_singleton]
    by_contra hne
    apply hi
    have hne' : (i : ℕ) ≠ u.length := fun h => hne (Fin.ext h)
    simp only [List.getElem_append]
    split_ifs with h
    · rfl
    · simp only [List.getElem_cons, show (i : ℕ) - u.length ≠ 0 by omega, dite_false]
  have hy : (List.ofFn fun i : Fin (u ++ a :: v).length =>
      (u ++ b :: v)[i.val]'(i.2.trans_eq hlen.symm)) = u ++ b :: v :=
    List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i h₁ h₂ => by rw [List.getElem_ofFn]
  have h := card_kmers_ofFn_sub_le k hxy
  rwa [List.ofFn_getElem, hy, one_mul] at h

/-! ### Edit scripts -/

-- Along an edit script, each unit-cost step changes at most `k` windows.
private lemma card_kmers_sub_le_of_apply [DecidableEq α] {k : ℕ} (hk : 0 < k) :
    ∀ (script : EditScript α) (x y p : List α), script.apply? x = some y →
      Multiset.card (𝒦 k (p ++ x) - 𝒦 k (p ++ y)) ≤ k * EditScript.cost script := by
  intro script
  induction script with
  | nil =>
    intro x y p h
    cases x with
    | nil =>
      simp only [EditScript.apply?, Option.some.injEq] at h
      subst h
      simp
    | cons c x => simp [EditScript.apply?] at h
  | cons step script ih =>
    intro x y p h
    cases step with
    | keep a =>
      cases x with
      | nil => simp [EditScript.apply?] at h
      | cons c x =>
        simp only [EditScript.apply?] at h
        split_ifs at h with hac
        obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [beq_iff_eq] at hac
        subst hac
        simpa [EditScript.cost, EditStep.cost] using ih x y' (p ++ [a]) hy'
    | delete a =>
      cases x with
      | nil => simp [EditScript.apply?] at h
      | cons c x =>
        simp only [EditScript.apply?] at h
        split_ifs at h with hac
        rw [beq_iff_eq] at hac
        subst hac
        calc Multiset.card (𝒦 k (p ++ a :: x) - 𝒦 k (p ++ y))
            ≤ Multiset.card (𝒦 k (p ++ a :: x) - 𝒦 k (p ++ x)) +
                Multiset.card (𝒦 k (p ++ x) - 𝒦 k (p ++ y)) := card_sub_le_add _ _ _
          _ ≤ k + k * EditScript.cost script :=
              add_le_add (card_kmers_sub_delete hk p x a) (ih x y p h)
          _ = k * EditScript.cost (.delete a :: script) := by
              simp only [EditScript.cost, EditStep.cost]
              ring
    | insert b =>
      simp only [EditScript.apply?] at h
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp h
      calc Multiset.card (𝒦 k (p ++ x) - 𝒦 k (p ++ b :: y'))
          ≤ Multiset.card (𝒦 k (p ++ x) - 𝒦 k (p ++ b :: x)) +
              Multiset.card (𝒦 k (p ++ b :: x) - 𝒦 k (p ++ b :: y')) := card_sub_le_add _ _ _
        _ ≤ k + k * EditScript.cost script := by
            refine add_le_add (card_kmers_sub_insert hk p x b) ?_
            simpa using ih x y' (p ++ [b]) hy'
        _ = k * EditScript.cost (.insert b :: script) := by
            simp only [EditScript.cost, EditStep.cost]
            ring
    | substitute a b =>
      cases x with
      | nil => simp [EditScript.apply?] at h
      | cons c x =>
        simp only [EditScript.apply?] at h
        split_ifs at h with hac
        obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [beq_iff_eq] at hac
        subst hac
        calc Multiset.card (𝒦 k (p ++ a :: x) - 𝒦 k (p ++ b :: y'))
            ≤ Multiset.card (𝒦 k (p ++ a :: x) - 𝒦 k (p ++ b :: x)) +
                Multiset.card (𝒦 k (p ++ b :: x) - 𝒦 k (p ++ b :: y')) :=
              card_sub_le_add _ _ _
          _ ≤ k + k * EditScript.cost script := by
              refine add_le_add (card_kmers_sub_substitute k p x a b) ?_
              simpa using ih x y' (p ++ [b]) hy'
          _ = k * EditScript.cost (.substitute a b :: script) := by
              simp only [EditScript.cost, EditStep.cost]
              ring

private lemma card_kmers_sub_le_editDistance [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (s t : List α) :
    Multiset.card (𝒦 k s - 𝒦 k t) ≤ k * (editDistance s t).ret.distance := by
  rw [← editDistance_script_cost]
  simpa using card_kmers_sub_le_of_apply hk _ s t [] (editDistance_script_applies s t)

/-! ### Spectra -/

private lemma sum_count_ofFn [Fintype α] [DecidableEq α] {k : ℕ} (N : Multiset (List α))
    (hN : ∀ l ∈ N, l.length = k) :
    ∑ w : Fin k → α, N.count (List.ofFn w) = Multiset.card N := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons a N ih =>
    have ha : a.length = k := hN a (Multiset.mem_cons_self a N)
    rw [Multiset.card_cons, ← ih fun l hl => hN l (Multiset.mem_cons_of_mem hl)]
    simp only [Multiset.count_cons, sum_add_distrib]
    congr 1
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin k → α, List.ofFn w₀ = a :=
      ⟨fun i => a[i.val]'(by omega), List.ext_getElem (by simp [ha]) (by simp)⟩
    rw [← hw₀]
    simp only [List.ofFn_inj, sum_ite_eq', mem_univ, ite_true]

-- `pos` of a difference of spectra counts the windows of `s`, with multiplicity, that the windows
-- of `t` do not account for.
theorem pos_spectrum_sub_eq_card [Fintype α] [DecidableEq α] (k : ℕ) (s t : List α) :
    pos (spectrum k s - spectrum k t) = Multiset.card (𝒦 k s - 𝒦 k t) := by
  have hN : ∀ l ∈ 𝒦 k s - 𝒦 k t, l.length = k := fun l hl =>
    length_of_mem_kmers (Multiset.mem_coe.mp (Multiset.mem_of_le tsub_le_self hl))
  rw [pos, ← sum_count_ofFn _ hN, Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [spectrum, Pi.sub_apply, Multiset.count_sub]
  omega

-- `neg` of a difference of spectra is minus the number of windows of `t` that the windows of `s`
-- do not account for.
theorem neg_spectrum_sub_eq_neg_card [Fintype α] [DecidableEq α] (k : ℕ) (s t : List α) :
    neg (spectrum k s - spectrum k t) = -(Multiset.card (𝒦 k t - 𝒦 k s) : ℤ) := by
  have hN : ∀ l ∈ 𝒦 k t - 𝒦 k s, l.length = k := fun l hl =>
    length_of_mem_kmers (Multiset.mem_coe.mp (Multiset.mem_of_le tsub_le_self hl))
  rw [neg, ← sum_count_ofFn _ hN, Nat.cast_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun w _ => ?_
  simp only [spectrum, Pi.sub_apply, Multiset.count_sub]
  omega

private lemma pos_spectrum_eq_card [Fintype α] [DecidableEq α] (k : ℕ) (s : List α) :
    pos (spectrum k s) = (s.length + 1 - k : ℕ) := by
  rw [pos, ← card_kmers,
    ← sum_count_ofFn _ fun l hl => length_of_mem_kmers (Multiset.mem_coe.mp hl), Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [spectrum]
  omega

theorem pos_spectrum [Fintype α] [DecidableEq α] {k : ℕ} {s : List α} (hk : k ≤ s.length) :
    pos (spectrum k s) = s.length - k + 1 := by
  rw [pos_spectrum_eq_card]
  omega

theorem neg_spectrum [Fintype α] [DecidableEq α] (k : ℕ) (s : List α) :
    neg (spectrum k s) = 0 :=
  sum_eq_zero fun w _ => by simp [spectrum]

-- Observation 1, the bound on `pos`.
theorem pos_spectrum_sub_le [Fintype α] [DecidableEq α] {k : ℕ} (hk : 0 < k) (s₁ s₂ : List α) :
    pos (spectrum k s₁ - spectrum k s₂) ≤ k * (editDistance s₁ s₂).ret.distance := by
  rw [pos_spectrum_sub_eq_card]
  exact_mod_cast card_kmers_sub_le_editDistance hk s₁ s₂

-- Observation 1, the bound on `neg`.
theorem le_neg_spectrum_sub [Fintype α] [DecidableEq α] {k : ℕ} (hk : 0 < k) (s₁ s₂ : List α) :
    -(k * (editDistance s₁ s₂).ret.distance : ℤ) ≤ neg (spectrum k s₁ - spectrum k s₂) := by
  rw [neg_spectrum_sub_eq_neg_card, neg_le_neg_iff, editDistance_comm]
  exact_mod_cast card_kmers_sub_le_editDistance hk s₂ s₁

-- Observation 2.
theorem neg_spectrum_sub_eq_zero_of_isInfix [Fintype α] [DecidableEq α] (k : ℕ) {s₁ s₂ : List α}
    (h : s₁ <:+: s₂) : neg (spectrum k s₂ - spectrum k s₁) = 0 := by
  rw [neg_spectrum_sub_eq_neg_card, tsub_eq_zero_of_le (kmers_le_of_isInfix k h)]
  simp

-- Lemma 1, the semi-global bound.
theorem pos_spectrum_sub_le_of_isInfix [Fintype α] [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (s₁ : List α) {s₂ sstar : List α} (h : sstar <:+: s₂) :
    pos (spectrum k s₁ - spectrum k s₂) ≤ k * (editDistance s₁ sstar).ret.distance := by
  rw [pos_spectrum_sub_eq_card]
  have h₁ := Multiset.card_le_card (tsub_le_tsub_left (kmers_le_of_isInfix k h) (𝒦 k s₁))
  exact_mod_cast h₁.trans (card_kmers_sub_le_editDistance hk s₁ sstar)

-- The filter: no substring of `s` is within edit distance `d` of `q`.
theorem not_exists_isInfix_editDistance_le [Fintype α] [DecidableEq α] {q s : List α} {d : ℕ}
    (h : ∃ k : ℕ, 0 < k ∧ (k * d : ℤ) < pos (spectrum k q - spectrum k s)) :
    ¬∃ sstar, sstar <:+: s ∧ (editDistance q sstar).ret.distance ≤ d := by
  rintro ⟨sstar, hinf, hd⟩
  obtain ⟨k, hk, hlt⟩ := h
  have h₁ := pos_spectrum_sub_le_of_isInfix hk q hinf
  have h₂ : (k * (editDistance q sstar).ret.distance : ℤ) ≤ k * d := by
    exact_mod_cast Nat.mul_le_mul_left k hd
  linarith

-- `pos (u - w)` can only shrink as `w` grows.
private lemma pos_sub_le_pos_sub {ι : Type*} [Fintype ι] (u : ι → ℤ) {v w : ι → ℤ}
    (h : ∀ i, v i ≤ w i) : pos (u - w) ≤ pos (u - v) :=
  sum_le_sum fun i _ => max_le_max (by simp only [Pi.sub_apply]; linarith [h i]) le_rfl

-- The filter on a group of strings: as every spectrum is at most the sum of the spectra of the
-- group, one comparison with that sum discards the whole group.
theorem not_exists_isInfix_editDistance_le_of_sum [Fintype α] [DecidableEq α] {ι : Type*}
    (T : Finset ι) (S : ι → List α) {q : List α} {d : ℕ}
    (h : ∃ k : ℕ, 0 < k ∧ (k * d : ℤ) < pos (spectrum k q - ∑ i ∈ T, spectrum k (S i))) :
    ∀ i ∈ T, ¬∃ sstar, sstar <:+: S i ∧ (editDistance q sstar).ret.distance ≤ d := by
  intro i hi
  obtain ⟨k, hk, hlt⟩ := h
  refine not_exists_isInfix_editDistance_le
    ⟨k, hk, hlt.trans_le (pos_sub_le_pos_sub _ fun w => ?_)⟩
  simp only [Finset.sum_apply]
  exact single_le_sum (f := fun j => spectrum k (S j) w) (fun j _ => spectrum_nonneg k (S j) w) hi

/-- **k-mer spectrum bound for semi-global edit distance.** Let $\alpha$ be a finite alphabet with
decidable equality, and let strings be lists over $\alpha$. For a natural number $k$ and a string
$s$, let $\mathrm{spectrum}_k(s)$ be the $k$-mer spectrum of $s$, the integer vector indexed by the
words $w$ of length $k$ over $\alpha$ whose entry at $w$ is the number of occurrences of $w$ in $s$
as a block of $k$ consecutive letters. For an integer vector $v$ indexed by the words of length
$k$, let $\mathrm{pos}(v)$ be the sum of its positive entries and $\mathrm{neg}(v)$ the sum of its
negative entries. Write $\mathrm{ed}(x, y)$ for the distance that the edit distance algorithm
returns on strings $x$ and $y$, the least number of unit-cost substitutions, insertions and
deletions that transform $x$ into $y$, and call $x$ a substring of $y$ when $y = u x v$ for some
strings $u$ and $v$. Then:

1. for every $k$ and every string $s$ of length $n \ge k$,
   $\mathrm{pos}(\mathrm{spectrum}_k(s)) = n - k + 1$;
2. (Observation 1) for all strings $s_1$ and $s_2$ with $\mathrm{ed}(s_1, s_2) = d$ and every
   $k \ge 1$, $\mathrm{pos}(\mathrm{spectrum}_k(s_1) - \mathrm{spectrum}_k(s_2)) \le kd$ and
   $\mathrm{neg}(\mathrm{spectrum}_k(s_1) - \mathrm{spectrum}_k(s_2)) \ge -kd$;
3. (Observation 2) for all strings $s_1$ and $s_2$ such that $s_1$ is a substring of $s_2$ and
   every $k$, $\mathrm{neg}(\mathrm{spectrum}_k(s_2) - \mathrm{spectrum}_k(s_1)) = 0$;
4. (Lemma) for all strings $s_1$, $s_2$ and $s^*$ such that $s^*$ is a substring of $s_2$ and
   $\mathrm{ed}(s_1, s^*) = d$, and every $k \ge 1$,
   $\mathrm{pos}(\mathrm{spectrum}_k(s_1) - \mathrm{spectrum}_k(s_2)) \le kd$;
5. (Filter) for all strings $q$ and $s$ and every natural number $d$, if
   $\mathrm{pos}(\mathrm{spectrum}_k(q) - \mathrm{spectrum}_k(s)) > kd$ for some $k \ge 1$, then no
   substring $s^*$ of $s$ has $\mathrm{ed}(q, s^*) \le d$: no semi-global alignment of $q$ into $s$
   has edit distance at most $d$.

Source: M. Ghodsi, B. Liu and M. Pop, *DNACLUST: accurate and efficient clustering of phylogenetic
marker genes*, BMC Bioinformatics 12 (2011), 271, section "Word-based Filter", Observations 1
and 2, Lemma 1 and the filter stated after it. -/
theorem semiGlobal_spectrum_bound [Fintype α] [DecidableEq α] :
    (∀ (k : ℕ) (s : List α), k ≤ s.length → pos (spectrum k s) = s.length - k + 1) ∧
    (∀ (s₁ s₂ : List α) (d : ℕ), (editDistance s₁ s₂).ret.distance = d → ∀ k, 0 < k →
      pos (spectrum k s₁ - spectrum k s₂) ≤ k * d ∧
        -(k * d : ℤ) ≤ neg (spectrum k s₁ - spectrum k s₂)) ∧
    (∀ s₁ s₂ : List α, s₁ <:+: s₂ → ∀ k, neg (spectrum k s₂ - spectrum k s₁) = 0) ∧
    (∀ (s₁ s₂ sstar : List α) (d : ℕ), sstar <:+: s₂ →
      (editDistance s₁ sstar).ret.distance = d → ∀ k, 0 < k →
        pos (spectrum k s₁ - spectrum k s₂) ≤ k * d) ∧
    (∀ (q s : List α) (d : ℕ),
      (∃ k : ℕ, 0 < k ∧ (k * d : ℤ) < pos (spectrum k q - spectrum k s)) →
      ¬∃ sstar, sstar <:+: s ∧ (editDistance q sstar).ret.distance ≤ d) := by
  refine ⟨fun k s hk => pos_spectrum hk, ?_,
    fun s₁ s₂ h k => neg_spectrum_sub_eq_zero_of_isInfix k h, ?_,
    fun q s d h => not_exists_isInfix_editDistance_le h⟩
  · rintro s₁ s₂ d rfl k hk
    exact ⟨pos_spectrum_sub_le hk s₁ s₂, le_neg_spectrum_sub hk s₁ s₂⟩
  · rintro s₁ s₂ sstar d h rfl k hk
    exact pos_spectrum_sub_le_of_isInfix hk s₁ h

end Cslib.Bioinformatics.Filtering.KmerSpectrumFilter
