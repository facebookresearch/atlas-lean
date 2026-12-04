/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.DropRight

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Variable-order navigation in a BOSS de Bruijn graph

The BOSS representation (Bowe, Onodera, Sadakane and Shibuya) of a `K`-th order de Bruijn graph is
a matrix of rows `(β, a)`, a label `β` of length `K` followed by a last character `a`, sorted
strictly in the right-to-left (co-lexicographic) order of the labels, ties broken by the last
character. Boucher, Bowe, Gagie, Puglisi and Sadakane observed that the same matrix carries the de
Bruijn graphs of every order `k ≤ K`: the order-`k` node with label `u` (a word of length `k`) is
the set of rows whose label ends with `u`, and an order-`k` edge leaves it with label `a` when one
of these rows has last character `a`.

This file formalizes the matrix (`IsBOSSMatrix`), the nodes of every order (`IsNode`), the three
navigation primitives (`forward`, `backward`, `lastchar`) on the graph of each order, and the three
order-changing queries `shorter`, `longer` and `maxlen` (the last one as a specification `IsMaxlen`
for any choice function, with the witness `firstMaxlen`). A node is identified with its label.

## Main results

* `suffix_of_le_of_le`, `exists_interval_of_isNode`: in a list of rows strictly increasing for
  `RowLT`, the rows whose label ends with a word `u` labelling a node form an interval `[i, j]` of
  row indices, so the nodes of all orders coexist as intervals of one matrix.
* `length_le_card_mul_card`: a BOSS matrix over a finite alphabet of size `σ` with `n` distinct
  labels has at most `σ n` rows.
* `shorter_eq_of_mem_longer`: `shorter` and `longer` are symmetric.
* `forward_eq_bind_maxlen`: for a BOSS matrix of order `K`, a word `u` of length at most `K`, a
  letter `a` such that every row with last character `a` has its order-`K` target among the row
  labels (`HasTargets`), and a choice function satisfying the `maxlen` specification,
  `forward(u, a) = shorter(forward(maxlen(u, a), a), |u|)`, with `NULL` (`none`) propagated.
* `lastchar_eq_bind_maxlen`: for a nonempty node label `u` and a choice function satisfying the
  `maxlen` specification, `lastchar(u) = lastchar(maxlen(u, *))`.
* `backward_eq_image_maxlen`: for a BOSS matrix of order `K`, a nonempty word `u` of length less
  than `K` whose last letter `a` satisfies `HasTargets`, such that every row whose label ends with
  `u` has an in-neighbour among the rows (`HasSources`), and a choice function satisfying the
  `maxlen` specification, `backward(u)` is the duplicate-free image under `shorter(·, |u|)` of
  `backward(maxlen(longer(u, |u| + 1), *))`.
* `variableOrder_navigation` collects the three identities for a node.

## References

* C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
  graphs*, arXiv:1411.2718 (2014), Sections 3 and 4.
* A. Bowe, T. Onodera, K. Sadakane and T. Shibuya, *Succinct de Bruijn graphs*, Proc. WABI
  2012, LNCS 7534, 225–235.
-/

@[expose] public section

namespace MetaMathlibExt.VariableOrderBOSS

open scoped List

variable {α : Type*} [LinearOrder α]

/-- **Right-to-left row order of a BOSS matrix.** A row is a pair `(β, a)` of a label `β` and a
last character `a`. `RowLT r s` holds when the reversal of the label of `r` is lexicographically
smaller than the reversal of the label of `s`, or the two labels are equal and the last character
of `r` is smaller than that of `s`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
def RowLT (r s : List α × α) : Prop :=
  r.1.reverse < s.1.reverse ∨ (r.1 = s.1 ∧ r.2 < s.2)

instance (r s : List α × α) : Decidable (RowLT r s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **BOSS matrix of order `K`.** A list `M` of rows `(β, a)` is a BOSS matrix of order `K` when
every label `β` has length `K` and the rows are strictly increasing for `RowLT`: sorted in the
right-to-left lexicographic order of their labels, ties broken by the last character. Row `t` of
the matrix is `M[t]`, counted from `0`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
structure IsBOSSMatrix (K : ℕ) (M : List (List α × α)) : Prop where
  length_label : ∀ r ∈ M, r.1.length = K
  sorted : M.Pairwise RowLT

instance (K : ℕ) (M : List (List α × α)) : Decidable (IsBOSSMatrix K M) :=
  decidable_of_iff ((∀ r ∈ M, r.1.length = K) ∧ M.Pairwise RowLT)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **Node of a BOSS matrix.** A word `u` labels a node of order `u.length` of the matrix `M`
when the label of some row of `M` ends with `u`. The rows of that node are the rows whose label
ends with `u`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
def IsNode (M : List (List α × α)) (u : List α) : Prop :=
  ∃ r ∈ M, u <:+ r.1

instance (M : List (List α × α)) (u : List α) : Decidable (IsNode M u) :=
  inferInstanceAs (Decidable (∃ r ∈ M, u <:+ r.1))

/-- **Outgoing edge of a node.** In the graph of order `u.length` of the matrix `M`, the node `u`
has an outgoing edge labelled `a` when some row of `M` whose label ends with `u` has last
character `a`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Sections 3 and 4. -/
def HasEdge (M : List (List α × α)) (u : List α) (a : α) : Prop :=
  ∃ r ∈ M, u <:+ r.1 ∧ r.2 = a

instance (M : List (List α × α)) (u : List α) (a : α) : Decidable (HasEdge M u a) :=
  inferInstanceAs (Decidable (∃ r ∈ M, u <:+ r.1 ∧ r.2 = a))

/-- **The query `shorter`.** `shorter u k` is the word formed by the last `k` characters of `u`,
that is `u.rtake k` (all of `u` when `u.length ≤ k`).

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
def shorter (u : List α) (k : ℕ) : List α :=
  u.rtake k

/-- **The query `longer`.** `longer M u k` is the finite set of the words `r.1.rtake k`, for the
rows `r` of `M`, that end with `u`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
def longer (M : List (List α × α)) (u : List α) (k : ℕ) : Finset (List α) :=
  ((M.map fun r => r.1.rtake k).toFinset).filter (u <:+ ·)

/-- **The navigation primitive `forward`.** In the graph of order `k = u.length` of the matrix `M`,
`forward M u a` is `some w`, where `w = (u ++ [a]).rtake k` is the last `k` characters of `u`
followed by `a`, when `u` has an outgoing edge labelled `a` (`HasEdge`) and `w` labels a node
(`IsNode`); otherwise it is `none` (the source's `NULL`).

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Sections 3 and 4. -/
def forward (M : List (List α × α)) (u : List α) (a : α) : Option (List α) :=
  if HasEdge M u a ∧ IsNode M ((u ++ [a]).rtake u.length) then
    some ((u ++ [a]).rtake u.length)
  else none

/-- **The navigation primitive `lastchar`.** `lastchar u` is the last character of the label `u`,
`u.getLast?`, which is `none` for the empty label.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
def lastchar (u : List α) : Option α :=
  u.getLast?

/-- **The navigation primitive `backward`.** In the graph of order `k = u.length` of the matrix
`M`, `backward M u` is the finite set of the words `r.1.rtake k` over the rows `r = (β, a)` of `M`
with `(β ++ [a]).rtake k = u`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Sections 3 and 4. -/
def backward (M : List (List α × α)) (u : List α) : Finset (List α) :=
  ((M.filter fun r => (r.1 ++ [r.2]).rtake u.length = u).map fun r => r.1.rtake u.length).toFinset

/-- **Admissible answers of the query `maxlen`.** `IsMaxlen M u c β` holds when `u` is a suffix of
`β` and `β` is the label of a row of `M` whose last character is `a` in case `c = some a`; the
case `c = none` stands for the source's `maxlen(u, *)`, which ignores the last character.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
def IsMaxlen (M : List (List α × α)) (u : List α) (c : Option α) (β : List α) : Prop :=
  u <:+ β ∧ ∃ r ∈ M, r.1 = β ∧ ∀ a ∈ c, r.2 = a

instance (M : List (List α × α)) (u : List α) (c : Option α) (β : List α) :
    Decidable (IsMaxlen M u c β) :=
  inferInstanceAs (Decidable (_ ∧ ∃ r ∈ M, r.1 = β ∧ ∀ a ∈ c, r.2 = a))

/-- **Choice functions for the query `maxlen`.** A function `mx` is a `maxlen` choice function for
`M` when, for every word `u` and every `c`, each value `some β` of `mx u c` satisfies
`IsMaxlen M u c β`, and `mx u c = none` only when no word `β` satisfies `IsMaxlen M u c β`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
def IsMaxlenFn (M : List (List α × α)) (mx : List α → Option α → Option (List α)) : Prop :=
  ∀ u c, (∀ β ∈ mx u c, IsMaxlen M u c β) ∧ (mx u c = none → ∀ β, ¬ IsMaxlen M u c β)

/-- **First-row choice for `maxlen`.** `firstMaxlen M u c` is the label of the first row of `M`
whose label ends with `u` and whose last character is `a` in case `c = some a`, or `none` when
there is no such row.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
def firstMaxlen (M : List (List α × α)) (u : List α) (c : Option α) : Option (List α) :=
  (M.find? fun r => decide (u <:+ r.1 ∧ ∀ a ∈ c, r.2 = a)).map Prod.fst

/-- **Rows labelled `a` keep their targets.** `HasTargets M a` holds when, for every row `(β, a)`
of `M` with last character `a`, the word `(β ++ [a]).drop 1` is the label of a row of `M`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
def HasTargets (M : List (List α × α)) (a : α) : Prop :=
  ∀ r ∈ M, r.2 = a → ∃ s ∈ M, s.1 = (r.1 ++ [a]).drop 1

instance (M : List (List α × α)) (a : α) : Decidable (HasTargets M a) :=
  inferInstanceAs (Decidable (∀ r ∈ M, r.2 = a → ∃ s ∈ M, s.1 = (r.1 ++ [a]).drop 1))

/-- **Rows ending with `u` have in-neighbours.** `HasSources M u` holds when, for every row of `M`
whose label `β` ends with `u`, some row `(γ, b)` of `M` satisfies `(γ ++ [b]).drop 1 = β`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
def HasSources (M : List (List α × α)) (u : List α) : Prop :=
  ∀ r ∈ M, u <:+ r.1 → ∃ s ∈ M, (s.1 ++ [s.2]).drop 1 = r.1

instance (M : List (List α × α)) (u : List α) : Decidable (HasSources M u) :=
  inferInstanceAs (Decidable (∀ r ∈ M, u <:+ r.1 → ∃ s ∈ M, (s.1 ++ [s.2]).drop 1 = r.1))

/-! ### Words and suffixes -/

private theorem prefix_of_lt_or_eq {p a b c : List α} (hpa : p <+: a) (hpc : p <+: c)
    (hab : a < b ∨ a = b) (hbc : b < c ∨ b = c) : p <+: b := by
  induction p generalizing a b c with
  | nil => exact List.nil_prefix
  | cons x p ih =>
    obtain ⟨a', rfl, ha'⟩ : ∃ a', a = x :: a' ∧ p <+: a' := by
      cases a with
      | nil => exact absurd hpa.length_le (by simp)
      | cons y a' =>
        obtain ⟨rfl, h⟩ := List.cons_prefix_cons.mp hpa
        exact ⟨a', rfl, h⟩
    obtain ⟨c', rfl, hc'⟩ : ∃ c', c = x :: c' ∧ p <+: c' := by
      cases c with
      | nil => exact absurd hpc.length_le (by simp)
      | cons y c' =>
        obtain ⟨rfl, h⟩ := List.cons_prefix_cons.mp hpc
        exact ⟨c', rfl, h⟩
    cases b with
    | nil =>
      rcases hab with h | h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    | cons y b' =>
      have hab' : x < y ∨ x = y ∧ (a' < b' ∨ a' = b') := by
        rcases hab with h | h
        · rcases List.cons_lt_cons_iff.mp h with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inl h2⟩
        · simp only [List.cons.injEq] at h
          exact Or.inr ⟨h.1, Or.inr h.2⟩
      have hbc' : y < x ∨ y = x ∧ (b' < c' ∨ b' = c') := by
        rcases hbc with h | h
        · rcases List.cons_lt_cons_iff.mp h with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inl h2⟩
        · simp only [List.cons.injEq] at h
          exact Or.inr ⟨h.1, Or.inr h.2⟩
      rcases hab' with h1 | ⟨rfl, h2⟩
      · rcases hbc' with h3 | ⟨rfl, _⟩
        · exact absurd (h1.trans h3) (lt_irrefl _)
        · exact absurd h1 (lt_irrefl _)
      · rcases hbc' with h3 | ⟨_, h4⟩
        · exact absurd h3 (lt_irrefl _)
        · exact List.cons_prefix_cons.mpr ⟨rfl, ih ha' hc' h2 h4⟩

omit [LinearOrder α] in
private theorem rtake_eq_of_suffix {u l : List α} (h : u <:+ l) : l.rtake u.length = u := by
  rw [List.rtake]
  exact (List.suffix_iff_eq_drop.mp h).symm

omit [LinearOrder α] in
private theorem rtake_suffix (l : List α) (k : ℕ) : l.rtake k <:+ l :=
  List.drop_suffix _ _

omit [LinearOrder α] in
private theorem length_rtake' (l : List α) (k : ℕ) : (l.rtake k).length = min k l.length := by
  rw [List.rtake, List.length_drop]
  omega

omit [LinearOrder α] in
private theorem eq_of_suffix_of_suffix {a b l : List α} (ha : a <:+ l) (hb : b <:+ l)
    (h : a.length = b.length) : a = b :=
  (List.suffix_of_suffix_length_le ha hb h.le).eq_of_length h

omit [LinearOrder α] in
private theorem rtake_rtake {l : List α} {k m : ℕ} (h : k ≤ m) :
    (l.rtake m).rtake k = l.rtake k :=
  eq_of_suffix_of_suffix ((rtake_suffix _ _).trans (rtake_suffix _ _)) (rtake_suffix _ _)
    (by simp only [length_rtake']; omega)

omit [LinearOrder α] in
private theorem rtake_append_of_le {l₁ l₂ : List α} {k : ℕ} (h : k ≤ l₂.length) :
    (l₁ ++ l₂).rtake k = l₂.rtake k :=
  eq_of_suffix_of_suffix (rtake_suffix _ _) ((rtake_suffix _ _).trans (List.suffix_append _ _))
    (by simp only [length_rtake', List.length_append]; omega)

omit [LinearOrder α] in
private theorem rtake_concat_succ' (l : List α) (a : α) {k : ℕ} (h : k ≤ l.length) :
    (l ++ [a]).rtake (k + 1) = l.rtake k ++ [a] := by
  obtain ⟨t, ht⟩ := rtake_suffix l k
  refine eq_of_suffix_of_suffix (rtake_suffix _ _) ⟨t, ?_⟩ ?_
  · rw [← List.append_assoc, ht]
  · simp only [length_rtake', List.length_append, List.length_singleton]
    omega

omit [LinearOrder α] in
private theorem suffix_of_concat {m l : List α} {a b : α} (h : m ++ [a] <:+ l ++ [b]) :
    m <:+ l := by
  rw [← List.reverse_prefix] at h ⊢
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at h
  exact (List.cons_prefix_cons.mp h).2

omit [LinearOrder α] in
private theorem rtake_length_of_length {l : List α} {K : ℕ} (h : l.length = K + 1) :
    l.rtake K = l.drop 1 := by
  rw [List.rtake, h]
  congr 1
  omega

/-! ### Nodes are intervals of the matrix -/

/-- **Rows ending with a word lie in an interval.** Let `M` be a list of rows that is strictly
increasing for `RowLT`, let `u` be a word, and let `i ≤ t ≤ j` be row indices with `j` less than
the length of `M`. If the labels of rows `i` and `j` end with `u`, then the label of row `t` ends
with `u`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
theorem suffix_of_le_of_le {M : List (List α × α)} (hM : M.Pairwise RowLT) {u : List α}
    {i t j : ℕ} (hit : i ≤ t) (htj : t ≤ j) (hj : j < M.length)
    (hi : u <:+ (M[i]'(by omega)).1) (hj' : u <:+ M[j].1) : u <:+ (M[t]'(by omega)).1 := by
  have key : ∀ (p q : ℕ) (hp : p ≤ q) (hq : q < M.length),
      (M[p]'(by omega)).1.reverse < M[q].1.reverse ∨
        (M[p]'(by omega)).1.reverse = M[q].1.reverse := by
    intro p q hp hq
    rcases hp.lt_or_eq with h | rfl
    · rcases List.pairwise_iff_getElem.mp hM p q (by omega) hq h with h' | ⟨h', _⟩
      · exact Or.inl h'
      · exact Or.inr (by rw [h'])
    · exact Or.inr rfl
  rw [← List.reverse_prefix] at hi hj' ⊢
  exact prefix_of_lt_or_eq hi hj' (key i t hit (by omega)) (key t j htj hj)

/-- **Nodes of every order are intervals of the matrix.** Let `M` be a list of rows that is
strictly increasing for `RowLT` and let `u` label a node of `M` (`IsNode`). Then there are row
indices `i ≤ j` with `j` less than the length of `M` such that, for every row index `t`, the label
of row `t` ends with `u` exactly when `i ≤ t ≤ j`. Taking for `u` labels of every length, the
nodes of all orders `0 ≤ k ≤ K` are intervals of the same matrix.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
theorem exists_interval_of_isNode {M : List (List α × α)} (hM : M.Pairwise RowLT) {u : List α}
    (hu : IsNode M u) :
    ∃ i j, i ≤ j ∧ j < M.length ∧
      ∀ (t : ℕ) (ht : t < M.length), (u <:+ M[t].1 ↔ i ≤ t ∧ t ≤ j) := by
  classical
  set S := (Finset.range M.length).filter (fun t => ∃ h : t < M.length, u <:+ M[t].1) with hS
  have mem : ∀ t, t ∈ S ↔ ∃ h : t < M.length, u <:+ M[t].1 := by
    intro t
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  obtain ⟨r, hr, hur⟩ := hu
  obtain ⟨t₀, ht₀, rfl⟩ := List.getElem_of_mem hr
  have hne : S.Nonempty := ⟨t₀, (mem t₀).2 ⟨ht₀, hur⟩⟩
  obtain ⟨hi, hi'⟩ := (mem _).1 (S.min'_mem hne)
  obtain ⟨hj, hj'⟩ := (mem _).1 (S.max'_mem hne)
  refine ⟨S.min' hne, S.max' hne, S.min'_le _ (S.max'_mem hne), hj, fun t ht => ⟨fun h => ?_,
    fun h => suffix_of_le_of_le hM h.1 h.2 hj hi' hj'⟩⟩
  exact ⟨S.min'_le t ((mem t).2 ⟨ht, h⟩), S.le_max' t ((mem t).2 ⟨ht, h⟩)⟩

/-- **A BOSS matrix with `n` nodes has at most `σ n` rows.** Let `α` be a finite alphabet with `σ`
letters and let `M` be a BOSS matrix of order `K` over `α`. Then the number of rows of `M` is at
most `σ` times the number `n` of distinct labels of its rows.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
theorem length_le_card_mul_card [Fintype α] {K : ℕ} {M : List (List α × α)}
    (hM : IsBOSSMatrix K M) :
    M.length ≤ Fintype.card α * (M.map Prod.fst).toFinset.card := by
  classical
  have hnd : M.Nodup := hM.sorted.imp fun {r s} h e => by
    subst e
    rcases h with h | ⟨_, h⟩
    · exact List.lt_irrefl _ h
    · exact lt_irrefl _ h
  rw [← List.toFinset_card_of_nodup hnd, mul_comm, ← Finset.card_univ, ← Finset.card_product]
  apply Finset.card_le_card
  intro r hr
  simp only [List.mem_toFinset] at hr
  simp only [Finset.mem_product, List.mem_toFinset, List.mem_map, Finset.mem_univ, and_true]
  exact ⟨r, hr, rfl⟩

/-! ### The order-changing queries -/

omit [LinearOrder α] in
/-- **`shorter` of a node is a node containing it.** Let `u` label a node of the matrix `M` and let
`k` be a natural number. Then `shorter u k` labels a node of `M`, and every row whose label ends
with `u` has a label ending with `shorter u k`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
theorem isNode_shorter {M : List (List α × α)} {u : List α} (hu : IsNode M u) (k : ℕ) :
    IsNode M (shorter u k) ∧ ∀ r ∈ M, u <:+ r.1 → shorter u k <:+ r.1 := by
  refine ⟨?_, fun r _ h => (rtake_suffix u k).trans h⟩
  obtain ⟨r, hr, h⟩ := hu
  exact ⟨r, hr, (rtake_suffix u k).trans h⟩

/-- **`shorter` and `longer` are symmetric.** For a matrix `M`, a word `u`, a natural number `k`
and a word `x` in `longer M u k`, the last `u.length` characters of `x` form `u`, that is
`shorter x u.length = u`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
theorem shorter_eq_of_mem_longer {M : List (List α × α)} {u x : List α} {k : ℕ}
    (hx : x ∈ longer M u k) : shorter x u.length = u := by
  simp only [longer, Finset.mem_filter] at hx
  exact rtake_eq_of_suffix hx.2

/-- **The first-row choice satisfies the `maxlen` specification.** For every matrix `M`, the
function `firstMaxlen M` is a `maxlen` choice function for `M` (`IsMaxlenFn`).

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
theorem isMaxlenFn_firstMaxlen (M : List (List α × α)) : IsMaxlenFn M (firstMaxlen M) := by
  intro u c
  refine ⟨fun β hβ => ?_, fun h β hβ => ?_⟩
  · simp only [firstMaxlen, Option.mem_def, Option.map_eq_some_iff] at hβ
    obtain ⟨r, hr, rfl⟩ := hβ
    have hp := List.find?_some hr
    simp only [decide_eq_true_eq] at hp
    exact ⟨hp.1, r, List.mem_of_find?_eq_some hr, rfl, hp.2⟩
  · simp only [firstMaxlen, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
      not_and] at h
    obtain ⟨hu, r, hr, rfl, hc⟩ := hβ
    exact h r hr hu hc

/-! ### The reduction of the navigation primitives -/

private theorem mem_backward {M : List (List α × α)} {u y : List α} :
    y ∈ backward M u ↔ ∃ r ∈ M, (r.1 ++ [r.2]).rtake u.length = u ∧ r.1.rtake u.length = y := by
  simp only [backward, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hr, h1⟩, h2⟩
    exact ⟨r, hr, h1, h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, ⟨hr, h1⟩, h2⟩

private theorem mem_longer {M : List (List α × α)} {u x : List α} {k : ℕ} :
    x ∈ longer M u k ↔ (∃ r ∈ M, r.1.rtake k = x) ∧ u <:+ x := by
  simp [longer]

/-- **`forward` at a lower order through `maxlen`.** Let `M` be a BOSS matrix of order `K`, let
`u` be a word of length at most `K`, and let `a` be a letter such that every row of `M` with last
character `a` has its order-`K` target among the row labels (`HasTargets M a`). Let `mx` be a
`maxlen` choice function for `M` (`IsMaxlenFn`). Then
`forward(u, a) = shorter(forward(maxlen(u, a), a), u.length)`: `forward M u a` is `none` when
`mx u (some a)` is `none`, and otherwise equals `shorter w u.length` for the value `w` of
`forward M β a` at the answer `β` of `mx u (some a)`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
theorem forward_eq_bind_maxlen {K : ℕ} {M : List (List α × α)} (hM : IsBOSSMatrix K M)
    {u : List α} (hk : u.length ≤ K) {a : α} (ha : HasTargets M a)
    {mx : List α → Option α → Option (List α)} (hmx : IsMaxlenFn M mx) :
    forward M u a = (mx u (some a)).bind fun β => (forward M β a).map (shorter · u.length) := by
  rcases h : mx u (some a) with _ | β
  · have hno := (hmx u (some a)).2 h
    simp only [Option.bind_none, forward]
    split_ifs with hc
    · obtain ⟨⟨r, hr, hur, hra⟩, -⟩ := hc
      exact absurd ⟨hur, r, hr, rfl, fun b hb => by
        rw [Option.mem_def, Option.some_inj] at hb
        rw [hra, hb]⟩ (hno r.1)
    · rfl
  · obtain ⟨huβ, r, hr, rfl, hra⟩ := (hmx u (some a)).1 β (Option.mem_def.mpr h)
    have hra' : r.2 = a := hra a rfl
    have hlen : r.1.length = K := hM.length_label r hr
    obtain ⟨s, hs, hsβ⟩ := ha r hr hra'
    have htK : (r.1 ++ [a]).rtake r.1.length = s.1 := by
      rw [hsβ, rtake_length_of_length (by simp)]
    have hfβ : forward M r.1 a = some ((r.1 ++ [a]).rtake r.1.length) := by
      have hc : HasEdge M r.1 a ∧ IsNode M ((r.1 ++ [a]).rtake r.1.length) :=
        ⟨⟨r, hr, List.suffix_refl _, hra'⟩, ⟨s, hs, by rw [htK]⟩⟩
      simp only [forward]
      exact ite_eq_left_iff.mpr fun h => absurd hc h
    obtain ⟨γ, hγ⟩ := huβ
    have key : ((r.1 ++ [a]).rtake r.1.length).rtake u.length = (u ++ [a]).rtake u.length := by
      rw [rtake_rtake (by omega), ← hγ, List.append_assoc,
        rtake_append_of_le (by simp)]
    have hfu : forward M u a = some ((u ++ [a]).rtake u.length) := by
      have hc : HasEdge M u a ∧ IsNode M ((u ++ [a]).rtake u.length) := by
        refine ⟨⟨r, hr, ⟨γ, hγ⟩, hra'⟩, ⟨s, hs, ?_⟩⟩
        rw [← key, ← htK]
        exact rtake_suffix _ _
      simp only [forward]
      exact ite_eq_left_iff.mpr fun h => absurd hc h
    rw [hfu, Option.bind_some, hfβ, Option.map_some, shorter, key]

omit [LinearOrder α] in
/-- **`lastchar` at a lower order through `maxlen`.** Let `u` be a nonempty word labelling a node
of the matrix `M` and let `mx` be a `maxlen` choice function for `M` (`IsMaxlenFn`). Then
`lastchar(u) = lastchar(maxlen(u, *))`, where `maxlen(u, *)` is `mx u none`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
theorem lastchar_eq_bind_maxlen {M : List (List α × α)} {mx : List α → Option α → Option (List α)}
    (hmx : IsMaxlenFn M mx) {u : List α} (hu : IsNode M u) (hne : u ≠ []) :
    lastchar u = (mx u none).bind lastchar := by
  rcases h : mx u none with _ | β
  · obtain ⟨r, hr, hur⟩ := hu
    exact absurd ⟨hur, r, hr, rfl, fun b hb => by simp at hb⟩ ((hmx u none).2 h r.1)
  · obtain ⟨⟨γ, rfl⟩, -⟩ := (hmx u none).1 β (Option.mem_def.mpr h)
    simp [lastchar, List.getLast?_append_of_ne_nil _ hne]

/-- **`backward` at a lower order through `longer` and `maxlen`.** Let `M` be a BOSS matrix of
order `K`, let `u` be a nonempty word of length less than `K` with last letter `a`, such that every
row of `M` with last character `a` has its order-`K` target among the row labels
(`HasTargets M a`) and every row of `M` whose label ends with `u` has an in-neighbour among the
rows (`HasSources M u`), and let `mx` be a `maxlen` choice function for `M` (`IsMaxlenFn`). Then
`backward(u) = shorter(backward(maxlen(longer(u, u.length + 1), *)), u.length)` with duplicates
removed: `backward M u` is the image under `shorter · u.length` of the union, over the words `w`
of `longer M u (u.length + 1)`, of `backward M β` for the answer `β` of `mx w none`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
theorem backward_eq_image_maxlen {K : ℕ} {M : List (List α × α)} (hM : IsBOSSMatrix K M)
    {u : List α} (hne : u ≠ []) (hk : u.length < K) (ha : HasTargets M (u.getLast hne))
    (hs : HasSources M u) {mx : List α → Option α → Option (List α)} (hmx : IsMaxlenFn M mx) :
    backward M u = ((longer M u (u.length + 1)).biUnion fun w =>
      ((mx w none).map (backward M)).getD ∅).image (shorter · u.length) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_biUnion]
  constructor
  · intro hy
    obtain ⟨r, hr, hru, rfl⟩ := mem_backward.mp hy
    have hlen : r.1.length = K := hM.length_label r hr
    have hu0 : 0 < u.length := List.length_pos_iff.mpr hne
    -- the last letter of `u` is the last character of `r`
    have hlast : u.getLast hne = r.2 := by
      have h1 : (r.1 ++ [r.2]).rtake u.length =
          r.1.rtake (u.length - 1) ++ [r.2] := by
        have := rtake_concat_succ' r.1 r.2 (k := u.length - 1) (by omega)
        rwa [Nat.sub_add_cancel hu0] at this
      have hu' : u = r.1.rtake (u.length - 1) ++ [r.2] := hru.symm.trans h1
      rw [List.getLast_congr hne (by simp) hu', List.getLast_append_singleton]
    obtain ⟨s, hsM, hsr⟩ := ha r hr hlast.symm
    have hsK : s.1 = (r.1 ++ [r.2]).rtake K := by
      rw [rtake_length_of_length (by simp [hlen]), hsr, hlast]
    set w := (r.1 ++ [r.2]).rtake (u.length + 1) with hw
    have hws : w <:+ s.1 := by
      rw [hsK, hw, ← rtake_rtake (show u.length + 1 ≤ K by omega)]
      exact rtake_suffix _ _
    have huw : u <:+ w := by
      have : w.rtake u.length = u := by
        rw [hw, rtake_rtake (by omega), hru]
      rw [← this]
      exact rtake_suffix _ _
    have hwl : w ∈ longer M u (u.length + 1) := by
      refine mem_longer.mpr ⟨⟨s, hsM, ?_⟩, huw⟩
      have hsl : s.1.length = K := hM.length_label s hsM
      rw [← rtake_eq_of_suffix hws]
      congr 1
      simp only [hw, length_rtake', List.length_append, List.length_singleton, hlen]
      omega
    rcases hmxw : mx w none with _ | β
    · exact absurd ⟨hws, s, hsM, rfl, fun b hb => by simp at hb⟩ ((hmx w none).2 hmxw s.1)
    · obtain ⟨hwβ, r', hr', rfl, -⟩ := (hmx w none).1 β (Option.mem_def.mpr hmxw)
      obtain ⟨t, htM, htr⟩ := hs r' hr' (huw.trans hwβ)
      have hr'len : r'.1.length = K := hM.length_label r' hr'
      have htlen : t.1.length = K := hM.length_label t htM
      refine ⟨t.1, ⟨w, hwl, ?_⟩, ?_⟩
      · rw [hmxw, Option.map_some, Option.getD_some]
        refine mem_backward.mpr ⟨t, htM, ?_, ?_⟩
        · rw [hr'len, rtake_length_of_length (by simp [htlen]), htr]
        · rw [hr'len, ← htlen, rtake_eq_of_suffix (List.suffix_refl _)]
      · -- `t.1 ++ [t.2]` ends with `w = r.1.rtake u.length ++ [r.2]`
        have hw' : w = r.1.rtake u.length ++ [r.2] := by
          rw [hw, rtake_concat_succ' _ _ (by omega)]
        have htw : r.1.rtake u.length ++ [r.2] <:+ t.1 ++ [t.2] := by
          rw [← hw']
          refine hwβ.trans ?_
          rw [← htr]
          exact List.drop_suffix _ _
        have hsuf := suffix_of_concat htw
        have hl : (r.1.rtake u.length).length = u.length := by
          rw [length_rtake']
          omega
        have h2 := rtake_eq_of_suffix hsuf
        rw [hl] at h2
        exact h2
  · rintro ⟨x, ⟨w, hwl, hx⟩, rfl⟩
    obtain ⟨-, huw⟩ := mem_longer.mp hwl
    rcases hmxw : mx w none with _ | β
    · simp [hmxw] at hx
    · rw [hmxw, Option.map_some, Option.getD_some] at hx
      obtain ⟨hwβ, r', hr', rfl, -⟩ := (hmx w none).1 β (Option.mem_def.mpr hmxw)
      obtain ⟨t, htM, htr, rfl⟩ := mem_backward.mp hx
      have hr'len : r'.1.length = K := hM.length_label r' hr'
      refine mem_backward.mpr ⟨t, htM, ?_, ?_⟩
      · refine rtake_eq_of_suffix ?_
        exact huw.trans (hwβ.trans (htr ▸ rtake_suffix _ _))
      · rw [shorter, rtake_rtake (by omega)]

/-- **Variable-order navigation by suffix truncation.** Let `M` be a BOSS matrix of order `K`, let
`u` be a nonempty word of length less than `K` labelling a node of `M`, and let `mx` be a `maxlen`
choice function for `M` (`IsMaxlenFn`). Then:

* for every letter `a` such that every row of `M` with last character `a` has its order-`K`
  target among the row labels (`HasTargets M a`),
  `forward(u, a) = shorter(forward(maxlen(u, a), a), u.length)`;
* `lastchar(u) = lastchar(maxlen(u, *))`;
* if the last letter of `u` satisfies `HasTargets` and every row whose label ends with `u` has an
  in-neighbour among the rows (`HasSources M u`), then `backward(u)` is the duplicate-free image
  under `shorter · u.length` of `backward(maxlen(longer(u, u.length + 1), *))`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 4. -/
theorem variableOrder_navigation {K : ℕ} {M : List (List α × α)} (hM : IsBOSSMatrix K M)
    {mx : List α → Option α → Option (List α)} (hmx : IsMaxlenFn M mx) {u : List α}
    (hu : IsNode M u) (hne : u ≠ []) (hk : u.length < K) :
    (∀ a, HasTargets M a →
      forward M u a = (mx u (some a)).bind fun β => (forward M β a).map (shorter · u.length)) ∧
    lastchar u = (mx u none).bind lastchar ∧
    (HasTargets M (u.getLast hne) → HasSources M u →
      backward M u = ((longer M u (u.length + 1)).biUnion fun w =>
        ((mx w none).map (backward M)).getD ∅).image (shorter · u.length)) :=
  ⟨fun _ ha => forward_eq_bind_maxlen hM hk.le ha hmx, lastchar_eq_bind_maxlen hmx hu hne,
    fun ha hs => backward_eq_image_maxlen hM hne hk ha hs hmx⟩

end MetaMathlibExt.VariableOrderBOSS
