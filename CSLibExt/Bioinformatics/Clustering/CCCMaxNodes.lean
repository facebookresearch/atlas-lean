/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RadixTrie
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card

/-!
# Exact contiguous-column coherent biclusters

Rows of a finite rectangular matrix are separate observations, even when their values agree.
Tagging entries with column indices fixes the alignment; a distinct final symbol for each row
keeps multiplicity visible at the right boundary. We use compressed edges, not individual
prefixes as nodes. Only positive-width intervals supported by at least two rows are of interest.

Source: S. C. Madeira and A. L. Oliveira, *A polynomial time biclustering algorithm for finding
approximate expression patterns in gene expression time series* (2009), exact background case,
Definitions 1–7 and Theorem 1, https://doi.org/10.1186/1748-7188-4-8.
-/

public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.CCC

open Cslib.Algorithms.Lean

variable {R C : Nat} {α : Type*}

/-- A data symbol carries its zero-based column; a terminator carries its original row. -/
abbrev Symbol (R : Nat) (α : Type*) := Sum (Nat × α) (Fin R)

/-- A suffix occurrence names its row and its start, including the marker-only start `C`. -/
abbrev Occurrence (R C : Nat) := Fin R × Fin (C + 1)

private def letter (A : Fin R → Fin C → α) (r : Fin R) (j : Nat) : Symbol R α :=
  if h : j < C then .inl (j, A r ⟨j, h⟩) else .inr r

/-- The suffix at a legal start of an indexed row contains every remaining tagged entry and
exactly one final symbol identifying that row. -/
def suffixKey (A : Fin R → Fin C → α) (o : Occurrence R C) : List (Symbol R α) :=
  List.ofFn fun i : Fin (C + 1 - o.2.val) => letter A o.1 (o.2.val + i.val)

private theorem key_length (A : Fin R → Fin C → α) (o : Occurrence R C) :
    (suffixKey A o).length = C + 1 - o.2.val := List.length_ofFn

private theorem key_at (A : Fin R → Fin C → α) (o : Occurrence R C) (i : Nat)
    (h : i < (suffixKey A o).length) :
    (suffixKey A o)[i] = letter A o.1 (o.2.val + i) := by simp [suffixKey]

/-- No terminated suffix of a finite rectangular matrix is a prefix of a different occurrence's
suffix: the first end symbol forces both the end position and the original row. -/
theorem suffixKey_prefix_iff (A : Fin R → Fin C → α) (u v : Occurrence R C) :
    suffixKey A u <+: suffixKey A v ↔ u = v := by
  constructor
  · intro h
    have hu := u.2.isLt
    have hv := v.2.isLt
    have hl := h.length_le
    rw [key_length, key_length] at hl
    have hi : C - u.2.val < (suffixKey A u).length := by rw [key_length]; omega
    have he := h.getElem hi
    rw [key_at, key_at] at he
    have endu : ¬ u.2.val + (C - u.2.val) < C := by omega
    rw [letter, dite_eq_right endu, letter] at he
    split at he
    · contradiction
    · apply Prod.ext (Sum.inr.inj he)
      apply Fin.ext
      omega
  · rintro rfl
    exact List.prefix_refl _

private def occurrences (R C : Nat) : List (Occurrence R C) :=
  (List.finRange R) ×ˢ (List.finRange (C + 1))

private def inputs (A : Fin R → Fin C → α) :=
  (occurrences R C).map fun o => (suffixKey A o, o)

private theorem mem_inputs (A : Fin R → Fin C → α) (k : List (Symbol R α)) (o : Occurrence R C) :
    (k, o) ∈ inputs A ↔ k = suffixKey A o := by
  rcases o with ⟨r, j⟩
  simp [inputs, occurrences, List.mem_product, eq_comm]

/-- The compressed trie of all column-tagged, row-terminated suffixes of a finite matrix. -/
def suffixTrie [DecidableEq α] (A : Fin R → Fin C → α) := RadixTrie.buildFrom (inputs A)

/-- The entries of the constructed trie of a finite matrix are exactly the terminated suffixes
paired with their original row and start, including the marker-only suffix in each row. -/
theorem mem_suffixTrie_entries [DecidableEq α] (A : Fin R → Fin C → α)
    (k : List (Symbol R α)) (o : Occurrence R C) :
    (k, o) ∈ (suffixTrie A).entries ↔ k = suffixKey A o := by
  unfold suffixTrie
  rw [← RadixTrie.lookup_eq_some_iff_mem_entries (RadixTrie.Valid.buildFrom _) k o]
  constructor
  · exact fun h => (mem_inputs A k o).mp (RadixTrie.mem_of_lookup_buildFrom h)
  · intro h
    apply RadixTrie.lookup_buildFrom_of_mem _ ((mem_inputs A k o).mpr h)
    simp only [inputs, List.map_map]
    apply List.Nodup.map_on _ ((List.nodup_finRange R).product (List.nodup_finRange (C + 1)))
    intro x _ y _ he
    exact (suffixKey_prefix_iff A x y).mp (by change suffixKey A x = suffixKey A y at he; rw [he])

/-- The stored keys of the finite matrix trie are precisely its terminated row suffixes. -/
theorem mem_suffixTrie_keys [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α)) :
    p ∈ (suffixTrie A).keys ↔ ∃ o, p = suffixKey A o := by
  unfold suffixTrie
  simp only [RadixTrie.mem_keys_buildFrom, mem_inputs]

private def sites {σ β : Type*} (p : List σ) : RadixTrie σ β → List (List σ × RadixTrie σ β)
  | t@(.node _ es) => (p, t) :: below p es
where
  below (q : List σ) : List (List σ × RadixTrie σ β) → List (List σ × RadixTrie σ β)
    | [] => []
    | (s, t) :: es => sites (q ++ s) t ++ below q es

private theorem mem_below {σ β : Type*} {w : List σ × RadixTrie σ β} (p : List σ)
    (es : List (List σ × RadixTrie σ β)) :
    w ∈ sites.below p es ↔ ∃ e ∈ es, w ∈ sites (p ++ e.1) e.2 := by
  induction es with
  | nil => simp [sites.below]
  | cons e es ih => rcases e with ⟨l, t⟩; simp [sites.below, ih]

private theorem mem_sites {σ β : Type*} (p : List σ) (v : Option β)
    (es : List (List σ × RadixTrie σ β)) (w : List σ × RadixTrie σ β) :
    w ∈ sites p (.node v es) ↔ w = (p, .node v es) ∨ ∃ e ∈ es, w ∈ sites (p ++ e.1) e.2 := by
  rw [sites, List.mem_cons, mem_below]

private theorem child_entries {σ β : Type*} (es : List (List σ × RadixTrie σ β))
    (k : List σ) (b : β) :
    (k, b) ∈ RadixTrie.entries.childEntries es ↔
      ∃ e ∈ es, ∃ s, (s, b) ∈ e.2.entries ∧ k = e.1 ++ s := by
  induction es with
  | nil => simp [RadixTrie.entries.childEntries]
  | cons e es ih =>
    rcases e with ⟨l, t⟩
    simp [RadixTrie.entries.childEntries, ih, eq_comm]

private theorem at_entries {σ β : Type*} (v : Option β) (es : List (List σ × RadixTrie σ β))
    (k : List σ) (b : β) :
    (k, b) ∈ (RadixTrie.node v es).entries ↔ (k = [] ∧ v = some b) ∨
      ∃ e ∈ es, ∃ s, (s, b) ∈ e.2.entries ∧ k = e.1 ++ s := by
  cases v <;> simp [RadixTrie.entries, child_entries, eq_comm]

private theorem unique_child {σ β : Type*} {es : List (List σ × RadixTrie σ β)}
    {e f : List σ × RadixTrie σ β} (h : (es.map fun x => x.1.head?).Nodup)
    (he : e ∈ es) (hf : f ∈ es) (hs : e.1.head? = f.1.head?) : e = f := by
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ h)).mp h _ he _ hf hs

private theorem edge_iff {σ β : Type*} {v : Option β} {es : List (List σ × RadixTrie σ β)}
    (ht : (RadixTrie.node v es).Valid) {e : List σ × RadixTrie σ β} (he : e ∈ es)
    (k : List σ) (b : β) :
    (e.1 ++ k, b) ∈ (RadixTrie.node v es).entries ↔ (k, b) ∈ e.2.entries := by
  have hh := ht.nodup_child_heads
  obtain ⟨hne, _, _, _⟩ := ht
  rw [at_entries]
  constructor
  · rintro (⟨hn, _⟩ | ⟨f, hf, s, hm, eq⟩)
    · exact (hne e he (List.append_eq_nil_iff.mp hn).1).elim
    · have hh' := congrArg List.head? eq
      rw [List.head?_append_of_ne_nil _ (hne _ he), List.head?_append_of_ne_nil _ (hne _ hf)] at hh'
      obtain rfl := unique_child hh he hf hh'
      rwa [List.append_cancel_left eq]
  · intro h
    exact Or.inr ⟨e, he, k, h, rfl⟩

private theorem inhabited_entries {σ β : Type*} {t : RadixTrie σ β} (ht : t.Valid)
    (hc : t.RootCompact) : ∃ k b, (k, b) ∈ t.entries := by
  induction ht with
  | @node v es _ _ _ compact ih =>
    rcases v with _ | b
    · have hlen : 2 ≤ es.length := hc.resolve_left (by simp)
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (l := es) (by rintro rfl; simp at hlen)
      obtain ⟨s, b, hb⟩ := ih e he (compact e he)
      exact ⟨e.1 ++ s, b, (at_entries ..).mpr (Or.inr ⟨e, he, s, hb, rfl⟩)⟩
    · exact ⟨[], b, (at_entries ..).mpr (Or.inl ⟨rfl, rfl⟩)⟩

private def arity {σ β : Type*} : RadixTrie σ β → Nat
  | .node _ es => es.length

private def fork {σ β : Type*} (t : RadixTrie σ β) (p : List σ) : Prop :=
  ∃ a b : σ, a ≠ b ∧ (∃ s v, (p ++ a :: s, v) ∈ t.entries) ∧
    ∃ z w, (p ++ b :: z, w) ∈ t.entries

private theorem fork_root {σ β : Type*} {t : RadixTrie σ β} (ht : t.Valid) :
    fork t [] ↔ 2 ≤ arity t := by
  cases ht with
  | @node v es ne hd hv hc =>
    change _ ↔ 2 ≤ es.length
    constructor
    · rintro ⟨a, b, hn, ⟨s, i, hi⟩, z, j, hj⟩
      rcases (at_entries ..).mp hi with ⟨h, _⟩ | ⟨e, he, x, _, hx⟩
      · contradiction
      rcases (at_entries ..).mp hj with ⟨h, _⟩ | ⟨f, hf, y, _, hy⟩
      · contradiction
      have ha := congrArg List.head? hx
      have hb := congrArg List.head? hy
      simp only [List.nil_append, List.head?_cons, List.head?_append_of_ne_nil _ (ne _ he),
        List.head?_append_of_ne_nil _ (ne _ hf)] at ha hb
      rcases es with _ | ⟨g, es⟩
      · simp at he
      cases es with
      | nil =>
        simp only [List.mem_singleton] at he hf
        subst e
        subst f
        exact (hn (Option.some.inj (ha.trans hb.symm))).elim
      | cons => simp
    · intro h
      obtain ⟨e, f, rest, rfl⟩ : ∃ e f rest, es = e :: f :: rest := by
        cases es with
        | nil => simp at h
        | cons e es => cases es with
          | nil => simp at h
          | cons f rest => exact ⟨e, f, rest, rfl⟩
      have he : e ∈ e :: f :: rest := by simp
      have hf : f ∈ e :: f :: rest := by simp
      obtain ⟨s, i, hi⟩ := inhabited_entries (hv _ he) (hc _ he)
      obtain ⟨z, j, hj⟩ := inhabited_entries (hv _ hf) (hc _ hf)
      obtain ⟨a, xs, ha⟩ := List.exists_cons_of_ne_nil (ne _ he)
      obtain ⟨b, ys, hb⟩ := List.exists_cons_of_ne_nil (ne _ hf)
      have hn : a ≠ b := by
        rintro rfl
        exact (List.nodup_cons.mp hd).1 (by simp [ha, hb])
      exact ⟨a, b, hn, ⟨xs ++ s, i, (at_entries ..).mpr (.inr ⟨e, he, s, hi, by simp [ha]⟩)⟩,
        ys ++ z, j, (at_entries ..).mpr (.inr ⟨f, hf, z, hj, by simp [hb]⟩)⟩

private theorem fork_edge {σ β : Type*} {v : Option β} {es : List (List σ × RadixTrie σ β)}
    (ht : (RadixTrie.node v es).Valid) {e : List σ × RadixTrie σ β} (he : e ∈ es) (p : List σ) :
    fork (.node v es) (e.1 ++ p) ↔ fork e.2 p := by
  simp only [fork, List.append_assoc, edge_iff ht he]

private theorem fork_descend {σ β : Type*} {v : Option β}
    {es : List (List σ × RadixTrie σ β)} (ht : (RadixTrie.node v es).Valid)
    {p : List σ} (hp : p ≠ []) (h : fork (.node v es) p) :
    ∃ e ∈ es, ∃ q, p = e.1 ++ q ∧ fork e.2 q := by
  classical
  obtain ⟨a, b, hn, ⟨s, i, hi⟩, z, j, hj⟩ := h
  obtain ⟨ne, hd, hv, hc⟩ := ht
  rcases (at_entries ..).mp hi with ⟨h, _⟩ | ⟨e, he, x, _, hx⟩
  · simp at h
  rcases (at_entries ..).mp hj with ⟨h, _⟩ | ⟨f, hf, y, _, hy⟩
  · simp at h
  have hh := congrArg List.head? hx
  have hh' := congrArg List.head? hy
  simp only [List.head?_append_of_ne_nil _ hp, List.head?_append_of_ne_nil _ (ne _ he)] at hh
  simp only [List.head?_append_of_ne_nil _ hp, List.head?_append_of_ne_nil _ (ne _ hf)] at hh'
  obtain rfl := unique_child hd he hf (hh.symm.trans hh')
  have eq := congrArg₂ RadixTrie.commonPrefix hx hy
  rw [RadixTrie.commonPrefix_append_append, RadixTrie.commonPrefix_cons_cons, ite_eq_right hn,
    List.append_nil, RadixTrie.commonPrefix_append_append] at eq
  refine ⟨e, he, _, eq, (fork_edge (v := v) (.node ne hd hv hc) he _).mp ?_⟩
  rw [← eq]
  exact ⟨a, b, hn, ⟨s, i, hi⟩, z, j, hj⟩

private theorem site_sound {σ β : Type*} {t : RadixTrie σ β} (ht : t.Valid)
    {k : List σ} {u : RadixTrie σ β} (p : List σ) (h : (k, u) ∈ sites p t) :
    ∃ q, k = p ++ q ∧ u.Valid ∧ (q ≠ [] → u.RootCompact) ∧
      (∀ s b, (q ++ s, b) ∈ t.entries ↔ (s, b) ∈ u.entries) ∧ (2 ≤ arity u → fork t q) := by
  induction ht generalizing p with
  | @node v es ne hd hv hc ih =>
    have ht : (RadixTrie.node v es).Valid := .node ne hd hv hc
    rcases (mem_sites ..).mp h with eq | ⟨e, he, hm⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨[], by simp, ht, by simp, by simp, (fork_root ht).mpr⟩
    · obtain ⟨q, eq, hu, comp, ent, br⟩ := ih e he _ hm
      refine ⟨e.1 ++ q, by simpa [List.append_assoc] using eq, hu, ?_, ?_, ?_⟩
      · intro _
        by_cases hq : q = []
        · subst q
          have same : u = e.2 := by
            -- A zero-length path at a child cannot traverse any of its nonempty edges.
            clear ent br hu comp
            have no : ∀ {t : RadixTrie σ β} (p : List σ) (k : List σ) (u : RadixTrie σ β),
                t.Valid → (k, u) ∈ sites p t → p.length ≤ k.length ∧ (k = p → u = t) := by
              intro t p' k' u' ht'
              induction ht' generalizing p' with
              | @node v' es' ne' _ _ _ ih' =>
                intro hm'
                rcases (mem_sites ..).mp hm' with eq' | ⟨f, hf, hh⟩
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq'; simp
                · have ll := (ih' f hf _ hh).1
                  have hn := List.length_pos_iff.mpr (ne' f hf)
                  rw [List.length_append] at ll
                  constructor <;> (try intro eq'; subst k') <;> omega
            exact (no _ _ _ (hv e he) hm).2 (by simpa using eq)
          exact same ▸ hc e he
        · exact comp hq
      · intro s b
        rw [List.append_assoc, edge_iff ht he, ent]
      · exact fun ha => (fork_edge ht he q).mpr (br ha)

private theorem site_complete {σ β : Type*} {t : RadixTrie σ β} (ht : t.Valid)
    (p q : List σ) (h : fork t q) : ∃ u, (p ++ q, u) ∈ sites p t ∧ 2 ≤ arity u := by
  induction ht generalizing p q with
  | @node v es ne hd hv hc ih =>
    have ht : (RadixTrie.node v es).Valid := .node ne hd hv hc
    by_cases eq : q = []
    · subst q
      exact ⟨_, (mem_sites ..).mpr (.inl (by simp)), (fork_root ht).mp h⟩
    · obtain ⟨e, he, s, rfl, hs⟩ := fork_descend ht eq h
      obtain ⟨u, hu, ha⟩ := ih e he (p ++ e.1) s hs
      exact ⟨u, (mem_sites ..).mpr (.inr ⟨e, he, by simpa [List.append_assoc] using hu⟩), ha⟩

/-- Path labels of actual nonroot branching nodes, traversing whole compressed edges in the
row-suffix trie of a finite rectangular matrix. Prefixes inside an edge are not visited. -/
def branchLabels [DecidableEq α] (A : Fin R → Fin C → α) : Finset (List (Symbol R α)) :=
  ((sites [] (suffixTrie A)).filterMap fun (p, t) =>
    if p ≠ [] ∧ 2 ≤ arity t then some p else none).toFinset

private theorem mem_branch [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α)) :
    p ∈ branchLabels A ↔ p ≠ [] ∧ fork (suffixTrie A) p := by
  have ht : (suffixTrie A).Valid := RadixTrie.Valid.buildFrom _
  simp only [branchLabels, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, u⟩, hm, hh⟩
    split at hh
    · rename_i h
      obtain rfl := Option.some.inj hh
      obtain ⟨s, eq, _, _, _, br⟩ := site_sound ht [] hm
      exact ⟨h.1, eq.symm ▸ br h.2⟩
    · contradiction
  · rintro ⟨hn, h⟩
    obtain ⟨u, hu, ha⟩ := site_complete ht [] p h
    exact ⟨(p, u), hu, by simp [hn, ha]⟩

private def trace (A : Fin R → Fin C → α) (i : Fin R) (l n : Nat) :=
  List.ofFn fun k : Fin n => letter A i (l + k.val)

private theorem trace_at (A : Fin R → Fin C → α) (i : Fin R) (l n k : Nat)
    (h : k < (trace A i l n).length) : (trace A i l n)[k] = letter A i (l + k) := by simp [trace]

private theorem trace_prefix (A : Fin R → Fin C → α) (o : Occurrence R C) (p : List (Symbol R α)) :
    p <+: suffixKey A o ↔ p.length ≤ C + 1 - o.2.val ∧ p = trace A o.1 o.2 p.length := by
  rw [List.prefix_iff_getElem]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨by simpa [key_length] using hl, List.ext_getElem (by simp [trace]) ?_⟩
    intro k hk hk'
    rw [h k hk, key_at, trace_at]
  · rintro ⟨hl, he⟩
    refine ⟨by simpa [key_length] using hl, fun k hk => ?_⟩
    have ha := congrArg (fun w : List (Symbol R α) => w[k]?) he
    simpa [List.getElem?_eq_getElem hk, trace, List.getElem?_ofFn, hk, key_at] using ha

private def start (p : List (Symbol R α)) : Nat :=
  match p.head? with
  | some (.inl (l, _)) => l
  | _ => 0

private theorem start_trace (A : Fin R → Fin C → α) (r : Fin R) {l n : Nat}
    (hl : l < C) (hn : 0 < n) : start (trace A r l n) = l := by
  simp [start, trace, List.head?_eq_getElem?, hn, letter, hl]

private theorem followed_iff (A : Fin R → Fin C → α) (o : Occurrence R C)
    (p : List (Symbol R α)) (a : Symbol R α) :
    (∃ s, p ++ a :: s = suffixKey A o) ↔
      o.2.val + p.length ≤ C ∧ p = trace A o.1 o.2 p.length ∧
        a = letter A o.1 (o.2 + p.length) := by
  have ho := o.2.isLt
  constructor
  · rintro ⟨s, he⟩
    have hl := congrArg List.length he
    simp only [List.length_append, List.length_cons, key_length] at hl
    have hp := (trace_prefix A o p).mp ⟨a :: s, he⟩
    have ha := congrArg (fun w : List (Symbol R α) => w[p.length]?) he
    have hi : p.length < (suffixKey A o).length := by rw [key_length]; omega
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_eq_getElem hi, key_at, Option.some.injEq] at ha
    exact ⟨by omega, hp.2, ha⟩
  · rintro ⟨hl, hp, rfl⟩
    have hi : p.length < (suffixKey A o).length := by rw [key_length]; omega
    obtain ⟨s, he⟩ := (trace_prefix A o p).mpr ⟨by omega, hp⟩
    cases s with
    | nil => simp [← he] at hi
    | cons a s =>
      have hh := congrArg (fun w : List (Symbol R α) => w[p.length]?) he
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_eq_getElem hi, key_at, Option.some.injEq] at hh
      exact ⟨s, hh ▸ he⟩

private theorem branch_spec [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α)) :
    p ∈ branchLabels A ↔ p ≠ [] ∧ start p + p.length ≤ C ∧ ∃ i j : Fin R,
      p = trace A i (start p) p.length ∧ p = trace A j (start p) p.length ∧
      letter A i (start p + p.length) ≠ letter A j (start p + p.length) := by
  rw [mem_branch]
  constructor
  · rintro ⟨hn, a, b, hab, ⟨s, i, hi⟩, z, j, hj⟩
    obtain ⟨li, pi, rfl⟩ := (followed_iff A i p a).mp ⟨s, (mem_suffixTrie_entries ..).mp hi⟩
    obtain ⟨lj, pj, rfl⟩ := (followed_iff A j p b).mp ⟨z, (mem_suffixTrie_entries ..).mp hj⟩
    have hp := List.length_pos_iff.mpr hn
    have si : start p = i.2.val := by
      nth_rw 1 [pi]; exact start_trace A _ (by omega) hp
    have sj : start p = j.2.val := by
      nth_rw 1 [pj]; exact start_trace A _ (by omega) hp
    exact ⟨hn, si ▸ li, i.1, j.1, si ▸ pi, sj ▸ pj, by simpa [← si, ← sj] using hab⟩
  · rintro ⟨hn, hl, i, j, pi, pj, hab⟩
    let l : Fin (C + 1) := ⟨start p, by omega⟩
    obtain ⟨s, hs⟩ := (followed_iff A (i, l) p _).mpr ⟨hl, pi, rfl⟩
    obtain ⟨z, hz⟩ := (followed_iff A (j, l) p _).mpr ⟨hl, pj, rfl⟩
    exact ⟨hn, _, _, hab, ⟨s, (i, l), (mem_suffixTrie_entries ..).mpr hs⟩,
      z, (j, l), (mem_suffixTrie_entries ..).mpr hz⟩

/-- Original suffix occurrences in the built matrix trie's entries whose keys extend the
specified label. For a nonempty explicit branch they are exactly its descendant leaves. -/
def leaves [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α)) :=
  (((suffixTrie A).entries.filter fun e => decide (p <+: e.1)).map Prod.snd).toFinset

private def rows [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α)) :=
  (leaves A p).image Prod.fst

private theorem mem_leaves [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α))
    (o : Occurrence R C) : o ∈ leaves A p ↔ p <+: suffixKey A o := by
  simp [leaves, mem_suffixTrie_entries]

private theorem aligned [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    (h : p ∈ branchLabels A) (o : Occurrence R C) : o ∈ leaves A p ↔
      o.2.val = start p ∧ p = trace A o.1 (start p) p.length := by
  obtain ⟨hn, hl, i, _, pi, _, _⟩ := (branch_spec A p).mp h
  have hp := List.length_pos_iff.mpr hn
  rw [mem_leaves, trace_prefix]
  constructor
  · rintro ⟨ho, po⟩
    have head := congrArg (fun w : List (Symbol R α) => w[0]?) (po.symm.trans pi)
    have hb : start p < C := by omega
    simp only [trace, letter, List.length_ofFn, hp, getElem?_pos, List.getElem_ofFn, add_zero, hb,
      ↓reduceDIte, Option.some.injEq] at head
    split at head
    · have he : o.2.val = start p := congrArg Prod.fst (Sum.inl.inj head)
      exact ⟨he, he ▸ po⟩
    · contradiction
  · rintro ⟨ho, po⟩
    rw [ho]
    exact ⟨by omega, po⟩

private theorem mem_rows [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    (hp : p ∈ branchLabels A) (i : Fin R) :
    i ∈ rows A p ↔ p = trace A i (start p) p.length := by
  have hl := ((branch_spec A p).mp hp).2.1
  simp only [rows, Finset.mem_image]
  constructor
  · rintro ⟨o, ho, rfl⟩
    exact ((aligned A hp o).mp ho).2
  · intro h
    exact ⟨(i, ⟨start p, by omega⟩), (aligned A hp _).mpr ⟨rfl, h⟩, rfl⟩

private theorem row_count [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    (hp : p ∈ branchLabels A) : (rows A p).card = (leaves A p).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  exact Prod.ext eq (Fin.ext (((aligned A hp i).mp hi).1.trans ((aligned A hp j).mp hj).1.symm))

private theorem trace_cons (A : Fin R → Fin C → α) (i : Fin R) (l n : Nat) :
    trace A i l (n + 1) = letter A i l :: trace A i (l + 1) n := by
  simp [trace, List.ofFn_succ, Nat.add_left_comm, Nat.add_comm]

private theorem trace_agree (A : Fin R → Fin C → α) (i j : Fin R) (l n : Nat) :
    trace A i l n = trace A j l n ↔
      ∀ k, l ≤ k → k < l + n → letter A i k = letter A j k := by
  constructor
  · intro he k hlo hhi
    have h := congrArg (fun w : List (Symbol R α) => w[k - l]?) he
    have hk : k - l < n := by omega
    simpa [trace, List.getElem?_ofFn, hk, Nat.add_sub_of_le hlo] using h
  · intro h
    apply List.ext_getElem (by simp [trace])
    intro k hk _
    simp only [trace_at]
    simp only [trace, List.length_ofFn] at hk
    exact h _ (by omega) (by omega)

/-- A suffix link between explicit branch labels drops one symbol, not one compressed edge;
its target can also be the root of the constructed matrix trie. -/
@[expose] def SuffixLink [DecidableEq α] (A : Fin R → Fin C → α) (u v : List (Symbol R α)) : Prop :=
  u ∈ branchLabels A ∧ (v = [] ∨ v ∈ branchLabels A) ∧ u.tail = v

private theorem tail_branch [DecidableEq α] (A : Fin R → Fin C → α) {a : Symbol R α}
    {p : List (Symbol R α)} (h : a :: p ∈ branchLabels A) (hn : p ≠ []) :
    p ∈ branchLabels A ∧ start p = start (a :: p) + 1 := by
  obtain ⟨_, hl, i, j, hi, hj, hab⟩ := (branch_spec A _).mp h
  simp only [List.length_cons, trace_cons, List.cons.injEq] at hi hj
  have hp := List.length_pos_iff.mpr hn
  simp only [List.length_cons] at hl hab
  have hs : start p = start (a :: p) + 1 := by
    conv_lhs => rw [hi.2]
    apply start_trace A i (by omega) hp
  refine ⟨(branch_spec A _).mpr ⟨hn, by omega, i, j, hs ▸ hi.2, hs ▸ hj.2, ?_⟩, hs⟩
  simpa only [hs, Nat.add_assoc, Nat.add_comm 1] using hab

/-- Dropping the first symbol of any nonroot branch label of a column-tagged row-suffix trie
lands on an actual branch label or the root. -/
theorem suffixLink_tail [DecidableEq α] (A : Fin R → Fin C → α) {u : List (Symbol R α)}
    (hu : u ∈ branchLabels A) : SuffixLink A u u.tail := by
  refine ⟨hu, ?_, rfl⟩
  rcases u with _ | ⟨a, p⟩
  · simp
  · by_cases h : p = []
    · exact .inl h
    · exact .inr (tail_branch A hu h).1

private theorem link_rows [DecidableEq α] (A : Fin R → Fin C → α) {u p : List (Symbol R α)}
    (hp : p ∈ branchLabels A) (h : SuffixLink A u p) : rows A u ⊆ rows A p := by
  obtain ⟨hu, _, rfl⟩ := h
  cases u with
  | nil => exact fun _ h => h
  | cons a p =>
    obtain ⟨_, hs⟩ := tail_branch A hu ((mem_branch A _).mp hp).1
    intro i hi
    have hi' := (mem_rows A hu i).mp hi
    simp only [List.length_cons, trace_cons, List.cons.injEq] at hi'
    exact (mem_rows A hp i).mpr (hs ▸ hi'.2)

/-- All original row IDs below the given branch can extend left if it starts after column zero
and those rows share one symbol in the immediately preceding column. -/
def canPrepend [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α)) : Prop :=
  ∃ l, start p = l + 1 ∧ ∃ a, ∀ i ∈ rows A p, letter A i l = a

private theorem prefix_branch [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    (hp : p ∈ branchLabels A) (l : Nat) (hs : start p = l + 1) (a : Symbol R α)
    (h : ∀ i ∈ rows A p, letter A i l = a) :
    a :: p ∈ branchLabels A ∧ rows A (a :: p) = rows A p := by
  obtain ⟨_, hl, i, j, hi, hj, hn⟩ := (branch_spec A _).mp hp
  have pre (r : Fin R) (hr : p = trace A r (start p) p.length) :
      a :: p = trace A r l (p.length + 1) := by
    rw [trace_cons, ← hs, ← hr, h r ((mem_rows A hp r).mpr hr)]
  have sa : start (a :: p) = l := by
    rw [pre i hi]; exact start_trace A i (by omega) (by omega)
  have hu : a :: p ∈ branchLabels A := by
    apply (branch_spec A _).mpr
    simp only [sa, List.length_cons, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
    refine ⟨by omega, i, j, pre i hi, pre j hj, ?_⟩
    have eq : l + (p.length + 1) = start p + p.length := by omega
    rwa [eq]
  refine ⟨hu, Finset.Subset.antisymm (link_rows A hp ⟨hu, .inr hp, rfl⟩) ?_⟩
  intro r hr
  exact (mem_rows A hu r).mpr (sa ▸ pre r ((mem_rows A hp r).mp hr))

/-- A nonroot branching label in the tagged suffix trie of a finite matrix admits a common
one-column extension to the left on all its descendant rows exactly when an incoming link
from an actual branching node preserves the number of descendant suffixes. -/
theorem equal_incoming_iff [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    (hp : p ∈ branchLabels A) :
    (∃ u, SuffixLink A u p ∧ (leaves A u).card = (leaves A p).card) ↔ canPrepend A p := by
  constructor
  · rintro ⟨u, h, he⟩
    have eq := Finset.eq_of_subset_of_card_le (link_rows A hp h)
      (by rw [row_count A hp, row_count A h.1, he])
    obtain ⟨hu, _, rfl⟩ := h
    rcases u with _ | ⟨a, p⟩
    · exact (((mem_branch A _).mp hu).1 rfl).elim
    · have hs := (tail_branch A hu ((mem_branch A _).mp hp).1).2
      refine ⟨_, hs, a, ?_⟩
      intro i hi
      have hi' := (mem_rows A hu i).mp (eq ▸ hi)
      rw [List.length_cons, trace_cons] at hi'
      exact (List.cons.inj hi').1.symm
  · rintro ⟨l, hs, a, h⟩
    obtain ⟨hu, he⟩ := prefix_branch A hp l hs a h
    exact ⟨a :: p, ⟨hu, .inr hp, rfl⟩, by rw [← row_count A hu, he, row_count A hp]⟩

/-- In the tagged suffix trie of a finite matrix, a nonroot explicit branch is a MaxNode if
and only if every incoming one-symbol suffix link comes from a branch with strictly fewer
descendant leaves than the target. This includes branches with no incoming links. -/
@[expose] def maxNodes [DecidableEq α] (A : Fin R → Fin C → α) : Finset (List (Symbol R α)) :=
  (branchLabels A).filter fun p => ∀ u ∈ branchLabels A,
    u.tail = p → (leaves A u).card < (leaves A p).card

private theorem mem_max [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α)) :
    p ∈ maxNodes A ↔ p ∈ branchLabels A ∧ ¬ canPrepend A p := by
  rw [maxNodes, Finset.mem_filter]
  refine and_congr_right fun hp => ?_
  rw [← equal_incoming_iff A hp]
  constructor
  · rintro h ⟨u, hu, eq⟩
    exact (h u hu.1 hu.2.2).ne eq
  · intro h u hu ht
    have link : SuffixLink A u p := ⟨hu, .inr hp, ht⟩
    have le := Finset.card_le_card (link_rows A hp link)
    rw [row_count A hu, row_count A hp] at le
    exact lt_of_le_of_ne le fun he => h ⟨u, link, he⟩

/-- A row set with a zero-based, half-open column interval; validity of the interval and
coherence of the selected rows are separate conditions. -/
structure Rectangle (R : Nat) where
  rowIds : Finset (Fin R)
  first : Nat
  stop : Nat
  deriving DecidableEq

/-- On a finite rectangular matrix a reported-domain CCC rectangle has two or more distinct
rows, a positive-width in-bounds interval, and pairwise equal entries on every selected column. -/
@[expose] def Coherent (A : Fin R → Fin C → α) (x : Rectangle R) : Prop :=
  2 ≤ x.rowIds.card ∧ x.first < x.stop ∧ x.stop ≤ C ∧
  ∀ i ∈ x.rowIds, ∀ j ∈ x.rowIds, ∀ k : Fin C, x.first ≤ k.val → k.val < x.stop → A i k = A j k

/-- A positive-width coherent rectangle with at least two rows in a finite matrix is globally
maximal if every coherent rectangle containing both its rows and interval is the same rectangle. -/
@[expose] def Maximal (A : Fin R → Fin C → α) (x : Rectangle R) : Prop :=
  Coherent A x ∧ ∀ y, Coherent A y → x.rowIds ⊆ y.rowIds → y.first ≤ x.first →
    x.stop ≤ y.stop → y = x

private theorem coherent_iff (A : Fin R → Fin C → α) (x : Rectangle R) :
    Coherent A x ↔ 2 ≤ x.rowIds.card ∧ x.first < x.stop ∧ x.stop ≤ C ∧
      ∀ i ∈ x.rowIds, ∀ j ∈ x.rowIds, ∀ k, x.first ≤ k → k < x.stop →
        letter A i k = letter A j k := by
  unfold Coherent
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hx => ?_
  constructor
  · intro h i hi j hj k hl hr
    have hk : k < C := by omega
    simp [letter, hk, h i hi j hj ⟨k, hk⟩ hl hr]
  · intro h i hi j hj k hl hr
    simpa [letter, k.isLt] using h i hi j hj k.val hl hr

/-- Decode a tagged branch label by its descendant row IDs, the first column tag, and its
symbol depth. On an arbitrary list this is a total function, not a validity test. -/
def decode [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α)) : Rectangle R :=
  ⟨rows A p, start p, start p + p.length⟩

/-- For a label beginning with a data symbol tagged by column `l`, the finite matrix trie
returns the distinct row IDs of its matching suffixes and interval `[l, l + length)`.
The formula does not require the label to be an actual branch or its row set to be nonempty. -/
theorem decode_cons_data [DecidableEq α] (A : Fin R → Fin C → α) (l : Nat) (a : α)
    (p : List (Symbol R α)) :
    decode A (.inl (l, a) :: p) =
      ⟨(leaves A (.inl (l, a) :: p)).image Prod.fst, l, l + (p.length + 1)⟩ := by
  simp [decode, rows, start]

/-- A nonroot branch in a finite matrix's tagged suffix trie admits a common left extension
exactly when the preceding column exists and all its decoded rows have one value there. -/
theorem canPrepend_iff [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    (hp : p ∈ branchLabels A) : canPrepend A p ↔ ∃ k : Fin C,
      (decode A p).first = k.val + 1 ∧ ∃ a : α, ∀ r ∈ (decode A p).rowIds, A r k = a := by
  obtain ⟨_, bound, i, _, hi, _, _⟩ := (branch_spec A p).mp hp
  constructor
  · rintro ⟨l, hs, a, agree⟩
    have hlt : l < C := by omega
    let k : Fin C := ⟨l, hlt⟩
    refine ⟨k, hs, A i k, fun r hr => ?_⟩
    have he := (agree r hr).trans (agree i ((mem_rows A hp i).mpr hi)).symm
    simpa [letter, hlt, k] using he
  · rintro ⟨k, hs, a, agree⟩
    refine ⟨k.val, hs, .inl (k.val, a), fun r hr => ?_⟩
    simp [letter, k.isLt, agree r hr]

private theorem decoded_coherent [DecidableEq α] (A : Fin R → Fin C → α)
    {p : List (Symbol R α)} (hp : p ∈ branchLabels A) : Coherent A (decode A p) := by
  obtain ⟨hn, hl, i, j, hi, hj, hab⟩ := (branch_spec A _).mp hp
  have pos := List.length_pos_iff.mpr hn
  apply (coherent_iff A _).mpr
  refine ⟨Finset.one_lt_card.mpr ⟨i, (mem_rows A hp _).mpr hi, j, (mem_rows A hp _).mpr hj,
    fun eq => hab (eq ▸ rfl)⟩, Nat.lt_add_of_pos_right pos, hl, ?_⟩
  intro r hr t ht
  exact (trace_agree ..).mp (((mem_rows A hp r).mp hr).symm.trans ((mem_rows A hp t).mp ht))

/-- A coherent positive-width rectangle with at least two rows of a finite matrix is closed
under adding rows and extending right when every coherent enlargement with the same start
is the original rectangle. -/
@[expose] def RightClosed (A : Fin R → Fin C → α) (x : Rectangle R) : Prop :=
  Coherent A x ∧ ∀ y, Coherent A y → x.rowIds ⊆ y.rowIds → y.first = x.first →
    x.stop ≤ y.stop → y = x

private theorem enclosed [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    (hp : p ∈ branchLabels A) {y : Rectangle R} (hy : Coherent A y) (sub : rows A p ⊆ y.rowIds)
    (lo : y.first ≤ start p) (hi : start p + p.length ≤ y.stop) :
    y.rowIds = rows A p ∧ y.stop = start p + p.length := by
  obtain ⟨_, _, i, j, pi, pj, hij⟩ := (branch_spec A p).mp hp
  have ci := sub ((mem_rows A hp _).mpr pi)
  have cj := sub ((mem_rows A hp _).mpr pj)
  obtain ⟨_, _, _, agree⟩ := (coherent_iff A y).mp hy
  constructor
  · apply Finset.Subset.antisymm _ sub
    intro r hr
    apply (mem_rows A hp r).mpr
    apply pi.trans ((trace_agree ..).mpr ?_)
    intro k hk hk'
    exact agree i ci r hr k (by omega) (by omega)
  · by_contra ne
    exact hij (agree i ci j cj _ (by omega) (by omega))

private theorem decoded_right [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    (hp : p ∈ branchLabels A) : RightClosed A (decode A p) := by
  refine ⟨decoded_coherent A hp, fun y hy hs lo hi => ?_⟩
  obtain ⟨hr, he⟩ := enclosed A hp hy hs lo.le hi
  cases y
  simp_all [decode]

private theorem recover [DecidableEq α] (A : Fin R → Fin C → α) {x : Rectangle R}
    (hx : RightClosed A x) : ∃ p ∈ branchLabels A, decode A p = x := by
  obtain ⟨hc, maxi⟩ := hx
  obtain ⟨card, hn, hc', agree⟩ := (coherent_iff A x).mp hc
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp card
  let n := x.stop - x.first
  let p := trace A i x.first n
  have hn' : 0 < n := by dsimp [n]; omega
  have he : x.first + n = x.stop := by dsimp [n]; omega
  have len : p.length = n := List.length_ofFn
  have st : start p = x.first := start_trace A i (by omega) hn'
  have word (r : Fin R) (hr : r ∈ x.rowIds) : p = trace A r x.first n :=
    (trace_agree ..).mpr fun k h h' => agree i hi r hr k h (he ▸ h')
  have diverge : ∃ r ∈ x.rowIds, letter A i x.stop ≠ letter A r x.stop := by
    by_contra! same
    by_cases hend : x.stop = C
    · have contra := same j hj
      simp [letter, hend, hij] at contra
    · let y : Rectangle R := ⟨x.rowIds, x.first, x.stop + 1⟩
      have cy : Coherent A y := by
        apply (coherent_iff A y).mpr
        refine ⟨card, by change x.first < x.stop + 1; omega, by change x.stop + 1 ≤ C; omega, ?_⟩
        intro r hr t ht k hk hk'
        change k < x.stop + 1 at hk'
        by_cases eq : k = x.stop
        · exact eq ▸ (same r hr).symm.trans (same t ht)
        · exact agree r hr t ht k hk (by omega)
      have eq := congrArg Rectangle.stop (maxi y cy (by rfl) rfl (Nat.le_succ _))
      change x.stop + 1 = x.stop at eq
      omega
  obtain ⟨r, hr, hdiv⟩ := diverge
  have bp : p ∈ branchLabels A := by
    apply (branch_spec A _).mpr
    rw [st, len, he]
    exact ⟨List.length_pos_iff.mp (len ▸ hn'), hc', i, r, rfl, word r hr, hdiv⟩
  refine ⟨p, bp, maxi _ (decoded_coherent A bp) ?_ st (by
    change x.stop ≤ start p + p.length
    rw [st, len, he])⟩
  intro t ht
  apply (mem_rows A bp t).mpr
  rw [st, len]
  exact word t ht

/-- Two actual nonroot branching labels of the finite matrix trie decoding to the same
row set and interval are equal: any one of their rows determines the whole tagged word. -/
theorem decode_injOn [DecidableEq α] (A : Fin R → Fin C → α) :
    Set.InjOn (decode A) (branchLabels A : Set (List (Symbol R α))) := by
  intro p hp q hq eq
  obtain ⟨_, _, i, _, pi, _, _⟩ := (branch_spec A p).mp hp
  have hs : start p = start q := congrArg Rectangle.first eq
  have he : start p + p.length = start q + q.length := congrArg Rectangle.stop eq
  have hr : rows A p = rows A q := congrArg Rectangle.rowIds eq
  have iq := (mem_rows A hq i).mp (hr ▸ (mem_rows A hp i).mpr pi)
  exact pi.trans (by rw [hs, show p.length = q.length by omega, ← iq])

/-- For a finite rectangular matrix, its coherent rectangles with two or more distinct rows
and positive width that cannot gain rows or extend right are exactly the decodings of its
nonroot explicit branching labels. -/
theorem rightClosed_iff [DecidableEq α] (A : Fin R → Fin C → α) (x : Rectangle R) :
    RightClosed A x ↔ ∃ p ∈ branchLabels A, decode A p = x := by
  refine ⟨recover A, ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact decoded_right A hp

private theorem decoded_max [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    (hp : p ∈ branchLabels A) : Maximal A (decode A p) ↔ ¬ canPrepend A p := by
  have co := decoded_coherent A hp
  obtain ⟨card, pos, bound, ag⟩ := (coherent_iff A _).mp co
  change start p < start p + p.length at pos
  constructor
  · rintro ⟨_, maxi⟩ ⟨l, hs, a, ha⟩
    let y : Rectangle R := ⟨rows A p, l, start p + p.length⟩
    have cy : Coherent A y := by
      apply (coherent_iff A y).mpr
      refine ⟨card, by change l < start p + p.length; omega, bound, ?_⟩
      intro i hi j hj k hk hk'
      change l ≤ k at hk
      by_cases eq : k = l
      · exact eq ▸ (ha i hi).trans (ha j hj).symm
      · exact ag i hi j hj k (by change start p ≤ k; omega) hk'
    have eq := congrArg Rectangle.first (maxi y cy (by rfl) (by change l ≤ start p; omega) (by rfl))
    change l = start p at eq
    omega
  · intro h
    refine ⟨co, fun y hy sub lo hi => ?_⟩
    obtain ⟨hr, he⟩ := enclosed A hp hy sub lo hi
    change y.first ≤ start p at lo
    have hs : y.first = start p := by
      by_contra ne
      apply h
      obtain ⟨i, hi', _, _, _⟩ := Finset.one_lt_card.mp card
      refine ⟨start p - 1, by omega, letter A i (start p - 1), ?_⟩
      intro j hj
      exact ((coherent_iff A y).mp hy).2.2.2 j (sub hj) i (sub hi') _ (by omega) (by omega)
    cases y
    simp_all [decode]

/-- Exact decoded output for finite matrix input: a row set and half-open interval for each
nonroot branching label that survives the incoming leaf-count test. No time bound is asserted. -/
def maximalRectangles [DecidableEq α] (A : Fin R → Fin C → α) : Finset (Rectangle R) :=
  (maxNodes A).image (decode A)

/-- For any finite rectangular matrix over symbols with decidable equality, a rectangle is output
exactly when its column interval is in bounds and has positive width, it selects at least two
distinct rows, all selected rows agree in every selected column, and no coherent rectangle
strictly contains it in the componentwise row-set and column-interval order. -/
theorem mem_maximalRectangles_iff [DecidableEq α] (A : Fin R → Fin C → α) (x : Rectangle R) :
    x ∈ maximalRectangles A ↔ Maximal A x := by
  rw [maximalRectangles, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hb, hl⟩ := (mem_max A p).mp hp
    exact (decoded_max A hb).mpr hl
  · intro h
    obtain ⟨p, hb, rfl⟩ := recover A ⟨h.1, fun y hy sub eq hi => h.2 y hy sub eq.le hi⟩
    exact ⟨p, (mem_max A _).mpr ⟨hb, (decoded_max A hb).mp h⟩, rfl⟩

/-- An actual endpoint in the built row-suffix trie: the label is the concatenation of the
whole edges traversed from the root, and the subtree is the one reached there. -/
def NodeAt [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α))
    (t : RadixTrie (Symbol R α) (Occurrence R C)) : Prop := (p, t) ∈ sites [] (suffixTrie A)

private theorem entry_site {σ β : Type*} (t : RadixTrie σ β) (ht : t.Valid) (p k : List σ)
    (o : β) (h : (k, o) ∈ t.entries) : ∃ es, (p++k, RadixTrie.node (some o) es) ∈ sites p t := by
  induction ht generalizing p k with
  | @node v es _ _ _ _ ih =>
    rcases (at_entries ..).mp h with ⟨rfl, rfl⟩ | ⟨e, he, s, hs, rfl⟩
    · exact ⟨es, (mem_sites ..).mpr (.inl (by simp))⟩
    · obtain ⟨fs, hf⟩ := ih e he (p++e.1) s hs
      exact ⟨fs, (mem_sites ..).mpr (.inr ⟨e, he, by simpa [List.append_assoc] using hf⟩)⟩

private theorem value_leaf [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)}
    {o : Occurrence R C} {es} (hp : NodeAt A p (.node (some o) es)) : es = [] := by
  obtain ⟨q, rfl, hv, _, ent, _⟩ := site_sound (RadixTrie.Valid.buildFrom (inputs A)) [] hp
  obtain ⟨hne, _, valid, compact⟩ := hv
  have key : p = suffixKey A o := (mem_suffixTrie_entries ..).mp (by
    simpa [suffixTrie] using (ent [] o).mpr ((at_entries ..).mpr (.inl ⟨rfl, rfl⟩)))
  by_contra h
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil es h
  obtain ⟨s, b, hs⟩ := inhabited_entries (valid e he) (compact e he)
  have ext : p ++ (e.1 ++ s) = suffixKey A b := (mem_suffixTrie_entries ..).mp
    ((ent _ _).mpr ((at_entries ..).mpr (.inr ⟨e, he, s, hs, rfl⟩)))
  have pref : suffixKey A o <+: suffixKey A b := ⟨_, key ▸ ext⟩
  obtain rfl := (suffixKey_prefix_iff ..).mp pref
  rw [← key] at ext
  have hl := congrArg List.length ext
  have hpos := List.length_pos_iff.mpr (hne e he)
  simp only [List.length_append] at hl
  omega

/-- For a finite matrix, the concrete leaf with payload `(row, start)` is reached at exactly
that occurrence's terminated suffix, including the marker-only suffix at the last start. -/
theorem leaf_iff [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α))
    (o : Occurrence R C) : NodeAt A p (.node (some o) []) ↔ p = suffixKey A o := by
  constructor
  · intro h
    obtain ⟨q, rfl, _, _, ent, _⟩ := site_sound (RadixTrie.Valid.buildFrom (inputs A)) [] h
    apply (mem_suffixTrie_entries ..).mp
    simpa [suffixTrie] using (ent [] o).mpr ((at_entries ..).mpr (.inl ⟨rfl, rfl⟩))
  · intro h
    obtain ⟨es, he⟩ := entry_site _ (RadixTrie.Valid.buildFrom (inputs A)) [] p o
      ((mem_suffixTrie_entries ..).mpr h)
    have site : NodeAt A p (.node (some o) es) := he
    rwa [value_leaf A site] at site

/-- Every nonroot leaf of a finite matrix's constructed trie has a payload. The empty trie
may have a valueless root, which is deliberately excluded. -/
theorem nonroot_leaf_has_value [DecidableEq α] (A : Fin R → Fin C → α)
    {p : List (Symbol R α)} {v} (hn : p ≠ []) (hs : NodeAt A p (.node v [])) : v ≠ none := by
  obtain ⟨q, rfl, _, compact, _, _⟩ := site_sound (RadixTrie.Valid.buildFrom (inputs A)) [] hs
  exact (compact hn).resolve_right (by change ¬ 2 ≤ 0; decide)

/-- Below an actual endpoint in the constructed trie of a finite matrix, the suffix occurrences
whose keys begin with its path label are precisely the payloads of entries in its subtree. -/
theorem mem_leaves_iff_descendant [DecidableEq α] (A : Fin R → Fin C → α)
    {p : List (Symbol R α)} {t} (hp : NodeAt A p t) (o : Occurrence R C) :
    o ∈ leaves A p ↔ ∃ s, (s, o) ∈ t.entries := by
  obtain ⟨q, rfl, _, _, ent, _⟩ := site_sound (RadixTrie.Valid.buildFrom (inputs A)) [] hp
  rw [mem_leaves]
  constructor
  · rintro ⟨s, he⟩
    exact ⟨s, (ent s o).mp ((mem_suffixTrie_entries ..).mpr he)⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (mem_suffixTrie_entries ..).mp ((ent s o).mpr hs)⟩

/-- Decoding all nonroot MaxNodes of a finite matrix preserves their count: different
surviving labels never describe the same row set and interval. -/
theorem card_maximalRectangles [DecidableEq α] (A : Fin R → Fin C → α) :
    (maximalRectangles A).card = (maxNodes A).card := by
  apply Finset.card_image_of_injOn
  exact fun p hp q hq => decode_injOn A ((mem_max A p).mp hp).1 ((mem_max A q).mp hq).1

/-- In the constructed trie of a finite rectangular matrix, the nonroot branch labels are
exactly the nonempty paths ending at an actual node with at least two outgoing edges. -/
theorem mem_branchLabels_iff [DecidableEq α] (A : Fin R → Fin C → α) (p : List (Symbol R α)) :
    p ∈ branchLabels A ↔ p ≠ [] ∧ ∃ v es, NodeAt A p (.node v es) ∧ 2 ≤ es.length := by
  constructor
  · intro hp
    obtain ⟨hn, h⟩ := (mem_branch A p).mp hp
    obtain ⟨t, hm, ha⟩ := site_complete (RadixTrie.Valid.buildFrom (inputs A)) [] p h
    cases t with
    | node v es => exact ⟨hn, v, es, hm, ha⟩
  · rintro ⟨hn, v, es, h, ha⟩
    obtain ⟨q, rfl, _, _, _, br⟩ := site_sound (RadixTrie.Valid.buildFrom (inputs A)) [] h
    exact (mem_branch A _).mpr ⟨hn, br ha⟩

/-- A finite matrix with fewer than two rows or no columns yields no positive-width
maximal rectangles supported by at least two distinct row IDs. -/
theorem maximalRectangles_empty [DecidableEq α] (A : Fin R → Fin C → α) (h : R < 2 ∨ C = 0) :
    maximalRectangles A = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨card, pos, le, _⟩ := ((mem_maximalRectangles_iff A x).mp hx).1
  have bound : x.rowIds.card ≤ R := by simpa using x.rowIds.card_le_univ
  omega

/-- At any actual endpoint of the finite matrix trie, counting distinct descendant occurrences
counts the subtree entries without removing any multiplicities. Each stored value is at a leaf. -/
theorem leaf_count [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)} {t}
    (h : NodeAt A p t) : (leaves A p).card = t.entries.length := by
  have he : leaves A p = (t.entries.map Prod.snd).toFinset := by
    ext o
    simp [mem_leaves_iff_descendant A h]
  obtain ⟨q, rfl, ht, _, ent, _⟩ := site_sound (RadixTrie.Valid.buildFrom (inputs A)) [] h
  have nd : t.entries.Nodup := List.Nodup.of_map Prod.fst ht.keys_nodup
  have hd : (t.entries.map Prod.snd).Nodup := by
    apply nd.map_on
    rintro ⟨s, i⟩ hi ⟨z, j⟩ hj eq
    obtain rfl : i = j := eq
    have left := (mem_suffixTrie_entries A _ i).mp ((ent s i).mpr hi)
    have right := (mem_suffixTrie_entries A _ i).mp ((ent z i).mpr hj)
    exact Prod.ext (List.append_cancel_left (left.trans right.symm)) rfl
  rw [he, List.toFinset_card_of_nodup hd, List.length_map]

private theorem site_unique {σ β : Type*} {t : RadixTrie σ β} (ht : t.Valid)
    (p k : List σ) (u w : RadixTrie σ β) (hu : (k, u) ∈ sites p t) (hw : (k, w) ∈ sites p t) :
    u = w := by
  induction ht generalizing p with
  | @node v es ne hd hv hc ih =>
    rcases (mem_sites ..).mp hu with root | ⟨e, he, child⟩ <;>
      rcases (mem_sites ..).mp hw with root' | ⟨f, hf, child'⟩
    · exact (Prod.mk.inj root).2.trans (Prod.mk.inj root').2.symm
    · obtain ⟨q, eq, _⟩ := site_sound (hv f hf) _ child'
      have hl := congrArg List.length (eq.symm.trans (Prod.mk.inj root).1)
      have hn := List.length_pos_iff.mpr (ne _ hf)
      simp only [List.length_append] at hl
      omega
    · obtain ⟨q, eq, _⟩ := site_sound (hv e he) _ child
      have hl := congrArg List.length (eq.symm.trans (Prod.mk.inj root').1)
      have hn := List.length_pos_iff.mpr (ne _ he)
      simp only [List.length_append] at hl
      omega
    · obtain ⟨q, eq, _⟩ := site_sound (hv e he) _ child
      obtain ⟨s, eq', _⟩ := site_sound (hv f hf) _ child'
      have same := eq.symm.trans eq'
      simp only [List.append_assoc, List.append_cancel_left_eq] at same
      have hh := congrArg List.head? same
      rw [List.head?_append_of_ne_nil _ (ne _ he), List.head?_append_of_ne_nil _ (ne _ hf)] at hh
      obtain rfl := unique_child hd he hf hh
      exact ih e he _ child child'

/-- A single whole-edge path label cannot address two different subtrees in the compressed
row-suffix trie built from a finite matrix. -/
theorem nodeAt_unique [DecidableEq α] (A : Fin R → Fin C → α) {p : List (Symbol R α)} {u v}
    (hu : NodeAt A p u) (hv : NodeAt A p v) : u = v :=
  site_unique (RadixTrie.Valid.buildFrom (inputs A)) [] p u v hu hv

private theorem shrink (A : Fin R → Fin C → α) {x y : Rectangle R} (hy : Coherent A y)
    (hc : 2 ≤ x.rowIds.card) (hs : x.rowIds ⊆ y.rowIds) (hp : x.first < x.stop)
    (hl : y.first ≤ x.first) (hr : x.stop ≤ y.stop) : Coherent A x :=
  ⟨hc, hp, hr.trans hy.2.2.1, fun i hi j hj k lo up =>
    hy.2.2.2 i (hs hi) j (hs hj) k (hl.trans lo) (up.trans_le hr)⟩

/-- For a finite matrix, global maximality of a positive-width coherent rectangle with at
least two rows is equivalent to forbidding three single steps: adding a missing row,
adding the preceding column if it exists, and adding the next column. Coherence itself
requires that the enlarged interval remain in bounds. -/
theorem maximal_iff_no_step (A : Fin R → Fin C → α) (x : Rectangle R) :
    Maximal A x ↔ Coherent A x ∧
      (∀ i ∉ x.rowIds, ¬ Coherent A {x with rowIds := insert i x.rowIds}) ∧
      (0 < x.first → ¬ Coherent A {x with first := x.first - 1}) ∧
      ¬ Coherent A {x with stop := x.stop + 1} := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_, ?_, ?_⟩
    · intro i hi hy
      have eq := congrArg Rectangle.rowIds (h _ hy (Finset.subset_insert ..) le_rfl le_rfl)
      exact hi (eq ▸ Finset.mem_insert_self i x.rowIds)
    · intro hp hy
      have eq := congrArg Rectangle.first (h _ hy (by rfl) (Nat.sub_le ..) le_rfl)
      change x.first - 1 = x.first at eq
      omega
    · intro hy
      have eq := congrArg Rectangle.stop (h _ hy (by rfl) le_rfl (Nat.le_succ _))
      change x.stop + 1 = x.stop at eq
      omega
  · rintro ⟨hc, rowsMax, leftMax, rightMax⟩
    refine ⟨hc, fun y hy hs hl hr => ?_⟩
    have eq : y.rowIds = x.rowIds := by
      refine Finset.Subset.antisymm (fun i hi => ?_) hs
      by_contra hn
      exact rowsMax i hn (shrink A hy (hc.1.trans (Finset.card_le_card (Finset.subset_insert ..)))
        (Finset.insert_subset hi hs) hc.2.1 hl hr)
    have lo : y.first = x.first := by
      by_contra hn
      apply leftMax (by omega)
      apply shrink A (x := {x with first := x.first - 1}) hy hc.1 hs _ _ hr
      · change x.first - 1 < x.stop
        exact (Nat.sub_le ..).trans_lt hc.2.1
      · change y.first ≤ x.first - 1
        omega
    have up : y.stop = x.stop := by
      by_contra hn
      exact rightMax (shrink A hy hc.1 hs (hc.2.1.trans (Nat.lt_succ_self _)) hl
        (by change x.stop + 1 ≤ y.stop; omega))
    cases x
    cases y
    simp_all

/-- For an incoming one-symbol link between two nonroot matrix-trie branches, equal leaf
counts are equivalent to equal original row-ID sets on the decoded rectangles. -/
theorem link_leaf_count_eq_iff [DecidableEq α] (A : Fin R → Fin C → α)
    {u p : List (Symbol R α)} (hp : p ∈ branchLabels A) (h : SuffixLink A u p) :
    (leaves A u).card = (leaves A p).card ↔ (decode A u).rowIds = (decode A p).rowIds := by
  change _ ↔ rows A u = rows A p
  rw [← row_count A hp, ← row_count A h.1]
  exact ⟨fun e => Finset.eq_of_subset_of_card_le (link_rows A hp h) e.ge, congrArg Finset.card⟩

end Cslib.Bioinformatics.CCC
