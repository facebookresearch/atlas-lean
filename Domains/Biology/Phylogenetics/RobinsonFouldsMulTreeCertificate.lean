/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMulTreesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# Leaf certificates for Robinson–Foulds distance

A vertex-index table represents a consistent matching between the input leaves.
The table has quadratic encoded size in the original bitstring input, even when
its labels or threshold have large binary values.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

-- The row of `l` contains the vertex index of the corresponding leaf `k`.
def LeafRow {t s : TreeCode} (rows : List ℕ) (l : Leaf t) (k : Leaf s) : Prop :=
  rows[l.1.val]? = some k.1.val

/-- **A raw table for the original leaf bijection.**
A table is a consistent matching when it defines a total injective map on the first leaf
set, covers the second leaf set, and preserves the original label of every matched pair.
Rows at nonleaves are irrelevant.

Source: introduced here. -/
def IsLeafMatch (t s : TreeCode) (rows : List ℕ) : Prop :=
  rows.length = t.1.length ∧
  (∀ l : Leaf t, ∃ k : Leaf s, LeafRow rows l k ∧ leafLabel t l = leafLabel s k) ∧
  (∀ l l' : Leaf t, rows[l.1.val]? = rows[l'.1.val]? → l = l') ∧
  ∀ k : Leaf s, ∃ l : Leaf t, LeafRow rows l k

private theorem leafRow_unique {t s : TreeCode} {rows : List ℕ} {l : Leaf t} {k k' : Leaf s}
    (h : LeafRow rows l k) (h' : LeafRow rows l k') : k = k' := by
  apply Subtype.ext
  apply Fin.ext
  exact Option.some.inj (h.symm.trans h')

/-- **A checked row table gives a consistent leaf bijection.**
A checked table determines a consistent bijection whose vertex indices agree with its rows.

Source: derived here. -/
theorem IsLeafMatch.exists_equiv {t s : TreeCode} {rows : List ℕ}
    (hm : IsLeafMatch t s rows) :
    ∃ e : Leaf t ≃ Leaf s, Consistent t s e ∧ ∀ l, LeafRow rows l (e l) := by
  classical
  let f : Leaf t → Leaf s := fun l => Classical.choose (hm.2.1 l)
  have hf (l : Leaf t) : LeafRow rows l (f l) ∧ leafLabel t l = leafLabel s (f l) :=
    Classical.choose_spec (hm.2.1 l)
  have hinj : Function.Injective f := by
    intro l l' h
    apply hm.2.2.1 l l'
    calc
      rows[l.1.val]? = some (f l).1.val := (hf l).1
      _ = some (f l').1.val := congrArg (fun k : Leaf s => some k.1.val) h
      _ = rows[l'.1.val]? := (hf l').1.symm
  have hsurj : Function.Surjective f := by
    intro k
    obtain ⟨l, hl⟩ := hm.2.2.2 k
    exact ⟨l, leafRow_unique (hf l).1 hl⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun l => (hf l).2, fun l => (hf l).1⟩

/-- **Consistent leaf matching preserves label multiplicities.**
A consistent leaf matching already ensures equality of every original label's multiplicity.

Source: derived here. -/
theorem Consistent.matchingMultiplicities {t s : TreeCode} {e : Leaf t ≃ Leaf s}
    (he : Consistent t s e) : MatchingMultiplicities t s := by
  intro a
  exact Fintype.card_congr (e.subtypeEquiv fun l => by rw [he l])

private def rowsOfEquiv {t s : TreeCode} (e : Leaf t ≃ Leaf s) : List ℕ :=
  List.ofFn fun v : Fin t.1.length =>
    if h : (graph t).degree v = 1 then (e ⟨v, h⟩).1.val else 0

private theorem leafRow_rowsOfEquiv {t s : TreeCode} (e : Leaf t ≃ Leaf s) (l : Leaf t) :
    LeafRow (rowsOfEquiv e) l (e l) := by
  unfold LeafRow rowsOfEquiv
  simp [l.1.isLt, l.2]

private theorem rowsOfEquiv_isLeafMatch {t s : TreeCode} (e : Leaf t ≃ Leaf s)
    (he : Consistent t s e) : IsLeafMatch t s (rowsOfEquiv e) := by
  refine ⟨by simp [rowsOfEquiv], fun l => ⟨e l, leafRow_rowsOfEquiv e l, he l⟩, ?_, ?_⟩
  · intro l l' h
    apply e.injective
    exact leafRow_unique (leafRow_rowsOfEquiv e l)
      (show LeafRow (rowsOfEquiv e) l (e l') from h.trans (leafRow_rowsOfEquiv e l'))
  · intro k
    refine ⟨e.symm k, ?_⟩
    simpa using (leafRow_rowsOfEquiv e (e.symm k))

private theorem rowsOfEquiv_entries_le {t s : TreeCode} (e : Leaf t ≃ Leaf s)
    {a : ℕ} (ha : a ∈ rowsOfEquiv e) : a ≤ s.1.length := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  split
  · exact (e ⟨i, ‹_›⟩).1.isLt.le
  · exact Nat.zero_le _

/-- **Both decoded vertex counts are bounded by the raw word length.**
Both vertex counts are bounded by the raw input length, even for a noncanonical decode.

Source: derived here. -/
theorem decodedTreeVertexBounds {x : List Bool} {t s : TreeCode}
    {d : Bool × ℕ} (h : bitDecode x = some (t, s, d)) :
    t.1.length ≤ x.length ∧ s.1.length ≤ x.length := by
  obtain ⟨a, rest, rfl, ha, hrest⟩ := decoded_pair_parts h
  obtain ⟨b, tail, rfl, hb, _⟩ := decoded_pair_parts hrest
  rcases t with ⟨u, es⟩
  rcases s with ⟨v, fs⟩
  have ht := decoded_fst_list_length_le ha
  have hs := decoded_fst_list_length_le hb
  simp only [List.length_append, length_delimit]
  omega

/-- **Every consistent leaf matching has a bounded row encoding.**
Any consistent differentiation of a decoded instance can be encoded by a table of at most
`(n+1)(2(n+1)+1)` bits, where `n` is the raw input length. This does not assume the input was
canonically encoded.

Source: derived here. -/
theorem exists_boundedLeafTable {x : List Bool} {t s : TreeCode} {d : Bool × ℕ}
    (hd : bitDecode x = some (t, s, d)) (e : Leaf t ≃ Leaf s) (he : Consistent t s e) :
    ∃ rows : List ℕ, IsLeafMatch t s rows ∧ (∀ l, LeafRow rows l (e l)) ∧
      (bitEncode rows).length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) := by
  obtain ⟨ht, hs⟩ := decodedTreeVertexBounds hd
  refine ⟨rowsOfEquiv e, rowsOfEquiv_isLeafMatch e he, leafRow_rowsOfEquiv e, ?_⟩
  apply bounded_nat_list_encode_length_le
  · simpa only [rowsOfEquiv, List.length_ofFn] using ht.trans (Nat.le_succ _)
  · intro a ha
    exact Nat.lt_succ_of_le ((rowsOfEquiv_entries_le e ha).trans hs)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
