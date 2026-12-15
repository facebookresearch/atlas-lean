/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackEdgeKeyList
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFramedMember
import Mathlib.Tactic.SplitIfs

/-!
# Answer an adjacency query about the original RF graph on TM2

Generate the undirected key for the two queried vertices and search the
verified key table. The query also checks that the vertices differ, as in
`SimpleGraph.fromRel`. The key table is preserved for subsequent queries.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The first six query stacks generate an undirected key.**

Source: derived here. -/
def adjacencyKeyStacks (k : Fin 9 ↪ K) : Fin 6 ↪ K where
  toFun i := k (Fin.castLE (by decide : 6 ≤ 9) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 9 => j.val) (k.injective h))

/-- **Place the preserved table at stack 6 and the query key at stack 2.**

Source: derived here. -/
def adjacencySearchStacks (k : Fin 9 ↪ K) : Fin 7 ↪ K where
  toFun i := k ⟨if i.val < 2 then 6 + i.val else if i.val = 6 then 8 else i.val, by
    split_ifs <;> omega⟩
  inj' := by
    intro a b h
    have he := congrArg (fun i : Fin 9 => i.val) (k.injective h)
    change (if a.val < 2 then 6 + a.val else if a.val = 6 then 8 else a.val) =
      (if b.val < 2 then 6 + b.val else if b.val = 6 then 8 else b.val) at he
    apply Fin.ext
    split_ifs at he <;> omega

/-- **Search the original graph's key table for an adjacent pair.** The two vertex words are
consumed. All indicated scratch stacks, including the temporary query key, finish empty.

Source: derived here. -/
noncomputable def stackAdjacency (k : Fin 9 ↪ K) : Program K Bool :=
  bind (equalWord (k 0) (k 1) (k 3) (k 4)) fun same =>
    bind (stackEdgeKey (adjacencyKeyStacks k)) fun _ =>
      bind (framedMember (adjacencySearchStacks k)) fun found =>
        bind (clear (k 2)) fun _ => pure (!same && found)

private theorem adjacency_payload_length (u v : ℕ) :
    (bitEncode (undirectedEdgeKey (u, v))).length ≤
      2 * ((encodeNat u).length + (encodeNat v).length) + 1 := by
  have h := edgeKeyList_length_le [(u, v)]
  change (delimit (bitEncode (undirectedEdgeKey (u, v))) ++ ([] : List Bool)).length ≤
      2 * ((delimit (encodeNat u) ++ ([] : List Bool)).length +
        (delimit (encodeNat v) ++ ([] : List Bool)).length) at h
  simp only [List.append_nil, length_delimit] at h
  omega

private theorem encodeNat_same_iff {n : ℕ} (u v : Fin n) :
    encodeNat u.val = encodeNat v.val ↔ u = v := by
  constructor
  · intro h
    apply Fin.ext
    simpa only [decode_encodeNat] using congrArg decodeNat h
  · rintro rfl
    rfl

private theorem encoded_key_membership (t : TreeCode) (u v : Fin t.1.length) :
    bitEncode (undirectedEdgeKey (u.val, v.val)) ∈ (t.2.map undirectedEdgeKey).map bitEncode ↔
      undirectedEdgeKey (u.val, v.val) ∈ t.2.map undirectedEdgeKey := by
  constructor
  · intro h
    obtain ⟨p, hp, hp'⟩ := List.mem_map.mp h
    have he : p = undirectedEdgeKey (u.val, v.val) := by
      simpa only [bitDecode_bitEncode, Option.some.injEq] using
        congrArg (bitDecode (α := ℕ × ℕ)) hp'
    exact he ▸ hp
  · intro h
    exact List.mem_map.mpr ⟨_, h, rfl⟩

/-- **The checked adjacency query uses the original graph relation exactly.** The time bound
is polynomial in the raw binary word lengths. The table remains available after either answer.

Source: derived here. -/
theorem stackAdjacency_run (k : Fin 9 ↪ K) (S : Store K) (t : TreeCode)
    (u v : Fin t.1.length) (hu : S (k 0) = encodeNat u.val) (hv : S (k 1) = encodeNat v.val)
    (ht : S (k 6) = bitEncode (t.2.map undirectedEdgeKey))
    (he : ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → i ≠ 6 → S (k i) = []) :
    let L := (S (k 6)).length
    let N := (S (k 0)).length + (S (k 1)).length
    Works (stackAdjacency k) ((L + 1) * (2 * L + 6 * N + 11) + 3 * L + 12 * N + 24) S
      (some (decide ((graph t).Adj u v), setTwo S (k 0) (k 1) [] [])) := by
  let a := k 0
  let b := k 1
  let key := k 2
  let table := k 6
  let word := bitEncode (undirectedEdgeKey (u.val, v.val))
  let words := (t.2.map undirectedEdgeKey).map (bitEncode (α := ℕ × ℕ))
  let Z := setTwo S a b [] []
  let T := update Z key word
  let A := stackEdgeKey (adjacencyKeyStacks k)
  let B := framedMember (adjacencySearchStacks k)
  let post (same found : Bool) : Program K Bool := bind (clear key) fun _ => pure (!same && found)
  let tail (same : Bool) := bind A fun _ => bind B (post same)
  let same := decide (u = v)
  let found := decide (word ∈ words)
  have hd : Distinct4 a b (k 3) (k 4) :=
    ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
      k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
  have hEq : Works (equalWord a b (k 3) (k 4)) (3 * (S a).length + 3) S (some (same, S)) := by
    have h := equalWord_run a b (k 3) (k 4) hd S
      (he _ (by decide) (by decide) (by decide)) (he _ (by decide) (by decide) (by decide))
    have hEq : S a = S b ↔ u = v := by
      rw [show S a = encodeNat u.val from hu, show S b = encodeNat v.val from hv]
      exact encodeNat_same_iff u v
    simpa only [hEq] using h
  have hA := stackEdgeKey_run (adjacencyKeyStacks k) S u.val v.val hu hv
    (he _ (by decide) (by decide) (by decide)) (he _ (by decide) (by decide) (by decide))
    (he _ (by decide) (by decide) (by decide))
  change Works A (6 * ((S a).length + (S b).length) + 10) S
    (some ((), update Z key (word ++ S key))) at hA
  have hkey : S key = [] := he _ (by decide) (by decide) (by decide)
  have hA' : Works A (6 * ((S a).length + (S b).length) + 10) S (some ((), T)) := by
    simpa only [hkey, List.append_nil] using hA
  have hkeep {i : Fin 9} (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) : T (k i) = S (k i) := by
    simp only [T, Z, setTwo, a, b, key, update_of_ne (k.injective.ne h0),
      update_of_ne (k.injective.ne h1), update_of_ne (k.injective.ne h2)]
  have hT (i : Fin 9) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) (h6 : i ≠ 6) :
      T (k i) = [] := (hkeep h0 h1 h2).trans (he i h0 h1 h6)
  have hTtable : T table = S table := hkeep (by decide) (by decide) (by decide)
  have hTkey : T key = word := update_self _ _ _
  have hWords : T table = (words.map delimit).flatten := hTtable.trans ht
  have hB := framedMember_run (adjacencySearchStacks k) T words hWords
    (hT 7 (by decide) (by decide) (by decide) (by decide))
    (hT 3 (by decide) (by decide) (by decide) (by decide))
    (hT 4 (by decide) (by decide) (by decide) (by decide))
    (hT 5 (by decide) (by decide) (by decide) (by decide))
    (hT 8 (by decide) (by decide) (by decide) (by decide))
  change Works B (((T table).length + 1) *
      (2 * (T table).length + 3 * (T key).length + 8) + 3 * (T table).length + 4) T
    (some (decide (T key ∈ words), T)) at hB
  rw [hTtable, hTkey] at hB
  have hZ : Z key = [] := by
    have ha : key ≠ a := k.injective.ne (by decide)
    have hb : key ≠ b := k.injective.ne (by decide)
    simp only [Z, setTwo, update_of_ne ha, update_of_ne hb, hkey]
  have hstate : update T key [] = Z := by
    unfold T
    rw [update_idem, ← hZ, update_eq_self]
  have hclear := clear_run key T
  rw [hTkey, hstate] at hclear
  have hw : word.length ≤ 2 * ((S a).length + (S b).length) + 1 := by
    rw [show S a = encodeNat u.val from hu, show S b = encodeNat v.val from hv]
    exact adjacency_payload_length u.val v.val
  have hAnswer : (!same && found) = decide ((graph t).Adj u v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [same, found, word, words, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, encoded_key_membership, graph_adj_iff_key_mem]
  have h := bind_some (q := tail) hEq
    (bind_some (q := fun _ : Unit => bind B (post same)) hA'
      (bind_some (q := post same) hB
        (bind_some (q := fun _ : Unit => pure (!same && found)) hclear
          (pure_run (!same && found) Z))))
  rw [hAnswer] at h
  have hs : ((S table).length + 1) * (2 * (S table).length + 3 * word.length + 8) ≤
      ((S table).length + 1) * (2 * (S table).length + 6 * ((S a).length + (S b).length) + 11) :=
    Nat.mul_le_mul_left _ (by omega)
  change Works (bind (equalWord a b (k 3) (k 4)) tail)
    (((S table).length + 1) * (2 * (S table).length + 6 * ((S a).length + (S b).length) + 11) +
      3 * (S table).length + 12 * ((S a).length + (S b).length) + 24) S _
  exact h.mono (by omega)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
