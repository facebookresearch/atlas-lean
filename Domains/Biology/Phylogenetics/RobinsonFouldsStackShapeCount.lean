/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsEdgeCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBinaryListLength
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames

/-!
# Verify the original tree-shape edge count on TM2

Count the framed keys in a disposable copy of the checked edge table. Compare
the successor of that count to the number of vertices. The canonical edge
table and vertex count are both preserved for further certificate checks.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding TM2Program
open Cslib.Complexity.PolynomialEncoding (decode_list_nat decoded_list_length_le)
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Place the framed count on stacks 2–5.**

Source: derived here. -/
def shapeCountStacks (k : Fin 6 ↪ K) : Fin 4 ↪ K where
  toFun i := k ⟨2 + i.val, by omega⟩
  inj' := by
    intro i j he
    have h := congrArg (fun q : Fin 6 => q.val) (k.injective he)
    change 2 + i.val = 2 + j.val at h
    exact Fin.ext (by omega)

/-- **Check that there is one fewer undirected edge than vertices.** Stacks 0 and 1 hold the
canonical key table and vertex count; the remaining four stacks are disposable scratch.

Source: derived here. -/
noncomputable def stackShapeEdgeCount (k : Fin 6 ↪ K) : Program K Bool :=
  bind (copy (k 0) (k 2) (k 3)) fun _ =>
    bind (binaryNatListLength (shapeCountStacks k)) fun _ =>
      bind (bump (k 5) (k 3)) fun _ =>
        bind (equalWord (k 5) (k 1) (k 3) (k 4)) fun same =>
          bind (clear (k 5)) fun _ => pure same

private theorem word_list_count_decode (words : List (List Bool)) :
    bitDecode (α := List ℕ) (words.map delimit).flatten = some (words.map decodeNat) := by
  rw [decode_list_nat, undelimitBlocks_flatten_delimit]
  rfl

private theorem encodeNat_length_le_of_le {m L : ℕ} (hm : m ≤ L) : (encodeNat m).length ≤ L := by
  have hpow : L < 2 ^ L := by
    clear hm
    induction L with
    | zero => decide
    | succ L ih => rw [pow_succ]; omega
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  exact hm.trans_lt hpow

/-- **Actual edge-count check against the original graph cardinality.** The comparison is
against `edgeFinset.card + 1`, justified by the checked simple edge list, rather than the size
of a differently defined graph. The run restores all stacks.

Source: derived here. -/
theorem stackShapeEdgeCount_run (k : Fin 6 ↪ K) (S : Store K) (t : TreeCode)
    (hSimple : SimpleEdgeList t) (ht : S (k 0) = bitEncode (t.2.map undirectedEdgeKey))
    (hn : S (k 1) = encodeNat t.1.length) (he : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → S (k i) = []) :
    let L := (S (k 0)).length
    Works (stackShapeEdgeCount k) ((L + 1) * (2 * L + 4) + 16 * L + 18) S
      (some (decide ((graph t).edgeFinset.card + 1 = t.1.length), S)) := by
  let a := k 0
  let n := k 1
  let raw := k 2
  let s := k 3
  let r := k 4
  let b := k 5
  let U := update S raw (S a)
  let V := update S b (encodeNat t.2.length)
  let T := update S b (encodeNat (t.2.length + 1))
  let P := copy a raw s
  let Q := binaryNatListLength (shapeCountStacks k)
  let R := bump b s
  let E := equalWord b n s r
  let finish (same : Bool) : Program K Bool := bind (clear b) fun _ => pure same
  let words := (t.2.map undirectedEdgeKey).map (bitEncode (α := ℕ × ℕ))
  let ns := words.map decodeNat
  have hlen : ns.length = t.2.length := by simp only [ns, words, List.length_map]
  have hraw : S raw = [] := he _ (by decide) (by decide)
  have hs : S s = [] := he _ (by decide) (by decide)
  have hb : S b = [] := he _ (by decide) (by decide)
  have hP : Works P (2 * (S a).length + 2) S (some ((), U)) := by
    have h := copy_run a raw s (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S hs
    simpa only [hraw, List.append_nil] using h
  have hU {i : Fin 6} (hi : i ≠ 2) : U (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hUr : U raw = S a := update_self _ _ _
  have hdec : bitDecode (α := List ℕ) (S a) = some ns := by
    have h : S a = (words.map delimit).flatten := ht
    rw [h]
    exact word_list_count_decode _
  have hQ := binaryNatListLength_run (shapeCountStacks k) U
    ((hU (by decide)).trans hs) ((hU (by decide)).trans (he _ (by decide) (by decide)))
    ((hU (by decide)).trans hb)
  change Works Q (4 * (U raw).length + 2 +
    ((U raw).length + 1) * (2 * (U raw).length + 4)) U
    ((bitDecode (α := List ℕ) (U raw)).map fun as =>
      ((), setTwo U raw b [] (encodeNat as.length))) at hQ
  have hstate : setTwo U raw b [] (encodeNat t.2.length) = V := by
    unfold U V setTwo
    rw [update_idem, ← hraw, update_eq_self]
  rw [hUr, hdec, Option.map_some, hlen, hstate] at hQ
  have hvb : V b = encodeNat t.2.length := update_self _ _ _
  have hvs : V s = [] := (update_of_ne (k.injective.ne (by decide : (3 : Fin 6) ≠ 5)) _ _).trans hs
  have hR := bump_run b s (k.injective.ne (by decide)) V hvs
  have hNext : Works R (2 * (encodeNat t.2.length).length + 2) V (some ((), T)) := by
    simpa only [hvb, Cslib.Complexity.PolynomialEncoding.BinarySucc.incBits_encodeNat,
      V, T, update_idem] using hR
  have hnT : T n = encodeNat t.1.length :=
    (update_of_ne (k.injective.ne (by decide : (1 : Fin 6) ≠ 5)) _ _).trans hn
  have htB : T b = encodeNat (t.2.length + 1) := update_self _ _ _
  have hd : Distinct4 b n s r :=
    ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
      k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
  have htS : T s = [] :=
    (update_of_ne (k.injective.ne (by decide : (3 : Fin 6) ≠ 5)) _ _).trans hs
  have htR : T r = [] :=
    (update_of_ne (k.injective.ne (by decide : (4 : Fin 6) ≠ 5)) _ _).trans
      (he _ (by decide) (by decide))
  have hword : (T b = T n) ↔ (graph t).edgeFinset.card + 1 = t.1.length := by
    rw [htB, hnT, card_edgeFinset_eq_length_of_simple t hSimple]
    constructor
    · intro h
      simpa only [decode_encodeNat] using congrArg decodeNat h
    · exact congrArg encodeNat
  let answer := decide ((graph t).edgeFinset.card + 1 = t.1.length)
  have hE : Works E (3 * (encodeNat (t.2.length + 1)).length + 3) T (some (answer, T)) := by
    have hE := equalWord_run b n s r hd T htS htR
    have heq : decide (T b = T n) = answer := by
      apply Bool.eq_iff_iff.mpr
      simp only [answer, decide_eq_true_eq, hword]
    rw [heq] at hE
    simpa only [htB] using hE
  have hclear := clear_run b T
  have hend : update T b [] = S := by unfold T; rw [update_idem, ← hb, update_eq_self]
  rw [htB, hend] at hclear
  have h := bind_some (q := fun _ : Unit => bind Q fun _ => bind R fun _ => bind E finish) hP
    (bind_some (q := fun _ : Unit => bind R fun _ => bind E finish) hQ
      (bind_some (q := fun _ : Unit => bind E finish) hNext
        (bind_some (q := finish) hE (bind_some (q := fun _ : Unit => pure answer)
          hclear (pure_run answer S)))))
  have hcount := decoded_list_length_le hdec
  rw [hlen] at hcount
  have hBits := encodeNat_length_le_of_le hcount
  have hBits' := encodeNat_length_le_of_le (Nat.add_le_add_right hcount 1)
  change Works (bind P (fun _ => bind Q (fun _ => bind R (fun _ => bind E finish))))
    (((S a).length + 1) * (2 * (S a).length + 4) + 16 * (S a).length + 18) S _
  exact h.mono (by omega)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
