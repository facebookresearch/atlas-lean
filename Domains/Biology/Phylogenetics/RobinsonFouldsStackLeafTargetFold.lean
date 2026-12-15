/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeafRow
public import Domains.Biology.Phylogenetics.RobinsonFouldsRawLeafMatching
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCounterLoop

/-!
# Check every source leaf and emit its canonical target

The physical vertex count bounds the number of rows. Fold over the original
source vertices in order, ignoring nonleaves. Each source leaf with a valid
target contributes one framed entry; prepending makes their final order
reversed. A malformed local match rejects without changing the specification.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The local row uses the first 19 of the fold's stacks.
def leafFoldLocalSlots (k : Fin 21 ↪ K) : Fin 19 ↪ K where
  toFun i := k (Fin.castLE (by decide : 19 ≤ 21) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 21 => j.val) (k.injective h))

-- The physical fuel is at 19; slots 1 and 2 hold the current binary and unary vertex.
def leafFoldCounterSlots (k : Fin 21 ↪ K) : Fin 4 ↪ K :=
  (⟨![19, 1, 2, 20], by decide⟩ : Fin 4 ↪ Fin 21).trans k

/-- **Check every source leaf and write precisely its canonical targets in reverse order.**

Source: derived here. -/
noncomputable def stackFoldLeafTargets (k : Fin 21 ↪ K) : Program K Unit :=
  counterFold (leafFoldCounterSlots k) (stackLeafRow (leafFoldLocalSlots k))

-- The expected output at a row, including a possible pre-existing suffix.
def leafFoldPrefixWord (t : TreeCode) (rows : List ℕ) (out : List Bool) (i : ℕ) : List Bool :=
  bitEncode (leafTargetPrefix t rows i).reverse ++ out

private theorem leafFoldPrefixWord_succ (t : TreeCode) (rows : List ℕ) (out : List Bool)
    (i : Fin t.1.length) : leafFoldPrefixWord t rows out (i.val + 1) =
      match leafTargetAt t rows i with
      | none => leafFoldPrefixWord t rows out i.val
      | some j => delimit (encodeNat j) ++ leafFoldPrefixWord t rows out i.val := by
  unfold leafFoldPrefixWord
  rw [leafTargetPrefix_succ t rows i]
  cases h : leafTargetAt t rows i with
  | none => rfl
  | some j =>
    change (delimit (bitEncode j) ++ bitEncode (leafTargetPrefix t rows i.val).reverse) ++ out = _
    rw [BinaryNatEncoding.bitEncode_nat, List.append_assoc]

/-- **A canonical leaf index bounded by a physical count fits in that many bits.**

Source: derived here. -/
theorem leaf_fold_index_length {i n : ℕ} (hi : i ≤ n) : (encodeNat i).length ≤ n := by
  have hn : n < 2 ^ n := by
    clear hi
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  exact hi.trans_lt hn

open Classical in
/-- **Actual bounded fold checking the original local matching condition.** It presupposes
validated framing and the original row count, but no claim about surjectivity or uniqueness.
The counter consumes its private fuel while all tables are preserved.

Source: derived here. -/
theorem stackFoldLeafTargets_run (k : Fin 21 ↪ K) (S : Store K) (t s : TreeCode)
    (ht : SimpleEdgeList t) (hs : SimpleEdgeList s) (rows : List ℕ) (B : ℕ)
    (h0 : S (k 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h1 : S (k 1) = []) (h2 : S (k 2) = [])
    (h3 : bitDecode (α := List ℕ) (S (k 3)) = some rows) (hRows : rows.length = t.1.length)
    (h4 : S (k 4) = encodeNat s.1.length) (h5 : (S (k 5)).length = s.1.length)
    (h6 : S (k 6) = bitEncode (s.2.map Prod.fst ++ s.2.map Prod.snd))
    (h7 : bitDecode (α := List ℕ) (S (k 7)) = some t.1)
    (h8 : bitDecode (α := List ℕ) (S (k 8)) = some s.1)
    (he : ∀ i : Fin 21, 10 ≤ i.val → i ≠ 19 → S (k i) = [])
    (hf : (S (k 19)).length = t.1.length)
    (hb : ∀ i : Fin 21, i ≠ 9 → (S (k i)).length ≤ B) :
    Works (stackFoldLeafTargets k) ((t.1.length + 1) * (leafRowCost B + 2 * B + 6)) S
      (if ∀ l : Leaf t, ∃ v : Leaf s, LeafRow rows l v ∧ leafLabel t l = leafLabel s v then
        some ((), update (counterStore (leafFoldCounterSlots k) S 0 t.1.length) (k 9)
          (bitEncode (leafTargets t rows).reverse ++ S (k 9))) else none) := by
  let n := t.1.length
  let F := leafFoldCounterSlots k
  let R := leafFoldLocalSlots k
  let P := stackLeafRow R
  let out := k 9
  let word := leafFoldPrefixWord t rows (S out)
  let states (i : ℕ) := update (counterStore F S 0 i) out (word i)
  let passes (i : ℕ) := if h : i < n then decide (LocalLeafTarget t s rows ⟨i, h⟩) else false
  have nB : n ≤ B := by
    have h := hb 19 (by decide)
    rw [hf] at h
    exact h
  have hStateOther (i : ℕ) (j : Fin 21) (h₁ : j ≠ 19) (h₂ : j ≠ 1) (h₃ : j ≠ 2)
      (h₄ : j ≠ 9) : states i (k j) = S (k j) := by
    change (update (update (setTwo S (k 19) (k 1) ((S (k 19)).drop i) (encodeNat (0 + i)))
      (k 2) (List.replicate i true ++ S (k 2))) out (word i)) (k j) = _
    simp only [setTwo, out, update_of_ne (k.injective.ne h₁), update_of_ne (k.injective.ne h₂),
      update_of_ne (k.injective.ne h₃), update_of_ne (k.injective.ne h₄)]
  have hStateFuel (i : ℕ) : states i (k 19) = (S (k 19)).drop i := by
    change (update (update (setTwo S (k 19) (k 1) ((S (k 19)).drop i) (encodeNat (0 + i)))
      (k 2) (List.replicate i true ++ S (k 2))) out (word i)) (k 19) = _
    simp only [setTwo, out, update_self,
      update_of_ne (k.injective.ne (by decide : (19 : Fin 21) ≠ 9)),
      update_of_ne (k.injective.ne (by decide : (19 : Fin 21) ≠ 2)),
      update_of_ne (k.injective.ne (by decide : (19 : Fin 21) ≠ 1))]
  have hStateBin (i : ℕ) : states i (k 1) = encodeNat i := by
    change (update (update (setTwo S (k 19) (k 1) ((S (k 19)).drop i) (encodeNat (0 + i)))
      (k 2) (List.replicate i true ++ S (k 2))) out (word i)) (k 1) = _
    simp only [setTwo, out, update_self, Nat.zero_add,
      update_of_ne (k.injective.ne (by decide : (1 : Fin 21) ≠ 9)),
      update_of_ne (k.injective.ne (by decide : (1 : Fin 21) ≠ 2))]
  have hStateUnary (i : ℕ) : (states i (k 2)).length = i := by
    change ((update (update (setTwo S (k 19) (k 1) ((S (k 19)).drop i) (encodeNat (0 + i)))
      (k 2) (List.replicate i true ++ S (k 2))) out (word i)) (k 2)).length = _
    simp only [out, update_self, h2, List.append_nil, List.length_replicate,
      update_of_ne (k.injective.ne (by decide : (2 : Fin 21) ≠ 9))]
  have hEnd : states n (F 0) = [] := by
    change states n (k 19) = []
    rw [hStateFuel, show n = (S (k 19)).length from hf.symm, List.drop_length]
  have hLive (i : ℕ) (hi : i < n) : states i (F 0) ≠ [] := by
    intro h
    change states i (k 19) = [] at h
    have hLen := congrArg List.length h
    rw [hStateFuel, List.length_drop, hf, List.length_nil] at hLen
    omega
  have hCounterRows (i : ℕ) (hi : i < n) :
      CounterFoldRow F P (states i) (states (i + 1)) (0 + i) B (leafRowCost B) (passes i) := by
    let U := states i
    let V := update U out (word (i + 1))
    let u : Fin t.1.length := ⟨i, hi⟩
    have hiRows : i < rows.length := by rw [hRows]; exact hi
    let j := rows[i]
    have hAt : rows[u.val]? = some j := List.getElem?_eq_getElem hiRows
    have hd (x : Fin 21) (hx : x ≠ 19) (ha : x ≠ 1) (hb : x ≠ 2) (hc : x ≠ 9) :
        U (k x) = S (k x) := hStateOther i x hx ha hb hc
    have hEmpty (x : Fin 19) (hx : 10 ≤ x.val) : U (R x) = [] := by
      let x' : Fin 21 := Fin.castLE (by decide : 19 ≤ 21) x
      have hlt : x'.val < 19 := x.isLt
      have hge : 10 ≤ x'.val := hx
      have hne : x' ≠ 19 := by intro H; rw [H] at hlt; omega
      have h₁ : x' ≠ 1 := by intro H; rw [H] at hge; omega
      have h₂ : x' ≠ 2 := by intro H; rw [H] at hge; omega
      have h₉ : x' ≠ 9 := by intro H; rw [H] at hge; omega
      exact (hd x' hne h₁ h₂ h₉).trans (he x' hx hne)
    have hBounds (x : Fin 19) (hx : x ≠ 9) : (U (R x)).length ≤ B := by
      let x' : Fin 21 := Fin.castLE (by decide : 19 ≤ 21) x
      have hlt : x'.val < 19 := x.isLt
      have hne : x' ≠ 19 := by intro H; rw [H] at hlt; omega
      have h9 : x' ≠ 9 := fun H => hx (Fin.ext (congrArg (fun z : Fin 21 => z.val) H))
      change (states i (k x')).length ≤ B
      by_cases h1' : x' = 1
      · rw [h1', hStateBin]
        exact (leaf_fold_index_length hi.le).trans nB
      by_cases h2' : x' = 2
      · rw [h2', hStateUnary]
        exact hi.le.trans nB
      rw [hStateOther i x' hne h1' h2' h9]
      exact hb x' h9
    have hU3 : U (R 3) = S (k 3) := hd 3 (by decide) (by decide) (by decide) (by decide)
    have hU7 : U (R 7) = S (k 7) := hd 7 (by decide) (by decide) (by decide) (by decide)
    have hU8 : U (R 8) = S (k 8) := hd 8 (by decide) (by decide) (by decide) (by decide)
    have hR := stackLeafRow_run R U t s u ht hs rows j B
      ((hd 0 (by decide) (by decide) (by decide) (by decide)).trans h0)
      (hStateBin i) (hStateUnary i) (by rwa [hU3]) hAt
      ((hd 4 (by decide) (by decide) (by decide) (by decide)).trans h4)
      ((congrArg List.length (hd 5 (by decide) (by decide) (by decide) (by decide))).trans h5)
      ((hd 6 (by decide) (by decide) (by decide) (by decide)).trans h6)
      (by rwa [hU7]) (by rwa [hU8]) hEmpty hBounds
    have hsWord : U (R 9) = word i := update_self _ _ _
    have hWord := leafFoldPrefixWord_succ t rows (S out) u
    have hRun : Works P (leafRowCost B) U
        (if LocalLeafTarget t s rows u then some ((), V) else none) := by
      by_cases hLeaf : (graph t).degree u = 1
      · have hw : word (i + 1) = delimit (encodeNat j) ++ word i := by
          simpa only [leafTargetAt, ite_eq_left hLeaf, hAt] using hWord
        by_cases hLoc : LocalLeafTarget t s rows u
        · obtain ⟨hv, hGood⟩ := (localLeafTarget_iff t s rows u j hLeaf hAt).mp hLoc
          rw [ite_eq_left hLeaf, dite_eq_left hv, ite_eq_left hGood] at hR
          rw [ite_eq_left hLoc]
          change Works P (leafRowCost B) U (some ((), update U (R 9) (word (i + 1))))
          rw [hw]
          rw [hsWord] at hR
          exact hR
        · rw [ite_eq_left hLeaf] at hR
          rw [ite_eq_right hLoc]
          by_cases hv : j < s.1.length
          · have hn : ¬ ((graph s).degree (⟨j, hv⟩ : Fin s.1.length) = 1 ∧
                t.1.get u = s.1.get ⟨j, hv⟩) := fun H =>
              hLoc ((localLeafTarget_iff t s rows u j hLeaf hAt).mpr ⟨hv, H⟩)
            rw [dite_eq_left hv, ite_eq_right hn] at hR
            exact hR
          · rw [dite_eq_right hv] at hR
            exact hR
      · have hLoc : LocalLeafTarget t s rows u := fun h => (hLeaf h).elim
        have hw : word (i + 1) = word i := by
          simpa only [leafTargetAt, ite_eq_right hLeaf] using hWord
        have hV : V = U := by
          unfold V
          rw [hw, ← show U out = word i from hsWord, update_eq_self]
        rw [ite_eq_right hLeaf] at hR
        rw [ite_eq_left hLoc, hV]
        exact hR
    have hpass : passes i = decide (LocalLeafTarget t s rows u) := by
      simp only [passes, dite_eq_left hi, u]
    have hout0 : out ≠ F 0 := k.injective.ne (by decide : (9 : Fin 21) ≠ 19)
    have hout1 : out ≠ F 1 := k.injective.ne (by decide : (9 : Fin 21) ≠ 1)
    have hout2 : out ≠ F 2 := k.injective.ne (by decide : (9 : Fin 21) ≠ 2)
    have hV1 : V (F 1) = encodeNat i :=
      (update_of_ne hout1.symm _ _).trans (hStateBin i)
    have hV3 : V (F 3) = [] := by
      have h : F 3 ≠ out := k.injective.ne (by decide : (20 : Fin 21) ≠ 9)
      exact (update_of_ne h _ _).trans
        ((hd 20 (by decide) (by decide) (by decide) (by decide)).trans
          (he 20 (by decide) (by decide)))
    have hNext : counterStore F V (0 + i) 1 = states (i + 1) := by
      have hV : V = update (counterStore F S 0 i) out (word (i + 1)) := by
        unfold V U states
        rw [update_idem]
      change counterStore F V (0 + i) 1 = update (counterStore F S 0 (i + 1)) out (word (i + 1))
      rw [hV, counterStore_update_else F _ _ _ out _ hout0 hout1 hout2, counterStore_succ]
    unfold CounterFoldRow
    rw [hpass]
    by_cases hLocal : LocalLeafTarget t s rows u
    · simp only [decide_eq_true hLocal]
      rw [ite_eq_left hLocal] at hRun
      exact ⟨V, hRun, by rw [Nat.zero_add]; exact hV1, hV3,
        by rw [hV1]; exact (leaf_fold_index_length hi.le).trans nB, hNext⟩
    · simp only [decide_eq_false hLocal, Bool.false_eq_true, ite_false]
      rw [ite_eq_right hLocal] at hRun
      exact hRun
  have h := counterFold_run F P states n 0 B (leafRowCost B) passes hEnd hLive hCounterRows
  have hInit : states 0 = S := by
    change update (counterStore F S 0 0) out (word 0) = S
    rw [counterStore_zero F S 0 (show S (F 1) = encodeNat 0 from h1),
      show word 0 = S out from rfl, update_eq_self]
  have hAll : (∀ i < n, passes i = true) ↔
      ∀ l : Leaf t, ∃ v : Leaf s, LeafRow rows l v ∧ leafLabel t l = leafLabel s v := by
    constructor
    · intro H l
      have hi : l.1.val < n := l.1.isLt
      have hLocal := H l.1.val hi
      simp only [passes, dite_eq_left hi, decide_eq_true_eq] at hLocal
      exact hLocal l.2
    · intro H i hi
      simp only [passes, dite_eq_left hi, decide_eq_true_eq]
      intro hl
      exact H ⟨⟨i, hi⟩, hl⟩
  have hWordFinal : word n = bitEncode (leafTargets t rows).reverse ++ S out := by
    dsimp only [word, leafFoldPrefixWord]
    rw [show n = t.1.length from rfl, leafTargetPrefix_all]
  rw [hInit] at h
  simpa only [stackFoldLeafTargets, hAll, states, hWordFinal] using h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
