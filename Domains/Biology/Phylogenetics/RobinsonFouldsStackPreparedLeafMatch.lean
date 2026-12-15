/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackTargetMultiplicity
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCheckNatTableLength
import Mathlib.Tactic.GCongr

/-!
# Check the complete original leaf matching on prepared graphs

Require the raw row count, check all source leaf labels while collecting their
canonical targets, then require one occurrence of each target leaf. This is
exactly the original leaf-bijection condition. The original raw row word and
both prepared graphs remain available for the projected split computation.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Check the original raw rows with the canonical source count in slot 21.
def leafMatchLengthSlots : Fin 8 ↪ Fin 22 := ⟨![3, 21, 10, 11, 12, 13, 14, 15], by decide⟩

-- The source fold occupies the first 21 stacks.
def leafMatchFoldStacks (k : Fin 22 ↪ K) : Fin 21 ↪ K where
  toFun i := k (Fin.castLE (by decide : 21 ≤ 22) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 22 => j.val) (k.injective h))

-- The target scanner uses the prepared target endpoints/count and the emitted targets.
def leafMatchCoverageSlots : Fin 12 ↪ Fin 22 :=
  ⟨![6, 10, 9, 11, 12, 13, 14, 15, 5, 16, 17, 18], by decide⟩

/-- **Check the exact original leaf matching on the prepared raw fields.**

Source: derived here. -/
noncomputable def stackPreparedLeafMatch (k : Fin 22 ↪ K) : Program K Unit :=
  bind (checkNatTableLength (leafMatchLengthSlots.trans k)) fun _ =>
    bind (stackFoldLeafTargets (leafMatchFoldStacks k)) fun _ =>
      bind (stackScanTargetMultiplicity (leafMatchCoverageSlots.trans k)) fun _ => pure ()

-- The exact time charged to a target scan with its prepared data.
def leafCoverageCost (n L N : ℕ) : ℕ :=
  2 * n + 2 + ((n + 1) * (targetMultiplicityCost L N n + 2 * n + 6) + (n + 1 + (n + 1 + 1)))

/-- **The uniform polynomial budget for the original prepared leaf-matching check.**

Source: derived here. -/
def preparedLeafMatchCost (B : ℕ) : ℕ :=
  natTableLengthCheckCost B B + ((B + 1) * (leafRowCost B + 2 * B + 6) +
    (leafCoverageCost B B (B * (2 * B + 1)) + 1))

-- A successful scan retains exactly the emitted canonical leaf targets and its final counters.
def preparedLeafMatchStore (k : Fin 22 ↪ K) (S : Store K) (t : TreeCode)
    (rows : List ℕ) : Store K :=
  update (counterStore (leafFoldCounterSlots (leafMatchFoldStacks k)) S 0 t.1.length)
    (k 9) (bitEncode (leafTargets t rows).reverse)

private theorem leaf_targets_word_length (t s : TreeCode) (rows : List ℕ) (B : ℕ)
    (ht : t.1.length ≤ B) (hs : s.1.length ≤ B)
    (h : ∀ l : Leaf t, ∃ v : Leaf s, LeafRow rows l v ∧ leafLabel t l = leafLabel s v) :
    (bitEncode (leafTargets t rows).reverse).length ≤ B * (2 * B + 1) := by
  have hlen : (leafTargets t rows).reverse.length ≤ B := by
    rw [List.length_reverse]
    unfold leafTargets
    have h₀ : ((List.finRange t.1.length).filterMap (leafTargetAt t rows)).length ≤
        (List.finRange t.1.length).length := List.length_filterMap_le _ _
    rw [List.length_finRange] at h₀
    exact h₀.trans ht
  have hBounds (x : ℕ) (hx : x ∈ (leafTargets t rows).reverse) : x.size ≤ B := by
    rw [List.mem_reverse] at hx
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hx
    by_cases hLeaf : (graph t).degree i = 1
    · have hr : rows[i.val]? = some x := by simpa only [leafTargetAt, ite_eq_left hLeaf] using hi
      obtain ⟨v, hv, _⟩ := h ⟨i, hLeaf⟩
      have he : x = v.1.val := Option.some.inj (hr.symm.trans hv)
      rw [he, ← BinaryNatEncoding.length_encodeNat]
      exact (leaf_fold_index_length v.1.isLt.le).trans hs
    · simp only [leafTargetAt, ite_eq_right hLeaf, reduceCtorEq] at hi
  exact (list_nat_encode_length_le _ B hBounds).trans (Nat.mul_le_mul_right _ hlen)

open Classical in
/-- **Actual bounded run for the whole original `IsLeafMatch` test on prepared input.**
The exact raw row count, labels, totality, injectivity and coverage are all enforced.

Source: derived here. -/
theorem stackPreparedLeafMatch_run (k : Fin 22 ↪ K) (S : Store K) (t s : TreeCode)
    (ht : SimpleEdgeList t) (hs : SimpleEdgeList s) (rows : List ℕ) (B : ℕ)
    (h0 : S (k 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h1 : S (k 1) = []) (h2 : S (k 2) = [])
    (h3 : bitDecode (α := List ℕ) (S (k 3)) = some rows)
    (h4 : S (k 4) = encodeNat s.1.length) (h5 : (S (k 5)).length = s.1.length)
    (h6 : S (k 6) = bitEncode (s.2.map Prod.fst ++ s.2.map Prod.snd))
    (h7 : bitDecode (α := List ℕ) (S (k 7)) = some t.1)
    (h8 : bitDecode (α := List ℕ) (S (k 8)) = some s.1) (h9 : S (k 9) = [])
    (he : ∀ i : Fin 22, 10 ≤ i.val → i ≠ 19 → i ≠ 21 → S (k i) = [])
    (hf : (S (k 19)).length = t.1.length) (hn : S (k 21) = encodeNat t.1.length)
    (hb : ∀ i : Fin 22, (S (k i)).length ≤ B) :
    Works (stackPreparedLeafMatch k) (preparedLeafMatchCost B) S
      (if IsLeafMatch t s rows then some ((), preparedLeafMatchStore k S t rows) else none) := by
  let kl := leafMatchLengthSlots.trans k
  let kf := leafMatchFoldStacks k
  let kc := leafMatchCoverageSlots.trans k
  let F := leafFoldCounterSlots kf
  let P := checkNatTableLength kl
  let Q := stackFoldLeafTargets kf
  let R := stackScanTargetMultiplicity kc
  let T := preparedLeafMatchStore k S t rows
  let pCost := natTableLengthCheckCost B B
  let qCost := (B + 1) * (leafRowCost B + 2 * B + 6)
  let rCost := leafCoverageCost B B (B * (2 * B + 1))
  let localOK := ∀ l : Leaf t, ∃ v : Leaf s, LeafRow rows l v ∧ leafLabel t l = leafLabel s v
  let coverOK := ∀ v : Leaf s, (leafTargets t rows).count v.1.val = 1
  let tail (_ : Unit) := bind R (fun _ => pure ())
  let afterLength (_ : Unit) := bind Q tail
  have tB : t.1.length ≤ B := hf ▸ hb 19
  have sB : s.1.length ≤ B := h5 ▸ hb 5
  have hls : ∀ i : Fin 8, 2 ≤ i.val → 10 ≤ (leafMatchLengthSlots i).val ∧
      leafMatchLengthSlots i ≠ 19 ∧ leafMatchLengthSlots i ≠ 21 := by decide
  have hP := checkNatTableLength_run kl S t.1.length hn fun i hi =>
    he _ (hls i hi).1 (hls i hi).2.1 (hls i hi).2.2
  change Works P (natTableLengthCheckCost (S (k 3)).length (S (k 21)).length) S
    ((bitDecode (α := List ℕ) (S (k 3))).bind fun xs =>
      if xs.length = t.1.length then some ((), S) else none) at hP
  rw [h3] at hP
  have hp : Works P pCost S (if rows.length = t.1.length then some ((), S) else none) := by
    apply hP.mono
    have h3b := hb 3
    have h21b := hb 21
    dsimp only [pCost, natTableLengthCheckCost]
    gcongr
  have hSpec : IsLeafMatch t s rows ↔ rows.length = t.1.length ∧ localOK ∧ coverOK :=
    isLeafMatch_iff_leafTargets t s rows
  change Works (bind P afterLength) (pCost + (qCost + (rCost + 1))) S _
  by_cases hr : rows.length = t.1.length
  · rw [ite_eq_left hr] at hp
    have hfE (i : Fin 21) (hi : 10 ≤ i.val) (hn19 : i ≠ 19) : S (kf i) = [] := by
      let j : Fin 22 := Fin.castLE (by decide : 21 ≤ 22) i
      have h19 : j ≠ 19 := fun H => hn19 (Fin.ext (congrArg (fun x : Fin 22 => x.val) H))
      have h21 : j ≠ 21 := by
        have hj : j.val < 21 := i.isLt
        intro H
        rw [H] at hj
        omega
      exact he j hi h19 h21
    have hq := stackFoldLeafTargets_run kf S t s ht hs rows B
      h0 h1 h2 h3 hr h4 h5 h6 h7 h8 hfE hf (fun i _ => hb (Fin.castLE (by decide : 21 ≤ 22) i))
    have hQ : Works Q qCost S (if localOK then some ((), T) else none) := by
      change Works Q ((t.1.length + 1) * (leafRowCost B + 2 * B + 6)) S
        (if localOK then some ((), update (counterStore F S 0 t.1.length) (k 9)
          (bitEncode (leafTargets t rows).reverse ++ S (k 9))) else none) at hq
      rw [h9, List.append_nil] at hq
      exact hq.mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right tB 1))
    by_cases hl : localOK
    · rw [ite_eq_left hl] at hQ
      have hd (i : Fin 22) (h19 : i ≠ 19) (h1 : i ≠ 1) (h2 : i ≠ 2) (h9 : i ≠ 9) :
          T (k i) = S (k i) := by
        change (update (update (setTwo S (k 19) (k 1) ((S (k 19)).drop t.1.length)
          (encodeNat (0 + t.1.length))) (k 2) (List.replicate t.1.length true ++ S (k 2)))
          (k 9) (bitEncode (leafTargets t rows).reverse)) (k i) = _
        simp only [setTwo, update_of_ne (k.injective.ne h19), update_of_ne (k.injective.ne h1),
          update_of_ne (k.injective.ne h2), update_of_ne (k.injective.ne h9)]
      have hR0 : T (kc 0) = S (k 6) := hd 6 (by decide) (by decide) (by decide) (by decide)
      have hR8 : T (kc 8) = S (k 5) := hd 5 (by decide) (by decide) (by decide) (by decide)
      have hR2 : T (kc 2) = bitEncode (leafTargets t rows).reverse := update_self _ _ _
      have hR1 : T (kc 1) = [] :=
        (hd 10 (by decide) (by decide) (by decide) (by decide)).trans
          (he 10 (by decide) (by decide) (by decide))
      have hcs : ∀ i : Fin 12, 3 ≤ i.val → i ≠ 8 →
          10 ≤ (leafMatchCoverageSlots i).val ∧ leafMatchCoverageSlots i ≠ 19 ∧
            leafMatchCoverageSlots i ≠ 21 ∧ leafMatchCoverageSlots i ≠ 1 ∧
            leafMatchCoverageSlots i ≠ 2 ∧ leafMatchCoverageSlots i ≠ 9 := by decide
      have hR := stackScanTargetMultiplicity_run kc T s hs (leafTargets t rows).reverse
        (hR0.trans h6) hR1 hR2 ((congrArg List.length hR8).trans h5) (fun i h₁ h₂ => by
          obtain ⟨hlo, h19, h21, h1, h2, h9⟩ := hcs i h₁ h₂
          exact (hd _ h19 h1 h2 h9).trans (he _ hlo h19 h21))
      change Works R (leafCoverageCost s.1.length (T (kc 0)).length (T (kc 2)).length) T
        (if ∀ v : Leaf s, (leafTargets t rows).reverse.count v.1.val = 1 then
          some (true, T) else none) at hR
      have hC : Works R rCost T (if coverOK then some (true, T) else none) := by
        simp only [List.count_reverse] at hR
        apply hR.mono
        rw [hR0, hR2]
        have h6b := hb 6
        have hOutput := leaf_targets_word_length t s rows B tB sB hl
        dsimp only [rCost, leafCoverageCost, targetMultiplicityCost, stackFramedOnceCost]
        gcongr
      have hFull : IsLeafMatch t s rows ↔ coverOK :=
        (hSpec.trans (and_iff_right hr)).trans (and_iff_right hl)
      by_cases hc : coverOK
      · rw [ite_eq_left hc] at hC
        rw [ite_eq_left (hFull.mpr hc)]
        exact bind_some (q := afterLength) hp
          (bind_some (q := tail) hQ (bind_some (q := fun _ : Bool => pure ()) hC (pure_run () T)))
      · rw [ite_eq_right hc] at hC
        rw [ite_eq_right (fun h => hc (hFull.mp h))]
        have h := bind_some (q := afterLength) hp
          (bind_some (q := tail) hQ (bind_none (q := fun _ : Bool => pure ()) hC))
        exact h.mono (by omega)
    · rw [ite_eq_right hl] at hQ
      rw [ite_eq_right (show ¬ IsLeafMatch t s rows from fun h => hl (hSpec.mp h).2.1)]
      exact (bind_some (q := afterLength) hp (bind_none (q := tail) hQ)).mono (by omega)
  · rw [ite_eq_right hr] at hp
    rw [ite_eq_right (show ¬ IsLeafMatch t s rows from fun h => hr h.1)]
    exact (bind_none (q := afterLength) hp).mono (Nat.le_add_right _ _)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
