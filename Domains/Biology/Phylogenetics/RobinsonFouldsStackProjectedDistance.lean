/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeftFrameList
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRightFrameList
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackWordDisagreement
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackThreshold
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgramCompose
import Mathlib.Tactic.GCongr

/-!
# Compose the original projected RF distance and its signed test

Use the two projected frame emitters, the two-sided distinct-word counter,
and the exact signed threshold comparison. Reversals leave distinct
membership unchanged. No assumption about distinct projected splits or
left/right leaf label multiplicities is substituted for the original checks.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Run the two emitters, count distinct disagreements, and apply the original signed test.**

Source: derived here. -/
noncomputable def stackCompareProjectedDistance (left right : Program K Unit)
    (compareStacks : Fin 10 ↪ K) (thresholdStacks : Fin 5 ↪ K) : Program K Bool :=
  bind left fun _ => bind right fun _ =>
    bind (stackWordDisagreement compareStacks) fun _ => stackThreshold thresholdStacks

-- A framed table has at most n² words, with at most 2n + 1 bits per frame.
def projectedTableBound (B : ℕ) : ℕ := B * (B * (2 * B + 1))

/-- **Extra polynomial time after the two frame emitters.**

Source: derived here. -/
def projectedComparisonCost (B : ℕ) : ℕ :=
  wordDisagreementCost (projectedTableBound B) + (2 * projectedTableBound B + 3 * B + 10)

-- The intermediate store after the two exact frame emitters have finished.
def projectedPairStore {t s : TreeCode} (c : Fin 10 ↪ K) (S : Store K)
    (a : TreeAudit t) (b : TreeAudit s) (rows : List ℕ) : Store K :=
  setTwo S (c 0) (c 1) (projectedFrameList t a (fun l => l.val))
    (projectedFrameList t b (targetVertex b rows))

/-- **Actual bounded composition through the original raw signed threshold.** Each emitter
supplies a bounded run, and the original Bool decoder can still reject a malformed sign.

Source: derived here. -/
theorem stackCompareProjectedDistance_raw_run {t s : TreeCode}
    (left right : Program K Unit) (c : Fin 10 ↪ K) (h : Fin 5 ↪ K) (S : Store K)
    (a : TreeAudit t) (b : TreeAudit s) (rows : List ℕ) (A C B : ℕ)
    (hLeft : Works left A S (some ((), update S (c 0) (projectedFrameList t a (fun l => l.val)))))
    (hRight : Works right C (update S (c 0) (projectedFrameList t a (fun l => l.val)))
      (some ((), projectedPairStore c S a b rows)))
    (ht : t.1.length ≤ B) (hs : s.1.length ≤ B)
    (hCount : h 0 = c 2)
    (hScratch : ∀ i : Fin 10, 2 ≤ i.val → projectedPairStore c S a b rows (c i) = [])
    (hMagLen : (projectedPairStore c S a b rows (h 2)).length ≤ B)
    (h₃ : projectedPairStore c S a b rows (h 3) = [])
    (h₄ : projectedPairStore c S a b rows (h 4) = []) :
    (stackCompareProjectedDistance left right c h).Runs
      (A + (C + projectedComparisonCost B)) S
      (fun ans _ => ans = (bitDecode (α := Bool) (projectedPairStore c S a b rows (h 1))).map
        fun sign => decide ((maskDistance a b rows : ℤ) ≤
          if sign then -(decodeNat (projectedPairStore c S a b rows (h 2)) : ℤ)
          else (decodeNat (projectedPairStore c S a b rows (h 2)) : ℤ))) := by
  let leftWords := projectedWords t a (fun l => l.val)
  let rightWords := projectedWords t b (targetVertex b rows)
  let lw := reverseEmittedWords leftWords
  let rightRev := reverseEmittedWords rightWords
  let U := projectedPairStore c S a b rows
  let cap := projectedTableBound B
  let count := missingWords rightRev lw + missingWords lw rightRev
  let V := update U (c 2) (encodeNat count)
  have h0 : U (c 0) = projectedFrameList t a (fun l => l.val) := by
    unfold U projectedPairStore setTwo
    simp only [update_of_ne (c.injective.ne (by decide : (0 : Fin 10) ≠ 1)), update_self]
  have h1 : U (c 1) = projectedFrameList t b (targetVertex b rows) := update_self _ _ _
  have hL : U (c 0) = (lw.map delimit).flatten := h0.trans (projectedFrameList_eq t a _)
  have hR : U (c 1) = (rightRev.map delimit).flatten := h1.trans (projectedFrameList_eq t b _)
  have hCap {u : TreeCode} (a' : TreeAudit u) (f : Leaf t → Fin u.1.length)
      (hu : u.1.length ≤ B) : (projectedFrameList t a' f).length ≤ cap := by
    apply (projectedFrameList_length_le t a' f).trans
    dsimp only [cap, projectedTableBound]
    gcongr
  have hUb0 : (U (c 0)).length ≤ cap := by rw [h0]; exact hCap a _ ht
  have hUb1 : (U (c 1)).length ≤ cap := by rw [h1]; exact hCap b _ hs
  have hC : Works (stackWordDisagreement c) (wordDisagreementCost cap) U (some ((), V)) :=
    stackWordDisagreement_run c U lw rightRev cap hL hR hScratch hUb0 hUb1
  have hNum : count = projectedDisagreement a b rows := by
    simp only [count, lw, rightRev, missingWords_reverseEmitted, projectedDisagreement,
      leftWords, rightWords]
  have hDist : maskDistance a b rows = count / 2 := by
    rw [maskDistance_eq_disagreement, hNum]
  have hCountLe : count ≤ 2 * cap := by
    have hl : lw.length ≤ cap := by
      have H := framed_word_count_le lw
      rw [← hL] at H
      exact H.trans hUb0
    have hr : rightRev.length ≤ cap := by
      have H := framed_word_count_le rightRev
      rw [← hR] at H
      exact H.trans hUb1
    have hml := (missingWords_le_length lw rightRev).trans hl
    have hmr := (missingWords_le_length rightRev lw).trans hr
    dsimp only [count]
    omega
  have hV0 : V (h 0) = encodeNat count := by rw [hCount]; exact update_self _ _ _
  have hKeep {i : Fin 5} (hi : i ≠ 0) : V (h i) = U (h i) := by
    have hn : h i ≠ c 2 := fun H => hi (h.injective (H.trans hCount.symm))
    exact update_of_ne hn _ _
  have hCountLen : (encodeNat count).length ≤ 2 * cap := by
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
    exact hCountLe.trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
  have hT := stackThreshold_run h V count hV0
    ((hKeep (by decide)).trans h₃) ((hKeep (by decide)).trans h₄)
  have hBudget : (V (h 0)).length + 3 * (V (h 2)).length + 10 ≤ 2 * cap + 3 * B + 10 := by
    rw [hV0, hKeep (i := 2) (by decide)]
    have hU : (U (h 2)).length ≤ B := hMagLen
    omega
  have hTail : (stackThreshold h).Runs (2 * cap + 3 * B + 10) V
      (fun ans _ => ans = (bitDecode (α := Bool) (U (h 1))).map fun sign =>
        decide ((maskDistance a b rows : ℤ) ≤
          if sign then -(decodeNat (U (h 2)) : ℤ) else (decodeNat (U (h 2)) : ℤ))) := by
    refine hT.weaken hBudget ?_
    intro ans W H
    rw [hKeep (i := 1) (by decide), hKeep (i := 2) (by decide)] at H
    rw [hDist]
    exact H
  exact bind_some_runs (q := fun _ : Unit => bind right fun _ =>
      bind (stackWordDisagreement c) fun _ => stackThreshold h) hLeft
    (bind_some_runs (q := fun _ : Unit => bind (stackWordDisagreement c) fun _ => stackThreshold h)
      hRight (bind_some_runs (q := fun _ : Unit => stackThreshold h) hC hTail))

/-- **Actual bounded composition to the original `maskDistance` threshold.** Each emitter
supplies an actual bounded run on its prepared inputs, not only a mathematical size bound.

Source: derived here. -/
theorem stackCompareProjectedDistance_run {t s : TreeCode}
    (left right : Program K Unit) (c : Fin 10 ↪ K) (h : Fin 5 ↪ K) (S : Store K)
    (a : TreeAudit t) (b : TreeAudit s) (rows : List ℕ) (A C B : ℕ) (sign : Bool) (mag : ℕ)
    (hLeft : Works left A S (some ((), update S (c 0) (projectedFrameList t a (fun l => l.val)))))
    (hRight : Works right C (update S (c 0) (projectedFrameList t a (fun l => l.val)))
      (some ((), projectedPairStore c S a b rows)))
    (ht : t.1.length ≤ B) (hs : s.1.length ≤ B)
    (hCount : h 0 = c 2)
    (hScratch : ∀ i : Fin 10, 2 ≤ i.val → projectedPairStore c S a b rows (c i) = [])
    (hSign : bitDecode (α := Bool) (projectedPairStore c S a b rows (h 1)) = some sign)
    (hMag : decodeNat (projectedPairStore c S a b rows (h 2)) = mag)
    (hMagLen : (projectedPairStore c S a b rows (h 2)).length ≤ B)
    (h₃ : projectedPairStore c S a b rows (h 3) = [])
    (h₄ : projectedPairStore c S a b rows (h 4) = []) :
    (stackCompareProjectedDistance left right c h).Runs
      (A + (C + projectedComparisonCost B)) S
      (fun ans _ => ans = some (decide ((maskDistance a b rows : ℤ) ≤
        if sign then -(mag : ℤ) else (mag : ℤ)))) := by
  have H := stackCompareProjectedDistance_raw_run left right c h S a b rows A C B
    hLeft hRight ht hs hCount hScratch hMagLen h₃ h₄
  simpa only [hSign, hMag, Option.map_some] using H

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
