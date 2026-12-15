/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskBoundaryScan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

/-!
# Check all agreements of the original RF masks on TM2

Check the exact local agreement condition for every ordered quadruple of
vertices. It imposes a constraint only on two distinct undirected edges.
The four scan depths are fixed; the vertex count comes from physical fuel.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Check the original mask agreement over all ordered pairs of edges.**

Source: derived here. -/
noncomputable def stackScanMaskAgreement (k : Fin 36 ↪ K) : Program K Bool :=
  scanFamily (maskAgreementAxes k) (stackMaskAgreement (maskRowStacks k))

-- Interpret a complete row of this scan as four original vertex indices.
def maskAgreementOnTuple (t : TreeCode) (masks : List ℕ) : List ℕ → Bool
  | [u, v, a, b] => if hu : u < t.1.length then
      if hv : v < t.1.length then
        if ha : a < t.1.length then
          if hb : b < t.1.length then
            rawMaskAgreement t masks ⟨u, hu⟩ ⟨v, hv⟩ ⟨a, ha⟩ ⟨b, hb⟩
          else false
        else false
      else false
    else false
  | _ => false

private theorem agreement_tuples (t : TreeCode) (masks : List ℕ) :
    allScanRows t.1.length 4 (maskAgreementOnTuple t masks) ↔
      ∀ u v a b, rawMaskAgreement t masks u v a b = true := by
  constructor
  · intro h u v a b
    have hr := h u.val u.isLt v.val v.isLt a.val a.isLt b.val b.isLt
    change maskAgreementOnTuple t masks [u.val, v.val, a.val, b.val] = true at hr
    simpa only [maskAgreementOnTuple, dite_eq_left u.isLt, dite_eq_left v.isLt,
      dite_eq_left a.isLt, dite_eq_left b.isLt] using hr
  · intro h u hu v hv a ha b hb
    change maskAgreementOnTuple t masks [u, v, a, b] = true
    simpa only [maskAgreementOnTuple, dite_eq_left hu, dite_eq_left hv, dite_eq_left ha,
      dite_eq_left hb] using h ⟨u, hu⟩ ⟨v, hv⟩ ⟨a, ha⟩ ⟨b, hb⟩

open Classical in
/-- **Actual polynomial-time scan of all original RF agreement rows.** The original decoders,
canonical key table and the unchanged physical sizes are used for every queried row.

Source: derived here. -/
theorem stackScanMaskAgreement_run (k : Fin 36 ↪ K) (S : Store K) (t : TreeCode)
    (raw : List Bool) (masks : List ℕ) (hraw : bitDecode (α := List ℕ) raw = some masks)
    (h8 : (S (k 8)).length = t.1.length) (h9 : (S (k 9)).length = t.1.length * t.1.length)
    (h10 : S (k 10) = raw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (h11 : S (k 11) = bitEncode (t.2.map undirectedEdgeKey))
    (he : ∀ i : Fin 36, i.val < 8 ∨ 12 ≤ i.val → S (k i) = []) :
    let n := t.1.length
    let C := maskAgreementCost n (S (k 10)).length (S (k 11)).length n n n n
    CounterRowWorks (stackScanMaskAgreement k) (scanFamilyCost n C 4) S
      (decide (∀ u v a b, rawMaskAgreement t masks u v a b = true)) := by
  let n := t.1.length
  let C := maskAgreementCost n (S (k 10)).length (S (k 11)).length n n n n
  let A := maskScanAxis k
  let R := maskRowStacks k
  let P := stackMaskAgreement R
  let passes := maskAgreementOnTuple t masks
  have h₀ (i : Fin 4) : MaskAxisReady k S n i := maskAxisReady_init k S n i h8 he
  have hReady : ScanFamilyReady n C P (maskAgreementAxes k) S passes := by
    have h0 := h₀ 0
    refine ⟨h0.1, h0.2 1 (by decide), h0.2 2 (by decide), h0.2 3 (by decide),
      h0.2 4 (by decide), ?_⟩
    intro u hu
    let U := reusedScanStore (A 0) S u
    have h₁ (i : Fin 4) (hi : 0 ≠ i) : MaskAxisReady k U n i := (h₀ i).after hi u
    have h1 := h₁ 1 (by decide)
    refine ⟨h1.1, h1.2 1 (by decide), h1.2 2 (by decide), h1.2 3 (by decide),
      h1.2 4 (by decide), ?_⟩
    intro v hv
    let V := reusedScanStore (A 1) U v
    have h₂ (i : Fin 4) (h0i : 0 ≠ i) (h1i : 1 ≠ i) : MaskAxisReady k V n i :=
      (h₁ i h0i).after h1i v
    have h2 := h₂ 2 (by decide) (by decide)
    refine ⟨h2.1, h2.2 1 (by decide), h2.2 2 (by decide), h2.2 3 (by decide),
      h2.2 4 (by decide), ?_⟩
    intro a ha
    let W := reusedScanStore (A 2) V a
    have h3 : MaskAxisReady k W n 3 := (h₂ 3 (by decide) (by decide)).after (by decide) a
    refine ⟨h3.1, h3.2 1 (by decide), h3.2 2 (by decide), h3.2 3 (by decide),
      h3.2 4 (by decide), ?_⟩
    intro b hb
    let T := reusedScanStore (A 3) W b
    change CounterRowWorks P C T (passes [u, v, a, b])
    have ht (j : Fin 36) (hlo : 8 ≤ j.val) (hhi : j.val < 28) : T (k j) = S (k j) :=
      (maskScanAxis_data k W 3 b j hlo hhi).trans
        ((maskScanAxis_data k V 2 a j hlo hhi).trans
          ((maskScanAxis_data k U 1 v j hlo hhi).trans (maskScanAxis_data k S 0 u j hlo hhi)))
    have hW (i : Fin 4) (hi : 3 ≠ i) (j : Fin 5) : T (A i j) = W (A i j) :=
      maskScanAxis_other k W 3 i hi b j
    have hV (i : Fin 4) (hi : 2 ≠ i) (j : Fin 5) : W (A i j) = V (A i j) :=
      maskScanAxis_other k V 2 i hi a j
    have hU (i : Fin 4) (hi : 1 ≠ i) (j : Fin 5) : V (A i j) = U (A i j) :=
      maskScanAxis_other k U 1 i hi v j
    have hEq0 (j : Fin 5) : T (A 0 j) = U (A 0 j) :=
      (hW 0 (by decide) j).trans ((hV 0 (by decide) j).trans (hU 0 (by decide) j))
    have hEq1 (j : Fin 5) : T (A 1 j) = V (A 1 j) :=
      (hW 1 (by decide) j).trans (hV 1 (by decide) j)
    have hT0 : T (R 0) = encodeNat u := (hEq0 2).trans (maskScanAxis_binary k S 0 u)
    have hT1 : T (R 1) = encodeNat v := (hEq1 2).trans (maskScanAxis_binary k U 1 v)
    have hT2 : T (R 2) = encodeNat a :=
      (hW 2 (by decide) 2).trans (maskScanAxis_binary k V 2 a)
    have hT3 : T (R 3) = encodeNat b := maskScanAxis_binary k W 3 b
    have hT4 : (T (R 4)).length = u := (congrArg List.length (hEq0 3)).trans
      (maskScanAxis_unary k S 0 u (h0.2 3 (by decide)))
    have hT5 : (T (R 5)).length = v := (congrArg List.length (hEq1 3)).trans
      (maskScanAxis_unary k U 1 v (h1.2 3 (by decide)))
    have hT6 : (T (R 6)).length = a := (congrArg List.length (hW 2 (by decide) 3)).trans
      (maskScanAxis_unary k V 2 a (h2.2 3 (by decide)))
    have hT7 : (T (R 7)).length = b := maskScanAxis_unary k W 3 b (h3.2 3 (by decide))
    have hTS (i : Fin 28) (hi : 12 ≤ i.val) : T (R i) = [] := by
      let j : Fin 36 := Fin.castLE (by decide : 28 ≤ 36) i
      exact (ht j ((show 8 ≤ 12 by decide).trans hi) i.isLt).trans (he j (Or.inr hi))
    have ht8 : T (R 8) = S (k 8) := ht 8 (by decide) (by decide)
    have ht9 : T (R 9) = S (k 9) := ht 9 (by decide) (by decide)
    have ht10 : T (R 10) = S (k 10) := ht 10 (by decide) (by decide)
    have ht11 : T (R 11) = S (k 11) := ht 11 (by decide) (by decide)
    have h := stackMaskAgreement_run R T t ⟨u, hu⟩ ⟨v, hv⟩ ⟨a, ha⟩ ⟨b, hb⟩ raw masks hraw
      hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 ((congrArg List.length ht8).trans h8)
      ((congrArg List.length ht9).trans h9) (ht10.trans h10) (ht11.trans h11) hTS
    have hCost : maskAgreementCost n (T (R 10)).length (T (R 11)).length
        (T (R 0)).length (T (R 1)).length (T (R 2)).length (T (R 3)).length ≤ C := by
      rw [ht10, ht11, hT0, hT1, hT2, hT3]
      have hu' := maskScanIndex_length_le hu.le
      have hv' := maskScanIndex_length_le hv.le
      have ha' := maskScanIndex_length_le ha.le
      have hb' := maskScanIndex_length_le hb.le
      dsimp only [C, maskAgreementCost, maskAdjacencyCost]
      gcongr
    change u < t.1.length at hu
    change v < t.1.length at hv
    change a < t.1.length at ha
    change b < t.1.length at hb
    have hPass : passes [u, v, a, b] =
        rawMaskAgreement t masks ⟨u, hu⟩ ⟨v, hv⟩ ⟨a, ha⟩ ⟨b, hb⟩ := by
      simp only [passes, maskAgreementOnTuple, dite_eq_left hu, dite_eq_left hv, dite_eq_left ha,
        dite_eq_left hb]
    rw [hPass]
    exact Or.inl (h.mono hCost)
  have h := scanFamily_run n C P (maskAgreementAxes k) S passes hReady
  change CounterRowWorks (stackScanMaskAgreement k) (scanFamilyCost n C 4) S
    (decide (allScanRows n 4 passes)) at h
  have hAnswer : decide (allScanRows n 4 passes) =
      decide (∀ u v a b, rawMaskAgreement t masks u v a b = true) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact agreement_tuples t masks
  rw [hAnswer] at h
  exact h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
