/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColoring

/-! # Correctness of the graph-to-MWER map on every word

The existing canonical graph decoder rejects malformed words. The graph-to-MWER map separately
validates every endpoint, including loop endpoints. Valid loops are dropped by both
simple-graph interpretations.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

-- The constructed instance is feasible exactly when the original simple graph is 3-colorable.
theorem isMWERFeasible_instanceOfGraph_iff (n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    IsMWERFeasible (matrixOf (instanceOfGraph n es)) (instanceOfGraph n es).2.2 ↔
      (edgeGraph n es).Colorable 3 := by
  classical
  suffices hs : IsMWERFeasible (constraintMatrix (3 * n + 1) (constraints n es))
      (4 * n + 3 * (nonloops es).length) ↔ (edgeGraph n es).Colorable 3 by
    have heq := congrArg (fun M : Fin ((constraints n es).map (constraintRow (3 * n + 1))).length →
        Fin (3 * n + 1) → Option Bool =>
      IsMWERFeasible M (4 * n + 3 * (nonloops es).length)) (matrixOf_instanceOfGraph n es)
    exact Eq.mp (congrArg (fun P : Prop => P ↔ (edgeGraph n es).Colorable 3) heq.symm) hs
  have hv := constraints_valid n es hes
  have hc : ∀ e ∈ constraints n es, e.left ≠ e.right ∧
      e.same = decide (e.left = 0 ∨ e.right = 0) :=
    fun e he => ⟨(hv e he).2.2.1, (hv e he).2.2.2⟩
  have hnz : ∀ ⦃u v : Fin (3 * n + 1)⦄,
      (compassGraph (constraintMatrix (3 * n + 1) (constraints n es))).Adj u v →
      weight (constraintMatrix (3 * n + 1) (constraints n es)) u v ≠ 0 := by
    intro u v hu
    exact weight_constraintMatrix_ne_zero _ _ hc u v hu
  rw [isMWERFeasible_iff_exists_phasingCost _ hnz]
  have hi : (∃ hm : Fin (3 * n + 1) → Bool,
      mwerPhasingCost (constraintMatrix (3 * n + 1) (constraints n es)) hm ≤
        (4 * n + 3 * (nonloops es).length : ℕ)) ↔
      ∃ h : ℕ → Bool, constraintListCost h (constraints n es) ≤
        4 * n + 3 * (nonloops es).length := by
    constructor
    · rintro ⟨hm, hcost⟩
      let h : ℕ → Bool := fun k => if hk : k < 3 * n + 1 then hm ⟨k, hk⟩ else false
      have he : (fun k : Fin (3 * n + 1) => h k.val) = hm := by
        funext k
        simp only [h, dite_eq_left k.isLt]
      have hw := mwerPhasingCost_constraintMatrix (3 * n + 1) (constraints n es) hv h
      rw [he] at hw
      refine ⟨h, Int.ofNat_le.mp ?_⟩
      rw [← hw]
      exact hcost
    · rintro ⟨h, hcost⟩
      refine ⟨fun k => h k.val, ?_⟩
      rw [mwerPhasingCost_constraintMatrix _ _ hv h]
      exact Int.ofNat_le.mpr hcost
  rw [hi]
  change (∃ h, constraintListCost h (constraints n es) ≤ 4 * n + 3 * (nonloops es).length) ↔ _
  exact (exists_congr fun h => constraintListCost_le_budget_iff h n es).trans
    (exists_oneHot_iff_colorable n es hes)

-- Canonical encoding is interpreted by the original MWER decision problem.
theorem mwerDec_instanceOfGraph_eq_true_iff (n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    mwerDec (bitEncode (instanceOfGraph n es)) = true ↔ (edgeGraph n es).Colorable 3 := by
  rw [mwerDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  exact (and_iff_right (instanceOfGraph_wellFormed n es)).trans
    (isMWERFeasible_instanceOfGraph_iff n es hes)

private theorem col3Dec_of_decodeE_none (x : List Bool) (hx : decodeE x = none) :
    col3Dec x = false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro hc
  change decide (∃ n es, encodeE n es = x ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
    (edgeGraph n es).Colorable 3) = true at hc
  obtain ⟨n, es, he, _, _⟩ := of_decide_eq_true hc
  rw [← he, decodeE_encodeE] at hx
  contradiction

-- The pure reduction preserves the decision on every word, not only valid encodings.
theorem col3Dec_eq_mwerDec_reduceMwer (x : List Bool) : col3Dec x = mwerDec (reduceMwer x) := by
  classical
  cases hx : decodeE x with
  | none =>
    rw [reduceMwer, hx, mwerDec_nil, col3Dec_of_decodeE_none x hx]
  | some p =>
    obtain ⟨n, es⟩ := p
    have he := encodeE_of_decodeE hx
    by_cases hb : es.all (fun e => decide (e.1 < n ∧ e.2 < n)) = true
    · have hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
        intro e hee
        exact of_decide_eq_true (List.all_eq_true.mp hb e hee)
      simp only [reduceMwer, hx]
      rw [ite_eq_left hb]
      apply Bool.eq_iff_iff.mpr
      rw [← he, col3Dec_encodeE_eq_true, mwerDec_instanceOfGraph_eq_true_iff n es hes]
      exact and_iff_right hes
    · have hc : col3Dec (encodeE n es) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have hs := (col3Dec_encodeE_eq_true.mp ht).1
        apply hb
        exact List.all_eq_true.mpr fun e hee => by simpa using hs e hee
      simp only [reduceMwer, hx]
      rw [ite_eq_right hb, mwerDec_nil, ← he, hc]

/-- The canonical SAT-to-coloring map followed by the existing graph-to-MWER map. -/
def reduceSatMwer (x : List Bool) : List Bool := reduceMwer (reduceCol x)

-- Decision correctness includes every SAT word; the machine-time obligation is separate.
theorem satDec_eq_mwerDec_reduceSatMwer (x : List Bool) :
    Cslib.CookLevin.satDec x = mwerDec (reduceSatMwer x) :=
  (satDec_eq_col3Dec_reduceCol x).trans (col3Dec_eq_mwerDec_reduceMwer (reduceCol x))

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
