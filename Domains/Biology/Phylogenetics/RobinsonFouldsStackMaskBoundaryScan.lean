/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskScanLayout
import Mathlib.Tactic.GCongr

/-!
# Check the boundary of every original RF mask

Scan all ordered vertex pairs. Each row checks the original adjacency and,
when it is an edge, requires that its two endpoints lie on different sides
with the original orientation. The full scan preserves its input tables.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Check endpoint separation of all oriented edges in one original RF graph.**

Source: derived here. -/
noncomputable def stackScanMaskBoundary (k : Fin 36 ↪ K) : Program K Bool :=
  scanFamily (maskBoundaryAxes k) (stackMaskBoundary (maskRowStacks k))

-- Interpret a two-coordinate tuple from the scan using the exact source vertices.
def maskBoundaryOnTuple (t : TreeCode) (masks : List ℕ) : List ℕ → Bool
  | [u, v] => if hu : u < t.1.length then
      if hv : v < t.1.length then rawMaskBoundary t masks ⟨u, hu⟩ ⟨v, hv⟩ else false
    else false
  | _ => false

private theorem boundary_tuples (t : TreeCode) (masks : List ℕ) :
    allScanRows t.1.length 2 (maskBoundaryOnTuple t masks) ↔
      ∀ u v, rawMaskBoundary t masks u v = true := by
  constructor
  · intro h u v
    have hr := h u.val u.isLt v.val v.isLt
    change maskBoundaryOnTuple t masks [u.val, v.val] = true at hr
    simpa only [maskBoundaryOnTuple, dite_eq_left u.isLt, dite_eq_left v.isLt] using hr
  · intro h u hu v hv
    change maskBoundaryOnTuple t masks [u, v] = true
    simpa only [maskBoundaryOnTuple, dite_eq_left hu, dite_eq_left hv] using h ⟨u, hu⟩ ⟨v, hv⟩

/-- **An index bounded by a physical size uses at most that many canonical bits.**

Source: derived here. -/
theorem maskScanIndex_length_le {u n : ℕ} (hu : u ≤ n) : (encodeNat u).length ≤ n := by
  have hn : n < 2 ^ n := by
    clear hu
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  exact hu.trans_lt hn

/-- **All private slots required at entry to a scan coordinate.**

Source: derived here. -/
def MaskAxisReady (k : Fin 36 ↪ K) (S : Store K) (n : ℕ) (a : Fin 4) : Prop :=
  (S (maskScanAxis k a 0)).length = n ∧ ∀ i : Fin 5, i ≠ 0 → S (maskScanAxis k a i) = []

omit [DecidableEq K] in
/-- **The initial mask workspace supplies each coordinate's exact physical fuel.**

Source: derived here. -/
theorem maskAxisReady_init (k : Fin 36 ↪ K) (S : Store K) (n : ℕ) (a : Fin 4)
    (h8 : (S (k 8)).length = n)
    (he : ∀ i : Fin 36, i.val < 8 ∨ 12 ≤ i.val → S (k i) = []) : MaskAxisReady k S n a := by
  refine ⟨?_, fun i hi => maskScanAxis_empty k S a i hi he⟩
  rw [maskScanAxis_fuel, h8]

/-- **Loading one coordinate preserves readiness of any other coordinate.**

Source: derived here. -/
theorem MaskAxisReady.after {k : Fin 36 ↪ K} {S : Store K} {n : ℕ} {a b : Fin 4}
    (h : MaskAxisReady k S n b) (hab : a ≠ b) (x : ℕ) :
    MaskAxisReady k (reusedScanStore (maskScanAxis k a) S x) n b := by
  refine ⟨?_, ?_⟩
  · rw [maskScanAxis_other k S a b hab x 0]
    exact h.1
  · intro i hi
    rw [maskScanAxis_other k S a b hab x i]
    exact h.2 i hi

open Classical in
/-- **Actual bounded boundary scan, on the original decoded mask values.** On success the
caller gets true and its original store. A failed boundary test may reject early.

Source: derived here. -/
theorem stackScanMaskBoundary_run (k : Fin 36 ↪ K) (S : Store K) (t : TreeCode)
    (raw : List Bool) (masks : List ℕ) (hraw : bitDecode (α := List ℕ) raw = some masks)
    (h8 : (S (k 8)).length = t.1.length) (h9 : (S (k 9)).length = t.1.length * t.1.length)
    (h10 : S (k 10) = raw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (h11 : S (k 11) = bitEncode (t.2.map undirectedEdgeKey))
    (he : ∀ i : Fin 36, i.val < 8 ∨ 12 ≤ i.val → S (k i) = []) :
    let n := t.1.length
    let C := maskBoundaryCost n (S (k 10)).length (S (k 11)).length n n n n
    CounterRowWorks (stackScanMaskBoundary k) (scanFamilyCost n C 2) S
      (decide (∀ u v, rawMaskBoundary t masks u v = true)) := by
  let n := t.1.length
  let C := maskBoundaryCost n (S (k 10)).length (S (k 11)).length n n n n
  let A := maskScanAxis k
  let R := maskRowStacks k
  let P := stackMaskBoundary R
  let passes := maskBoundaryOnTuple t masks
  have hStart (a : Fin 4) : MaskAxisReady k S n a := maskAxisReady_init k S n a h8 he
  have hReady : ScanFamilyReady n C P (maskBoundaryAxes k) S passes := by
    have h0' := hStart 0
    refine ⟨h0'.1, h0'.2 1 (by decide), h0'.2 2 (by decide), h0'.2 3 (by decide),
      h0'.2 4 (by decide), ?_⟩
    intro u hu
    let U := reusedScanStore (A 0) S u
    have h1' : MaskAxisReady k U n 1 := (hStart 1).after (by decide : (0 : Fin 4) ≠ 1) u
    refine ⟨h1'.1, h1'.2 1 (by decide), h1'.2 2 (by decide), h1'.2 3 (by decide),
      h1'.2 4 (by decide), ?_⟩
    intro v hv
    let T := reusedScanStore (A 1) U v
    change CounterRowWorks P C T (passes [u, v])
    have ht (j : Fin 36) (h₀ : 8 ≤ j.val) (h₁ : j.val < 28) : T (k j) = S (k j) :=
      (maskScanAxis_data k U 1 v j h₀ h₁).trans (maskScanAxis_data k S 0 u j h₀ h₁)
    have hU0 := maskScanAxis_binary k S 0 u
    have hU4 := maskScanAxis_unary k S 0 u ((hStart 0).2 3 (by decide))
    have hT0 : T (R 0) = encodeNat u :=
      (maskScanAxis_other k U 1 0 (by decide) v 2).trans hU0
    have hT1 : T (R 1) = encodeNat v := maskScanAxis_binary k U 1 v
    have hT4 : (T (R 4)).length = u :=
      (congrArg List.length (maskScanAxis_other k U 1 0 (by decide) v 3)).trans hU4
    have hT5 : (T (R 5)).length = v := maskScanAxis_unary k U 1 v (h1'.2 3 (by decide))
    have h2' : MaskAxisReady k T n 2 :=
      ((hStart 2).after (by decide : (0 : Fin 4) ≠ 2) u).after (by decide : (1 : Fin 4) ≠ 2) v
    have h3' : MaskAxisReady k T n 3 :=
      ((hStart 3).after (by decide : (0 : Fin 4) ≠ 3) u).after (by decide : (1 : Fin 4) ≠ 3) v
    have hs (i : Fin 28) (hi : 12 ≤ i.val) : T (R i) = [] := by
      let j : Fin 36 := Fin.castLE (by decide : 28 ≤ 36) i
      exact (ht j ((show 8 ≤ 12 by decide).trans hi) i.isLt).trans (he j (Or.inr hi))
    have ht8 : T (R 8) = S (k 8) := ht 8 (by decide) (by decide)
    have ht9 : T (R 9) = S (k 9) := ht 9 (by decide) (by decide)
    have ht10 : T (R 10) = S (k 10) := ht 10 (by decide) (by decide)
    have ht11 : T (R 11) = S (k 11) := ht 11 (by decide) (by decide)
    have h := stackMaskBoundary_run R T t ⟨u, hu⟩ ⟨v, hv⟩ raw masks hraw hT0 hT1 hT4 hT5
      (h2'.2 3 (by decide)) (h3'.2 3 (by decide)) ((congrArg List.length ht8).trans h8)
      ((congrArg List.length ht9).trans h9) (ht10.trans h10) (ht11.trans h11) hs
    have hCost : maskBoundaryCost n (T (R 10)).length (T (R 11)).length
        (T (R 0)).length (T (R 1)).length u v ≤ C := by
      rw [ht10, ht11, hT0, hT1]
      have hu' := maskScanIndex_length_le hu.le
      have hv' := maskScanIndex_length_le hv.le
      dsimp only [C, maskBoundaryCost, maskAdjacencyCost]
      gcongr
    change u < t.1.length at hu
    change v < t.1.length at hv
    have hPass : passes [u, v] = rawMaskBoundary t masks ⟨u, hu⟩ ⟨v, hv⟩ := by
      simp only [passes, maskBoundaryOnTuple, dite_eq_left hu, dite_eq_left hv]
    rw [hPass]
    exact Or.inl (h.mono hCost)
  have h := scanFamily_run n C P (maskBoundaryAxes k) S passes hReady
  change CounterRowWorks (stackScanMaskBoundary k) (scanFamilyCost n C 2) S
    (decide (allScanRows n 2 passes)) at h
  have hAnswer : decide (allScanRows n 2 passes) =
      decide (∀ u v, rawMaskBoundary t masks u v = true) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact boundary_tuples t masks
  rw [hAnswer] at h
  exact h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
