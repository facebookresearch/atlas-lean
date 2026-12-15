/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRankScan
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackShapeCount
import Mathlib.Tactic.FinCases

/-!
# Compose the complete prepared tree-shape check on TM2

The original graph edge count must equal the number of vertices minus one.
Then the charged rank scan checks all original local parent conditions.
The ``prepared'' inputs are the canonical table, padded rank fields and
validated root. Header parsing and preparation are separate stages.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Reuse the key table and vertex count, with scratch in the empty row stacks.**

Source: derived here. -/
def shapeCountKeys (k : Fin 35 ↪ K) : Fin 6 ↪ K :=
  (⟨![6, 11, 0, 1, 2, 3], by decide⟩ : Fin 6 ↪ Fin 35).trans k

/-- **Check the full original tree-shape predicate on prepared data.**

Source: derived here. -/
noncomputable def stackPreparedShape (k : Fin 35 ↪ K) : Program K Unit :=
  bind (stackShapeEdgeCount (shapeCountKeys k)) fun eq =>
    if eq then stackScanRanks k else fail

open Classical in
/-- **Actual runtime and correctness of the prepared `IsTreeShape` check.** The shape phase
uses the given simple edge list, valid root, and exact raw rank/parent defaults.

Source: derived here. -/
theorem stackPreparedShape_run (k : Fin 35 ↪ K) (S : Store K) (t : TreeCode)
    (hSimple : SimpleEdgeList t) (root : Fin t.1.length) (ranks parents : List ℕ)
    (rawRank rawParent : List Bool) (B : ℕ)
    (hRanks : bitDecode (α := List ℕ) rawRank = some ranks)
    (hParents : bitDecode (α := List ℕ) rawParent = some parents)
    (h6 : S (k 6) = bitEncode (t.2.map undirectedEdgeKey))
    (h11 : S (k 11) = encodeNat t.1.length) (h12 : S (k 12) = encodeNat root.val)
    (h18 : S (k 18) = []) (h20 : (S (k 20)).length = t.1.length)
    (h21 : S (k 21) = rawParent ++ List.replicate t.1.length false) (h22 : S (k 22) = [])
    (h32 : S (k 32) = rawRank ++ List.replicate t.1.length false)
    (h33 : (S (k 33)).length = t.1.length) (h34 : S (k 34) = [])
    (he : ∀ i, i ∉ rawRankRowInputs → S (rankRowScanStacks k i) = [])
    (hB : ∀ i, (S (k i)).length ≤ B) :
    Works (stackPreparedShape k) ((B + 1) * (2 * B + 4) + 16 * B + 18 +
      ((B + 1) * (rawRankRowCost B + 2 * B + 6) + 1)) S
      (if IsTreeShape t root (fun v => ranks.getD v.val 0) (audParent root parents) then
        some ((), counterStore (rankScanCounterStacks k) S 0 t.1.length) else none) := by
  let P := stackShapeEdgeCount (shapeCountKeys k)
  let Q := stackScanRanks k
  let C (eq : Bool) := if eq then Q else fail
  let L := (S (k 6)).length
  let aCost := (B + 1) * (2 * B + 4) + 16 * B + 18
  let sCost := (B + 1) * (rawRankRowCost B + 2 * B + 6)
  have hs (i : Fin 6) (h0 : i ≠ 0) (h1 : i ≠ 1) : S (shapeCountKeys k i) = [] := by
    fin_cases i
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    · exact he 0 (by decide)
    · exact he 1 (by decide)
    · exact he 2 (by decide)
    · exact he 3 (by decide)
  have hP := stackShapeEdgeCount_run (shapeCountKeys k) S t hSimple h6 h11 hs
  have hPL : (L + 1) * (2 * L + 4) + 16 * L + 18 ≤ aCost := by
    have hl : L ≤ B := hB 6
    have hh := Nat.mul_le_mul (Nat.add_le_add_right hl 1) (show 2 * L + 4 ≤ 2 * B + 4 by omega)
    dsimp only [aCost]
    omega
  have hP' : Works P aCost S (some (decide ((graph t).edgeFinset.card + 1 = t.1.length), S)) :=
    hP.mono hPL
  have hQ := stackScanRanks_run k S t root ranks parents rawRank rawParent B hRanks hParents
    h6 h11 h12 h18 h20 h21 h22 h32 h33 h34 he hB
  have hN : t.1.length ≤ B := by
    have h := hB 33
    rw [h33] at h
    exact h
  have hQ' := hQ.mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right hN 1))
  change Works (bind P C) (aCost + (sCost + 1)) S _
  by_cases h : (graph t).edgeFinset.card + 1 = t.1.length
  · have hEq : Works P aCost S (some (true, S)) := by
      simpa only [decide_eq_true h] using hP'
    have hRun := bind_some (q := C) hEq hQ'
    have hr := (treeShape_iff_rawRankRows t hSimple root ranks parents).trans
      (and_iff_right (by simpa only [card_edgeFinset_eq_length_of_simple t hSimple] using h))
    simpa only [hr] using hRun.mono (show aCost + sCost ≤ aCost + (sCost + 1) by omega)
  · have hNo : Works P aCost S (some (false, S)) := by
      simpa only [decide_eq_false h] using hP'
    have hRun := bind_some (q := C) hNo (fail_run (α := Unit) S)
    have hn : ¬ IsTreeShape t root (fun v => ranks.getD v.val 0) (audParent root parents) :=
      fun H => h H.edges
    simpa only [ite_eq_right hn] using hRun.mono (show aCost + 1 ≤ aCost + (sCost + 1) by omega)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
