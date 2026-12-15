/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRawRankRow
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCounterLoop

/-!
# Scan all original parent and rank rows on TM2

Use one physical fuel bit per vertex. Each iteration reads the padded raw
rank and parent fields for the current vertex and executes the original row
test. The graph's edge-count condition is checked by the separate count
component, so this scan does not infer any shape assumption.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The ordinary rank-row workspace is the initial part of the scan workspace.**

Source: derived here. -/
def rankRowScanStacks (k : Fin 35 ↪ K) : Fin 33 ↪ K where
  toFun i := k (Fin.castLE (by decide : 33 ≤ 35) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 35 => j.val) (k.injective h))

/-- **The fuel, binary vertex index, unary vertex index and successor scratch.**

Source: derived here. -/
def rankScanCounterStacks (k : Fin 35 ↪ K) : Fin 4 ↪ K :=
  (⟨![33, 18, 22, 34], by decide⟩ : Fin 4 ↪ Fin 35).trans k

/-- **Check the original rank/parent rule for every vertex.**

Source: derived here. -/
noncomputable def stackScanRanks (k : Fin 35 ↪ K) : Program K Unit :=
  testCounter (rankScanCounterStacks k) (stackRawRankRow (rankRowScanStacks k))

private theorem canonIndexLength_le {i n : ℕ} (hi : i ≤ n) : (encodeNat i).length ≤ n := by
  have hn : n < 2 ^ n := by
    clear hi
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  exact hi.trans_lt hn

open Classical in
/-- **Actual bounded runtime for the complete parent/rank scan.** Validated padded lists and
canonical root/count words are reused. The check covers every vertex, including the root's
rank. It uses the exact original default rules and adjacency relation.

Source: derived here. -/
theorem stackScanRanks_run (k : Fin 35 ↪ K) (S : Store K) (t : TreeCode)
    (root : Fin t.1.length) (ranks parents : List ℕ) (rawRank rawParent : List Bool) (B : ℕ)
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
    Works (stackScanRanks k) ((t.1.length + 1) * (rawRankRowCost B + 2 * B + 6)) S
      (if ∀ v, RawRankRow t root ranks parents v then
        some ((), counterStore (rankScanCounterStacks k) S 0 t.1.length) else none) := by
  let n := t.1.length
  let passes (i : ℕ) : Bool :=
    if h : i < n then decide (RawRankRow t root ranks parents ⟨i, h⟩) else false
  let Kc := rankScanCounterStacks k
  let Kr := rankRowScanStacks k
  have hnB : n ≤ B := by
    have h := hB 33
    rw [h33] at h
    exact h
  have hroom (i : ℕ) (hi : i ≤ n) : (encodeNat (0 + i)).length ≤ B := by
    rw [Nat.zero_add]
    exact (canonIndexLength_le hi).trans hnB
  have hrow (i : ℕ) (hi : i < n) : Works (stackRawRankRow Kr) (rawRankRowCost B)
      (counterStore Kc S 0 i) (some (passes (0 + i), counterStore Kc S 0 i)) := by
    let T := counterStore Kc S 0 i
    let v : Fin n := ⟨i, hi⟩
    have ho {j : Fin 35} (h33 : j ≠ 33) (h18 : j ≠ 18) (h22 : j ≠ 22) :
        T (k j) = S (k j) := by
      change (update (setTwo S (k 33) (k 18) ((S (k 33)).drop i) (encodeNat (0 + i)))
        (k 22) (List.replicate i true ++ S (k 22))) (k j) = _
      simp only [setTwo, update_of_ne (k.injective.ne h33), update_of_ne (k.injective.ne h18),
        update_of_ne (k.injective.ne h22)]
    have hbin : T (k 18) = encodeNat i := by
      have hne : k 18 ≠ k 22 := k.injective.ne (by decide)
      change (update (setTwo S (k 33) (k 18) ((S (k 33)).drop i) (encodeNat (0 + i)))
        (k 22) (List.replicate i true ++ S (k 22))) (k 18) = _
      simp only [setTwo, update_of_ne hne, update_self, Nat.zero_add]
    have hun : (T (k 22)).length = i := by
      change ((update (setTwo S (k 33) (k 18) ((S (k 33)).drop i) (encodeNat (0 + i)))
        (k 22) (List.replicate i true ++ S (k 22))) (k 22)).length = _
      simp only [update_self, h22, List.append_nil, List.length_replicate]
    have hTmp (j : Fin 33) (hj : j ∉ rawRankRowInputs) : T (Kr j) = [] := by
      let l : Fin 35 := Fin.castLE (by decide : 33 ≤ 35) j
      have hhi : l ≠ 33 := by
        intro h
        have hl := congrArg (fun v : Fin 35 => v.val) h
        have hj' := j.isLt
        change j.val = 33 at hl
        omega
      have hi18 : l ≠ 18 := fun h => hj ((Fin.ext (congrArg (fun v : Fin 35 => v.val) h) : j = 18) ▸
        (by decide : (18 : Fin 33) ∈ rawRankRowInputs))
      have hi22 : l ≠ 22 := fun h => hj ((Fin.ext (congrArg (fun v : Fin 35 => v.val) h) : j = 22) ▸
        (by decide : (22 : Fin 33) ∈ rawRankRowInputs))
      exact (ho hhi hi18 hi22).trans (he j hj)
    have hBounds (j : Fin 33) : (T (Kr j)).length ≤ B := by
      let l : Fin 35 := Fin.castLE (by decide : 33 ≤ 35) j
      have hhi : l ≠ 33 := by
        intro h
        have hl := congrArg (fun v : Fin 35 => v.val) h
        have hj' := j.isLt
        change j.val = 33 at hl
        omega
      change (T (k l)).length ≤ B
      by_cases he1 : l = 18
      · rw [he1, hbin]
        exact (canonIndexLength_le hi.le).trans hnB
      by_cases he2 : l = 22
      · rw [he2, hun]
        exact hi.le.trans hnB
      rw [ho hhi he1 he2]
      exact hB l
    have h := stackRawRankRow_run Kr T t root v ranks parents rawRank rawParent B hRanks hParents
      ((ho (by decide) (by decide) (by decide)).trans h6)
      ((ho (by decide) (by decide) (by decide)).trans h11)
      ((ho (by decide) (by decide) (by decide)).trans h12) hbin
      ((congrArg List.length (ho (j := 20) (by decide) (by decide) (by decide))).trans h20)
      ((ho (by decide) (by decide) (by decide)).trans h21) hun
      ((ho (by decide) (by decide) (by decide)).trans h32) hTmp hBounds
    simpa only [Nat.zero_add, passes, dite_eq_left hi, v] using h
  have h := testCounter_run Kc (stackRawRankRow Kr) S 0 n B (rawRankRowCost B) passes
    h33 (show S (k 18) = encodeNat 0 from h18) h34 hroom hrow
  have hAll : (∀ i < n, passes (0 + i) = true) ↔ ∀ v, RawRankRow t root ranks parents v := by
    constructor
    · intro H v
      have hi : v.val < n := v.isLt
      have hv := H v.val hi
      simp only [Nat.zero_add, passes, dite_eq_left hi, decide_eq_true_eq] at hv
      exact hv
    · intro H i hi
      simp only [Nat.zero_add, passes, dite_eq_left hi, decide_eq_true_eq]
      exact H ⟨i, hi⟩
  simpa only [stackScanRanks, hAll] using h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
