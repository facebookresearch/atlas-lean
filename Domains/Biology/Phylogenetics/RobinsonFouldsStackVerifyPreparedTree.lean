/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsPreparedTreeFields
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackKeepAuditCheck

/-!
# Check one tree audit in the original raw preparation layout

The tree-preparation stage and both actual audit tests share the public
prepared fields. The two independent workspaces avoid borrowing the live
rank-scan indices. Every successful validation leaves the prepared data
and all scratch intact for the next tree and the distance computation.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The preparation phase occupies the first forty stacks.
def singleTreePrepStacks (k : Fin 50 ↪ K) : Fin 40 ↪ K where
  toFun i := k (Fin.castLE (by decide : 40 ≤ 50) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 50 => j.val) (k.injective h))

-- The live rank counters are at 30, 32 and 42, outside the mask workspace.
def singleTreeShapeSlots : Fin 35 ↪ Fin 50 :=
  ⟨![15, 16, 17, 18, 19, 20, 8, 21, 22, 23, 24, 6, 10, 25, 26, 27, 28, 29, 30,
    31, 7, 12, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 11, 42, 43], by decide⟩

def singleTreeMaskSlots : Fin 36 ↪ Fin 50 :=
  ⟨![15, 16, 17, 18, 19, 20, 21, 22, 7, 13, 14, 8, 23, 24, 25, 26, 27, 28, 29,
    31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49], by decide⟩

/-- **Check the original decoded audit in the fixed prepared tree layout.**

Source: derived here. -/
noncomputable def stackVerifyPreparedTree (k : Fin 50 ↪ K) : Program K Unit :=
  stackCheckAuditKeepingData (singleTreeShapeSlots.trans k) (singleTreeMaskSlots.trans k)

-- The exact prepared store produced by the ledgers of the preparation stage.
def singleTreePrepared (k : Fin 50 ↪ K) (S : Store K) (t : TreeCode) : Store K :=
  preparedTreeStore (singleTreePrepStacks k) S t

private theorem singleTreePrepared_outside (k : Fin 50 ↪ K) (S : Store K) (t : TreeCode)
    (i : Fin 50) (hi : 40 ≤ i.val) : singleTreePrepared k S t (k i) = S (k i) := by
  have H (j : Fin 50) (hj : j.val < 40) : k i ≠ k j := by
    intro he
    have h := congrArg (fun f : Fin 50 => f.val) (k.injective he)
    omega
  let n := t.1.length
  let T := setTwo S (k 6) (k 7) (encodeNat n) (List.replicate n true)
  let U := update (setTwo T (k 1) (k 9) [] (bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd)))
    (k 8) (bitEncode (t.2.map undirectedEdgeKey))
  change (setTwo (setTwo (setTwo U (k 2) (k 10) [] (encodeNat (decodeNat (U (k 2)))))
    (k 11) (k 12) (U (k 3) ++ List.replicate n false) (U (k 4) ++ List.replicate n false))
    (k 13) (k 14) (List.replicate n (U (k 7))).flatten
    (U (k 5) ++ List.replicate (n * n * n) false)) (k i) = _
  simp only [U, T, setTwo, update_of_ne (H 1 (by decide)), update_of_ne (H 2 (by decide)),
    update_of_ne (H 6 (by decide)), update_of_ne (H 7 (by decide)),
    update_of_ne (H 8 (by decide)), update_of_ne (H 9 (by decide)),
    update_of_ne (H 10 (by decide)), update_of_ne (H 11 (by decide)),
    update_of_ne (H 12 (by decide)), update_of_ne (H 13 (by decide)),
    update_of_ne (H 14 (by decide))]

open Classical in
/-- **Actual bounded validation of the exact decoder's audit after raw preparation.**

Source: derived here. -/
theorem stackVerifyPreparedTree_run (k : Fin 50 ↪ K) (S : Store K) (t : TreeCode)
    (ranks parents masks : List ℕ) (B : ℕ) (hSimple : SimpleEdgeList t)
    (hLabels : bitDecode (α := List ℕ) (S (k 0)) = some t.1)
    (hEdges : bitDecode (α := List (ℕ × ℕ)) (S (k 1)) = some t.2)
    (hr : decodeNat (S (k 2)) < t.1.length)
    (hRanks : bitDecode (α := List ℕ) (S (k 3)) = some ranks)
    (hParents : bitDecode (α := List ℕ) (S (k 4)) = some parents)
    (hMasks : bitDecode (α := List ℕ) (S (k 5)) = some masks)
    (he : ∀ i : Fin 50, 6 ≤ i.val → S (k i) = [])
    (hb : ∀ i : Fin 50, (S (k i)).length ≤ B) :
    let T := singleTreePrepared k S t
    let a := decodedPreparedAudit t ⟨decodeNat (S (k 2)), hr⟩ ranks parents masks
    Works (stackVerifyPreparedTree k)
      (keepAuditCheckCost (preparedTreeWordBound B) t.1.length
        (T (k 14)).length (T (k 8)).length) T (if a.Valid then some ((), T) else none) := by
  let T := singleTreePrepared k S t
  let p := singleTreePrepStacks k
  let sh := singleTreeShapeSlots.trans k
  let m := singleTreeMaskSlots.trans k
  let root : Fin t.1.length := ⟨decodeNat (S (k 2)), hr⟩
  have loc (i : Fin 40) : T (p i) = preparedTreeDatum p S t i := preparedTreeStore_at p S t i
  have hs (i : Fin 50) (hi : 15 ≤ i.val) : T (k i) = [] := by
    by_cases h : i.val < 40
    · let j : Fin 40 := ⟨i.val, h⟩
      have hEq : p j = k i := by
        apply congrArg k
        exact Fin.ext rfl
      rw [← hEq, loc j]
      have hj : 15 ≤ j.val := hi
      have h' : ∀ u : Fin 40, 15 ≤ u.val →
          preparedTreeDatum p S t u = S (p u) := by
        intro u hu
        unfold preparedTreeDatum
        split <;> first | rfl | omega
      rw [h' j hj, hEq]
      exact he i (by omega)
    · exact (singleTreePrepared_outside k S t i (by omega)).trans (he i (by omega))
  have len (i : Fin 50) : (T (k i)).length ≤ preparedTreeWordBound B := by
    by_cases hi : i.val < 40
    · let j : Fin 40 := ⟨i.val, hi⟩
      have hEq : p j = k i := by apply congrArg k; exact Fin.ext rfl
      rw [← hEq]
      exact preparedTreeStore_length p S t B hLabels hEdges hr
        (fun i => hb (Fin.castLE (by decide : 40 ≤ 50) i)) j
    · rw [hs i (by omega), List.length_nil]
      exact Nat.zero_le _
  have hDisj : AuditWorkspacesDisjoint sh m := by
    have H : ∀ i : Fin 36, singleTreeMaskSlots i ≠ singleTreeShapeSlots 33 ∧
        singleTreeMaskSlots i ≠ singleTreeShapeSlots 18 ∧
          singleTreeMaskSlots i ≠ singleTreeShapeSlots 22 := by decide
    intro i
    exact ⟨k.injective.ne (H i).1, k.injective.ne (H i).2.1, k.injective.ne (H i).2.2⟩
  have hRankScratch (i : Fin 33) (hi : i ∉ rawRankRowInputs) : T (rankRowScanStacks sh i) = [] := by
    have H : ∀ j : Fin 33, j ∉ rawRankRowInputs →
        15 ≤ (singleTreeShapeSlots (Fin.castLE (by decide : 33 ≤ 35) j)).val := by decide
    exact hs _ (H i hi)
  have hMaskScratch (i : Fin 36) (hi : i.val < 8 ∨ 12 ≤ i.val) : T (m i) = [] := by
    have H : ∀ j : Fin 36, j.val < 8 ∨ 12 ≤ j.val → 15 ≤ (singleTreeMaskSlots j).val := by
      decide
    exact hs _ (H i hi)
  have h7 : (T (k 7)).length = t.1.length := by
    have h : T (k 7) = List.replicate t.1.length true := loc 7
    rw [h, List.length_replicate]
  have h13 : (T (k 13)).length = t.1.length * t.1.length := by
    have h : T (k 13) =
        (List.replicate t.1.length (List.replicate t.1.length true)).flatten := loc 13
    rw [h, length_repeatedWord, List.length_replicate]
  exact stackCheckAuditKeepingData_run sh m T t hSimple root ranks parents masks
    (S (k 3)) (S (k 4)) (S (k 5)) (preparedTreeWordBound B) hRanks hParents hMasks hDisj
    (loc 8) (loc 6) (loc 10) (hs 30 (by decide)) h7 (loc 12) (hs 32 (by decide))
    (loc 11) (hs 42 (by decide)) (hs 43 (by decide)) hRankScratch
    (fun i => len (singleTreeShapeSlots i)) h7 h13 (loc 14) (loc 8) hMaskScratch

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
