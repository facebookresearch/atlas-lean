/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestGapCheck
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestFinitePatternSearch

@[expose] public section

/-! # Exact slot and dummy-label wire formats -/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.BinaryNatEncoding Computability

/- A real label is numbered below `n`; the exact value `n` denotes an empty slot. -/
def packedSlots {n k : ℕ} (p : Partial n k) : List ℕ :=
  List.ofFn fun i => ((p i).map Fin.val).getD n

lemma readSlots_packedSlots {n k : ℕ} (p : Partial n k) :
    ClosestGapCheck.readSlots n (packedSlots p) = partialValues p := by
  rw [ClosestGapCheck.readSlots,packedSlots,partialValues,List.map_ofFn]
  congr 1
  funext i
  cases h : p i with
  | none => simp [h]
  | some a => simp [h,Nat.ne_of_lt a.isLt]

lemma gap_test_packedSlots {n k : ℕ} (p : Partial n k) :
    ClosestGapCheck.test n (packedSlots p) 0 = true ↔
      ∃ e : Fin k ↪o Fin n, Compatible p e.toEmbedding := by
  rw [ClosestGapCheck.test,readSlots_packedSlots,canComplete_ordered_iff]

/- Replace each empty marker by the distinct new symbol `n+i`, while scanning positions. -/
def dummyFill (n : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, a::as => (if a = n then n+i else a) :: dummyFill n (i+1) as

private lemma dummyFill_ofFn {k : ℕ} (n i : ℕ) (f : Fin k → ℕ) :
    dummyFill n i (List.ofFn f) = List.ofFn (fun j => if f j = n then n+(i+j.val) else f j) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,dummyFill,ih]
    simp only [Fin.val_zero,Nat.add_zero]
    congr 2
    funext j
    rw [Fin.val_succ,show i+1+j.val=i+(j.val+1) by omega]

lemma dummyFill_packedSlots {n k : ℕ} (p : Partial n k) (e : Fin k ↪ Fin n) (he : Compatible p e) :
    dummyFill n 0 (packedSlots p) = List.ofFn (fun i =>
      (finSumFinEquiv (labelEmbedding p e he i) : Fin (n+k)).val) := by
  rw [packedSlots,dummyFill_ofFn]
  congr 1
  funext i
  change (if ((p i).map Fin.val).getD n = n then n+(0+i.val) else ((p i).map Fin.val).getD n) =
    (finSumFinEquiv (label p i) : Fin (n+k)).val
  cases h : p i with
  | none => simp [h,label]
  | some a => simp [h,label,Nat.ne_of_lt a.isLt]

private lemma bitLength_list_le (b : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, a.size ≤ b) :
    (bitEncode xs).length ≤ xs.length*(2*b+1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rw [show bitEncode (a::xs) = delimit (encodeNat a) ++ bitEncode xs from rfl,
      List.length_append,length_delimit,length_encodeNat,List.length_cons,Nat.add_mul,Nat.one_mul]
    have ha := h a List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    omega

lemma packedSlots_bitLength_le {n k : ℕ} (p : Partial n k) :
    (bitEncode (packedSlots p)).length ≤ k*(2*n.size+1) := by
  have h := bitLength_list_le n.size (packedSlots p) (by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    cases hi : p i with
    | none => simp
    | some v => simpa only [hi,Option.map_some,Option.getD_some] using
        (Nat.size_le_size (Nat.le_of_lt v.isLt)))
  simpa only [packedSlots,List.length_ofFn] using h

end Cslib.Complexity.PermutationConsensus.ClosestSearch
