/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestPartialLabelsWire

/-! # Closest Partial Label Clock -/

@[expose] public section

namespace Cslib.Complexity.ClosestPartialLabels

open Equiv Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open PermutationOrbitMinimum (table)
open Cslib.Complexity.PermutationTableInverse

variable {n k : ℕ}

/- Static context measure, counting the physically represented unary quantities. -/
def wireSize (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) : ℕ :=
  (table a).length + (bitEncode (qs.map PermutationPaddedDistance.values)).length + n.size + n +
    k + rad + 1

/- A bound on each tape at every phase boundary, except the accumulated child output. -/
def tapeBound (W : ℕ) : ℕ := 10 * (W+1)^2

lemma base_le_tape (W : ℕ) : W ≤ tapeBound W := by
  unfold tapeBound; nlinarith

lemma tape_pos (W : ℕ) : 1 ≤ tapeBound W := by
  have h : 1 ≤ (W + 1)^2 := Nat.pow_pos (by omega)
  unfold tapeBound
  omega

private lemma quadratic_le_tape (W : ℕ) : W * (2*W+1) ≤ tapeBound W := by
  unfold tapeBound; nlinarith

lemma context_length_le (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) :
    (context a rad qs).length ≤ tapeBound (wireSize a rad qs) := by
  rw [context_eq_frames]
  simp only [List.length_append, length_delimit, List.length_replicate, length_bitEncode]
  have h : 4 * wireSize a rad qs + 7 ≤ tapeBound (wireSize a rad qs) := by
    generalize wireSize a rad qs = W
    unfold tapeBound
    nlinarith
  apply Nat.le_trans _ h
  unfold wireSize
  omega

lemma type_sizes_le (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) :
    n ≤ wireSize a rad qs ∧ k ≤ wireSize a rad qs ∧ n+k ≤ wireSize a rad qs ∧
    n.size ≤ wireSize a rad qs ∧ rad ≤ wireSize a rad qs := by
  unfold wireSize
  omega

lemma field_length_le (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (p : Partial n k)
    (f : Field) : (fieldBits a rad qs p f).length ≤ tapeBound (wireSize a rad qs) := by
  cases f with
  | slots =>
    refine (packedSlots_bitLength_le p).trans ((Nat.mul_le_mul ?_ ?_).trans (quadratic_le_tape _))
    · exact (type_sizes_le a rad qs).2.1
    · have h := (type_sizes_le a rad qs).2.2.2.1
      omega
  | _ =>
    apply Nat.le_trans _ (base_le_tape (wireSize a rad qs))
    simp only [fieldBits, wireSize, length_bitEncode, List.length_replicate]
    omega

lemma ambient_table_le (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (c : Perm (Fin (n +
  k))) :
    (table c).length ≤ tapeBound (wireSize a rad qs) := by
  have h := (type_sizes_le a rad qs).2.2.1
  exact (PermutationSuccessorSeed.table_length_le c).trans
    ((Nat.mul_le_mul h (by omega)).trans (quadratic_le_tape _))

lemma real_table_le (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (q : Perm (Fin n)) :
    (table q).length ≤ tapeBound (wireSize a rad qs) := by
  have h := (type_sizes_le a rad qs).1
  exact (PermutationSuccessorSeed.table_length_le q).trans
    ((Nat.mul_le_mul h (by omega)).trans (quadratic_le_tape _))

lemma injection_length_le (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (e : Fin k ↪ Fin (n + k)) : (FindPosition.injectionTable e).length ≤ tapeBound (wireSize a rad
      qs) := by
  have h := PermutationTableCompose.encodeRow_length_le (List.ofFn e)
  rw [← FindPosition.injectionTable, List.length_ofFn] at h
  obtain ⟨_, hk, hm, _⟩ := type_sizes_le a rad qs
  exact h.trans ((Nat.mul_le_mul hk (by omega)).trans (quadratic_le_tape _))

lemma support_length_le (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (q : Perm (Fin n)) :
    (bitEncode (PermutationSupportList.supportValues q)).length ≤ tapeBound (wireSize a rad qs) :=
      by
  let l := (List.finRange n).filter (fun i => decide (q i ≠ i))
  have h := PermutationTableCompose.encodeRow_length_le l
  have hl : l.length ≤ n := (List.length_filter_le _ _).trans_eq List.length_finRange
  have hn := (type_sizes_le a rad qs).1
  exact h.trans ((Nat.mul_le_mul (hl.trans hn) (by omega)).trans (quadratic_le_tape _))

lemma support_count_le (q : Perm (Fin n)) : (PermutationSupportList.supportValues q).length ≤ n :=
  by
  unfold PermutationSupportList.supportValues
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

/- Common payload bound at depth at most the number of slots. -/
def payloadBound (A : ℕ) : ℕ := 4*A+1

lemma wire_length_le (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (node : PatternNode n k) (h : node.1 ≤ k) :
    (wireNode a rad qs node).length ≤ payloadBound (tapeBound (wireSize a rad qs)) := by
  have hs := field_length_le a rad qs node.2 .slots
  change (bitEncode (packedSlots node.2)).length ≤ _ at hs
  have hc := context_length_le a rad qs
  have hf := h.trans (((type_sizes_le a rad qs).2.1).trans (base_le_tape _))
  simp only [wireNode, List.length_append, length_delimit, List.length_replicate, payloadBound]
  omega

/- Exact polynomial substitutions for the phase clocks. -/
def gapClock (A : ℕ) := 2*A+2 + (A+1)*(60*A+30)
def dummyClock (A : ℕ) := 4*A+4 + (A+1)*(90*A+30)
def sparseClock (A : ℕ) := SparsePermutationExtension.time A A A A
def scanClock (A : ℕ) := PermutationPaddedDistanceScan.time A A A A A
def supportClock (A : ℕ) := PermutationSupportList.time A A
def genClock (A : ℕ) := AssignmentChildren.clock (6*A) A A

/- Sum of a uniform bound for every concrete phase, including input parsing and cleanup. -/
def localClock (A : ℕ) := 8*(2*A+2) + gapClock A + dummyClock A + sparseClock A + scanClock A +
  1 + supportClock A + (7*(3*A+3)+A+1) + genClock A + (A+1)

lemma gap_time_le (n : ℕ) (xs : List ℕ) (A : ℕ)
    (hn : n.size ≤ A) (hx : (bitEncode xs).length ≤ A) (hl : xs.length ≤ A) :
    ClosestGapCheck.time n xs ≤ gapClock A := by
  unfold ClosestGapCheck.time gapClock
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

lemma dummy_time_le (n : ℕ) (xs : List ℕ) (A : ℕ)
    (hn : n ≤ A) (hns : n.size ≤ A) (hx : (bitEncode xs).length ≤ A) (hl : xs.length ≤ A) :
    ClosestDummyLabels.time n xs ≤ dummyClock A := by
  unfold ClosestDummyLabels.time dummyClock
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

def unfoldedSparse (k m a b : ℕ) : ℕ :=
  m * (FindPosition.time m b + (BoundedBinaryCursor.time k k + 4*k + 5*a+7) +
    (BoundedBinaryCursor.time k k + 4*k + 5*b+7) + 2*m+k+4+3*m+4) + m*(2*m+1)+3*m+5

lemma sparse_time_le {k m a b A : ℕ} (hk : k ≤ A) (hm : m ≤ A) (ha : a ≤ A) (hb : b ≤ A) :
    SparsePermutationExtension.time k m a b ≤ sparseClock A := by
  change unfoldedSparse k m a b ≤ unfoldedSparse A A A A
  unfold unfoldedSparse FindPosition.time FindPosition.roundTime BoundedBinaryCursor.time
    BoundedBinaryCursor.roundTime
  gcongr

lemma scan_time_le {n m x y r A : ℕ} (hn : n ≤ A) (hm : m ≤ A) (hx : x ≤ A) (hy : y ≤ A) (hr : r ≤
  A) :
    PermutationPaddedDistanceScan.time n m x y r ≤ scanClock A := by
  unfold scanClock PermutationPaddedDistanceScan.time PermutationPaddedDistance.time
    PermutationPaddedDistance.sizedTime
    PermutationFixedPadding.time PermutationRelativeDistance.time PermutationIdentityTable.time
    PermutationTableInverse.time PermutationTableInverse.roundTime
      PermutationTableInverse.FindPosition.time
    PermutationTableInverse.FindPosition.roundTime PermutationTableCompose.time
      PermutationTableCompose.roundTime
    PermutationMoveCount.time PermutationMoveCount.roundTime PermutationOrbitMinimum.time
      PermutationOrbitMinimum.roundTime
    BoundedBinaryCursor.time BoundedBinaryCursor.roundTime
  dsimp only
  gcongr

lemma support_time_le {n x A : ℕ} (hn : n ≤ A) (hx : x ≤ A) :
    PermutationSupportList.time n x ≤ supportClock A := by
  unfold supportClock PermutationSupportList.time PermutationSupportList.roundTime
  gcongr

lemma generator_time_le (I : AssignmentChildren.Input) (k l A : ℕ) (hA : 1 ≤ A)
    (hs : I.slots.length ≤ A) (hl : I.labels.length ≤ A) (hm : I.marker.length ≤ A)
    (hc : I.context.length ≤ A) (hr : I.fuel ≤ A) (hk : k ≤ A) (hL : l ≤ A) :
    AssignmentChildren.clock (AssignmentChildren.wireSize I) k l ≤ genClock A := by
  have hW : AssignmentChildren.wireSize I ≤ 6 * A := by unfold AssignmentChildren.wireSize; omega
  unfold genClock AssignmentChildren.clock
  gcongr

/- The exact fixed polynomial underlying the uniform per-node clock. -/
lemma localClock_formula (A : ℕ) : localClock A =
    18*A^5 + 54*A^4 + 1617*A^3 + 1023*A^2 + 410*A + 129 := by
  unfold localClock gapClock dummyClock sparseClock scanClock supportClock genClock
  rw [show SparsePermutationExtension.time A A A A = unfoldedSparse A A A A from rfl]
  unfold unfoldedSparse PermutationPaddedDistanceScan.time PermutationPaddedDistance.time
    PermutationPaddedDistance.sizedTime PermutationFixedPadding.time
      PermutationRelativeDistance.time
    PermutationIdentityTable.time PermutationTableInverse.time PermutationTableInverse.roundTime
    FindPosition.time FindPosition.roundTime PermutationTableCompose.time
      PermutationTableCompose.roundTime
    PermutationMoveCount.time PermutationMoveCount.roundTime PermutationOrbitMinimum.time
      PermutationOrbitMinimum.roundTime
    BoundedBinaryCursor.time BoundedBinaryCursor.roundTime PermutationSupportList.time
      PermutationSupportList.roundTime
    AssignmentChildren.clock
  ring

/- A monomial bound for use in the final input-size normalization. -/
lemma localClock_le_monomial (A : ℕ) (hA : 1 ≤ A) : localClock A ≤ 3251*A^5 := by
  have h₁ : A ≤ A^5 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < A) (by decide : 1 ≤ 5))
  have h₂ : A^2 ≤ A^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : A^3 ≤ A^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₄ : A^4 ≤ A^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₀ : 1 ≤ A^5 := Nat.pow_pos (by omega)
  rw [localClock_formula]
  omega

end Cslib.Complexity.ClosestPartialLabels
