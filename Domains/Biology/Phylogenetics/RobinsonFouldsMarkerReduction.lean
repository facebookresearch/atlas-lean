/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerSize
public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsIndexed

/-!
# The total bitstring map from exact cover to RF distance

The cardinality guard is checked before constructing any vertices: the universe
size is written in binary and need not be bounded by the length of a malformed
or noncoverable instance. All branches preserve the original decision predicates.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt.Complexity.NPComplete

/-- **Check the rows of a canonical exact-cover instance.** The scan uses the explicit row
length, checks distinct entries, and compares each entry with the binary upper bound.

Source: derived here. -/
def markerRowCheck (i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance) : Bool :=
  i.2.all fun s => decide (s.length = 3) && decide s.Nodup && s.all (fun x => decide (x < 3 * i.1))

/-- **The row test recognizes exact-cover well-formedness.**

Source: derived here. -/
theorem markerRowCheck_iff (i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance) :
    markerRowCheck i = true ↔ ExactCoverBy3Sets.WellFormed i := by
  simp only [markerRowCheck, ExactCoverBy3Sets.WellFormed, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

/-- **Make an RF word from a decoded exact-cover instance.** Reject malformed rows and an
impossible cardinality before enumerating the ground set. Empty valid input maps to a fixed yes.

Source: derived here. -/
def markerReduceDecoded (i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance) : List Bool :=
  if h : markerRowCheck i = true then
    if i.1 = 0 then markerYes
    else if i.1 ≤ i.2.length then
      bitEncode (markerInput i.1 (ExactCoverBy3Sets.tripleAt i ((markerRowCheck_iff i).mp h)))
    else markerNo
  else markerNo

/-- **The canonical exact-cover-to-RF map.** It rejects a bitstring that fails to decode.
The polynomial-time machine for this map is a separate proof obligation.

Source: derived here. -/
def markerReduce (x : List Bool) : List Bool :=
  match bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x with
  | none => markerNo
  | some i => markerReduceDecoded i

private theorem markerReduceDecoded_correct (i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance) :
    mulTreeRFDec (markerReduceDecoded i) ↔
      ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3Sets.ExactCoverBy3SetsFeasible i := by
  by_cases hi : markerRowCheck i = true
  · have hw := (markerRowCheck_iff i).mp hi
    simp only [markerReduceDecoded, dite_eq_left hi, hw, true_and]
    by_cases hzero : i.1 = 0
    · rw [ite_eq_left hzero]
      refine ⟨fun _ => ⟨[], List.nil_sublist _, ?_⟩, fun _ => markerYes_accepts⟩
      intro x hx
      omega
    · rw [ite_eq_right hzero]
      by_cases hc : i.1 ≤ i.2.length
      · rw [ite_eq_left hc]
        have h := mulTreeRFDec_markerInput_iff (ExactCoverBy3Sets.tripleAt i hw)
          (ExactCoverBy3Sets.tripleAt_injective i hw) rfl (by omega) (by omega)
        exact h.trans (ExactCoverBy3Sets.feasible_iff_indexedCover i hw).symm
      · rw [ite_eq_right hc]
        refine ⟨fun h => (markerNo_rejects h).elim, fun h => ?_⟩
        obtain ⟨B, hB, _⟩ := (ExactCoverBy3Sets.feasible_iff_indexedCover i hw).mp h
        have hbound : B.card ≤ i.2.length := by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            Finset.card_le_card (Finset.subset_univ (s := B))
        exact (hc (hB ▸ hbound)).elim
  · have hn : ¬ ExactCoverBy3Sets.WellFormed i := fun h => hi ((markerRowCheck_iff i).mpr h)
    simp only [markerReduceDecoded, dite_eq_right hi, markerNo_rejects, hn, false_and,
      Bool.false_eq_true]

/-- **Correctness for every raw exact-cover word.** No assumption is made about canonical
natural-number payloads on the input side.

Source: derived here. -/
theorem markerReduce_correct (x : List Bool) :
    mulTreeRFDec (markerReduce x) ↔ ExactCoverBy3Sets.exactCoverBy3SetsDec x := by
  unfold markerReduce ExactCoverBy3Sets.exactCoverBy3SetsDec
  cases h : bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x with
  | none => exact iff_of_false markerNo_rejects (by decide)
  | some i => simpa only [decide_eq_true_eq] using markerReduceDecoded_correct i

/-- **Polynomial output length on raw inputs.** A decoded triple count is bounded by its
framed payload length; both constant branches are included.

Source: derived here. -/
theorem markerReduce_word_length (x : List Bool) :
    (markerReduce x).length ≤
      (200000 + markerYes.length + markerNo.length) * (x.length + 1) ^ 2 := by
  let C := 200000 + markerYes.length + markerNo.length
  have hpos : 1 ≤ (x.length + 1) ^ 2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  have hC : C ≤ C * (x.length + 1) ^ 2 :=
    (Nat.mul_one C).symm.le.trans (Nat.mul_le_mul_left C hpos)
  have hcY : markerYes.length ≤ C := by dsimp [C]; omega
  have hcN : markerNo.length ≤ C := by dsimp [C]; omega
  have hY := hcY.trans hC
  have hN := hcN.trans hC
  cases h : bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x with
  | none => simpa only [markerReduce, h] using hN
  | some i =>
    simp only [markerReduce, h, markerReduceDecoded]
    split
    · split
      · exact hY
      · split
        · next hc =>
          have hl : i.2.length ≤ x.length := decoded_snd_list_length_le h
          have h₁ := Nat.pow_le_pow_left (Nat.succ_le_succ hl) 2
          have h₂ : 200000 ≤ C := by dsimp [C]; omega
          exact (markerInput_word_length _ hc).trans (Nat.mul_le_mul h₂ h₁)
        · exact hN
    · exact hN

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
