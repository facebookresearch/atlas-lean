/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortSetup

/-! # Closest Short Setup Correct -/

@[expose] public section

namespace Cslib.Complexity.ClosestShortSetup

open Equiv Finset
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding Turing
open Cslib.Complexity.PermutationConsensus.ClosestSearch (permWord length_permWord)
open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
  (disagreement mem_disagreement neighborhood mem_neighborhood)

variable {n : ℕ}

abbrev rawMask (x y : Perm (Fin n)) := ClosestPositionMask.mask (permWord x) (permWord y)

lemma mask_length_permWord (x y : Perm (Fin n)) : (rawMask x y).length = n := by
  rw [ClosestPositionMask.mask_length (by simp), length_permWord]

/- The raw input to the neighborhood machine is the characteristic mask of exact positional
word disagreements. -/
lemma mask_permWord (x y : Perm (Fin n)) :
    rawMask x y = List.ofFn (fun i : Fin n => decide (x i ≠ y i)) := by
  apply List.ext_getElem (by rw [mask_length_permWord, List.length_ofFn])
  intro i hi hj
  have h : i < n := by simpa only [mask_length_permWord] using hi
  rw [ClosestPositionMask.mask_getElem (permWord x) (permWord y) i (by simpa only [length_permWord])
    (by simpa only [length_permWord])]
  apply Bool.eq_iff_iff.mpr
  simp only [permWord, List.getElem_ofFn, decide_eq_true_eq]
  let j : Fin n := ⟨i, h⟩
  change (x j).val + 1 ≠ (y j).val + 1 ↔ x j ≠ y j
  constructor
  · intro hn he
    exact hn (congrArg (fun a : Fin n => a.val + 1) he)
  · intro hn he
    exact hn (Fin.ext (by omega))

lemma marked_mask_permWord (x y : Perm (Fin n)) (i : Fin n) :
    ClosestNeighborhoodMask.Marked (rawMask x y) i.val ↔ i ∈ disagreement x y := by
  rw [mask_permWord]
  unfold ClosestNeighborhoodMask.Marked
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
  simp only [Option.some.injEq, decide_eq_true_eq, mem_disagreement]

/- Transporting the raw mask's seed set to the permutation's degree gives the same set. -/
lemma seeds_mask_permWord (x y : Perm (Fin n)) :
    (ClosestNeighborhoodMask.seeds (rawMask x y)).map (finCongr (mask_length_permWord x
      y)).toEmbedding =
      disagreement x y := by
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hm : ClosestNeighborhoodMask.Marked (rawMask x y) j.val := by
      simpa [ClosestNeighborhoodMask.seeds] using hj
    exact (marked_mask_permWord x y _).mp hm
  · intro hi
    let j : Fin (rawMask x y).length := ⟨i.val, by simpa only [mask_length_permWord] using i.isLt⟩
    have hm := (marked_mask_permWord x y i).mpr hi
    refine ⟨j, ?_, Fin.ext rfl⟩
    simpa [j, ClosestNeighborhoodMask.seeds] using hm

/- The unary count from the position component is exactly the size of the disagreement set. -/
lemma disagreement_count_permWord (x y : Perm (Fin n)) :
    ClosestPositionMask.disagreements (permWord x) (permWord y) = (disagreement x y).card := by
  change (rawMask x y).count true = _
  rw [mask_permWord, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map,
    List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp [Function.comp_def]

private lemma dilated_mark_permWord (t : ℕ) (x y : Perm (Fin n)) (i : Fin n) :
    ClosestNeighborhoodMask.Marked (ClosestNeighborhoodMask.dilate t (rawMask x y)) i.val ↔
      i ∈ neighborhood t (disagreement x y) := by
  rw [ClosestNeighborhoodMask.marked_dilate t (rawMask x y) i.val
    (by simpa only [mask_length_permWord] using i.isLt), mem_neighborhood]
  constructor
  · rintro ⟨j, hj, hm, hnear⟩
    let k : Fin n := ⟨j, by simpa only [mask_length_permWord] using hj⟩
    exact ⟨k, (marked_mask_permWord x y k).mp hm, hnear⟩
  · rintro ⟨j, hj, hnear⟩
    exact ⟨j.val, by simpa only [mask_length_permWord] using j.isLt,
      (marked_mask_permWord x y j).mpr hj, hnear⟩

/- The raw output mask, in zero-based position order, on the typed inputs. -/
def neighborhoodWord (b : ℕ) (x y : Perm (Fin n)) : List Bool :=
  List.ofFn (fun i : Fin n => decide (i ∈ neighborhood (3 * b) (disagreement x y)))

lemma dilate_mask_permWord (b : ℕ) (x y : Perm (Fin n)) :
    ClosestNeighborhoodMask.dilate (3 * b) (rawMask x y) = neighborhoodWord b x y := by
  apply List.ext_getElem (by simp [neighborhoodWord, mask_length_permWord])
  intro i hi hj
  let j : Fin n := ⟨i, by simpa only [ClosestNeighborhoodMask.length_dilate, mask_length_permWord]
    using hi⟩
  have h := dilated_mark_permWord (3 * b) x y j
  change (ClosestNeighborhoodMask.dilate (3 * b) (rawMask x y))[i]? = some true ↔
    j ∈ neighborhood (3 * b) (disagreement x y) at h
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h
  have hd : decide (j ∈ neighborhood (3 * b) (disagreement x y)) = true ↔
      j ∈ neighborhood (3 * b) (disagreement x y) := by simp
  simpa only [neighborhoodWord, List.getElem_ofFn] using Bool.eq_iff_iff.mpr (h.trans hd.symm)

/- The exact cutoff and neighborhood output for two typed permutation words. The clean
convention preserves the two canonical row encodings, original unary allowance and output suffix. -/
theorem run_permWord (x y : Perm (Fin n)) (b : ℕ) (suffix : List Bool) (v : Bool) :
    let X := bitEncode (permWord x)
    let Y := bitEncode (permWord y)
    let c := (disagreement x y).card
    ∃ v', RunLe prog (time (X.length + Y.length) n b)
      ⟨some start, v, initial X Y b suffix⟩
      ⟨some (.done (decide (c ≤ 3 * b))), v', initial X Y b
        (if c ≤ 3 * b then neighborhoodWord b x y ++ suffix else suffix)⟩ := by
  simpa only [length_permWord, disagreement_count_permWord, dilate_mask_permWord] using
    run (permWord x) (permWord y) b suffix v (by simp)

/- In encoded input length, the degree term is absorbed by the row encoding length. -/
lemma time_le_wire {L n b : ℕ} (hn : n ≤ L) : time L n b ≤ 32 * (b + 1) * (L + 1) := by
  have hm : (3 * b) * (3 * n + 3) ≤ (3 * b) * (3 * L + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ 15 * L + 16 * b + 20 + (3 * b) * (3 * L + 3) := by unfold time; omega
    _ = 9 * (b * L) + 25 * b + 15 * L + 20 := by ring
    _ ≤ 32 * (b * L) + 32 * b + 32 * L + 32 := by omega
    _ = _ := by ring

/- The typed call's budget is linear in each of the unary allowance and encoded row length. -/
lemma time_permWord_le (x y : Perm (Fin n)) (b : ℕ) :
    let L := (bitEncode (permWord x)).length + (bitEncode (permWord y)).length
    time L n b ≤ 32 * (b + 1) * (L + 1) := by
  apply time_le_wire
  have hx := PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode (permWord x))
  rw [length_permWord] at hx
  exact hx.trans (Nat.le_add_right _ _)

/- The same proved call on any host with an injective embedding of this component's stacks. -/
theorem run_permWord_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (hprog : Embeds E φ prog M) (x y : Perm (Fin n)) (b : ℕ) (suffix : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j))
    (hS : Agree E (initial (bitEncode (permWord x)) (bitEncode (permWord y)) b suffix) S) :
    let X := bitEncode (permWord x)
    let Y := bitEncode (permWord y)
    let c := (disagreement x y).card
    ∃ v' T, RunLe M (time (X.length + Y.length) n b) ⟨some (φ start), v, S⟩
      ⟨some (φ (.done (decide (c ≤ 3 * b)))), v', T⟩ ∧ Frame E S T ∧
        Agree E (initial X Y b (if c ≤ 3 * b then neighborhoodWord b x y ++ suffix else suffix)) T
          := by
  obtain ⟨v', hr⟩ := run_permWord x y b suffix v
  obtain ⟨T, hT, ha, hf⟩ := runLe_embed φ hprog hr hS
  exact ⟨v', T, hT, hf, ha⟩

end Cslib.Complexity.ClosestShortSetup
