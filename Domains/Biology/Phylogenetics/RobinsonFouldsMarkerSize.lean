/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerInput
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# Length of the emitted RF instance

The number of bits is bounded in terms of the count of explicit triples.
This follows from the actual encodings, separately from any runtime claim
about the emitter. The cardinality guard must be checked before construction.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

private theorem pair_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode (a, b)).length = 2 * (bitEncode a).length +
      (bitEncode b).length + 1 := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]
  omega

private theorem list_length_bound {α : Type} [BitstringEncoding α] (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem natural_word_bound {x B : ℕ} (h : x < B) : (bitEncode x).length ≤ B := by
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
  have hB : B < 2 ^ B := by
    clear h
    induction B with
    | zero => decide
    | succ B ih => rw [pow_succ]; omega
  exact h.trans hB

private theorem markerTree_label_length {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) :
    (vertexLabels triple).length = 2 + (n * 7 + m * 23) := by
  simp only [vertexLabels, List.length_ofFn]

private theorem markerTree_vertexLabel_lt {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (v : Vertex n m) : vertexLabel triple v < 2 + (n * 7 + m * 23) := by
  rcases v with v | ⟨s, v⟩ | ⟨j, v | ⟨i, v⟩⟩
  · change 0 < 2 + (n * 7 + m * 23)
    omega
  · have hs := s.isLt
    have hv := v.isLt
    simp only [vertexLabel]
    split
    · simp only [numericLeafLabel]; omega
    · omega
  · have hj := j.isLt
    simp only [vertexLabel]
    split
    · omega
    · simp only [numericLeafLabel]; omega
  · have hs := (triple j i).isLt
    have hv := v.isLt
    simp only [vertexLabel]
    split
    · simp only [numericLeafLabel]; omega
    · omega

private theorem markerTree_word_length {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool) :
    (bitEncode (unitMarkerTree triple b)).length ≤ 20 * (2 + (n * 7 + m * 23)) ^ 2 := by
  let B := 2 + (n * 7 + m * 23)
  let t := unitMarkerTree triple b
  have hV : t.1.length = B := markerTree_label_length triple
  have hL : (bitEncode t.1).length ≤ B * (2 * B + 1) := by
    apply bounded_nat_list_encode_length_le _ _ hV.le
    intro v hv
    change v ∈ vertexLabels triple at hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact markerTree_vertexLabel_lt triple _
  have hE : t.2.length ≤ B := by
    change (parentEdges (vertexToCode triple hub) (numberedParent triple b)).length ≤ B
    rw [parentEdges, List.length_map, ← hV]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hWF := unitMarkerTree_wellFormed triple b
  have hpair (p : ℕ × ℕ) (hp : p ∈ t.2) : (bitEncode p).length ≤ 3 * B + 1 := by
    obtain ⟨h₁, h₂, _⟩ := hWF.2.1 p hp
    rw [hV] at h₁ h₂
    rw [pair_length p.1 p.2]
    have hb₁ := natural_word_bound h₁
    have hb₂ := natural_word_bound h₂
    omega
  have hE' : (bitEncode t.2).length ≤ B * (2 * (3 * B + 1) + 1) :=
    (list_length_bound _ _ hpair).trans (Nat.mul_le_mul_right _ hE)
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hsq : B ≤ B ^ 2 := by
    rw [pow_two]
    exact (Nat.mul_one B).symm.le.trans (Nat.mul_le_mul_left B hB)
  rw [show bitEncode t = bitEncode (t.1, t.2) from rfl, pair_length]
  change 2 * (bitEncode t.1).length + (bitEncode t.2).length + 1 ≤ 20 * B ^ 2
  simp only [Nat.mul_add, Nat.mul_one] at hL hE'
  rw [show B * (2 * B) = 2 * B ^ 2 by ring] at hL
  rw [show B * (2 * (3 * B)) = 6 * B ^ 2 by ring] at hE'
  omega

/-- **Quadratic output bound for the positive marker construction.** Before constructing the
output, `q ≤ m` ensures the ground-set size is bounded by the explicit triple count.

Source: derived here. -/
theorem markerInput_word_length {q m : ℕ} (triple : Fin m → Fin 3 → Fin (3 * q))
    (hqm : q ≤ m) : (bitEncode (markerInput q triple)).length ≤ 200000 * (m + 1) ^ 2 := by
  let B := 2 + (3 * q * 7 + m * 23)
  let t := unitMarkerTree triple false
  let s := unitMarkerTree triple true
  let d := 2 * (2 * (3 * m - 3 * q) + q)
  have hd : d < B := by dsimp [d, B]; omega
  have hd' := natural_word_bound hd
  have h₀ : (bitEncode t).length ≤ 20 * B ^ 2 := markerTree_word_length triple false
  have h₁ : (bitEncode s).length ≤ 20 * B ^ 2 := markerTree_word_length triple true
  have hbool : (bitEncode false).length = 1 := rfl
  have hB : B ≤ 44 * (m + 1) := by dsimp [B]; omega
  have hB' : B ≤ B ^ 2 := by
    have hpos : 1 ≤ B := by dsimp [B]; omega
    rw [pow_two]
    exact (Nat.mul_one B).symm.le.trans (Nat.mul_le_mul_left B hpos)
  have hsq : B ^ 2 ≤ 1936 * (m + 1) ^ 2 := by
    calc
      B ^ 2 ≤ (44 * (m + 1)) ^ 2 := Nat.pow_le_pow_left hB _
      _ = 1936 * (m + 1) ^ 2 := by ring
  change (bitEncode (t, s, (false, d))).length ≤ _
  rw [pair_length t (s, (false, d)), pair_length s (false, d), pair_length false d, hbool]
  have hh : 1 ≤ (m + 1) ^ 2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  omega

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
