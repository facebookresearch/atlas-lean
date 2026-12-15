/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.ClauseRows
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.FourMetricCnf
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockCubeMoves
import Mathlib.Tactic.IntervalCases

/-! # The bit-level rows are the Hamming rows -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open HammingCnf ClosestSearch Cslib.Complexity.DenseSAT

/-- The bits of a Hamming row as a list. -/
def rowBits {n : ℕ} (v : Vert n) : List Bool := List.ofFn (toCube v)

theorem length_rowBits {n : ℕ} (v : Vert n) : (rowBits v).length = 4 * (n + 1) := by
  simp [rowBits, cubeLen]; ring

theorem idx_symm {n : ℕ} (q : Fin (cubeLen n)) :
    (idxEquiv n).symm q = (⟨q.val / 4, by have := q.isLt; simp only [cubeLen] at this; omega⟩,
      ⟨(q.val % 4) / 2, by omega⟩, ⟨q.val % 2, by omega⟩) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp [idxEquiv, finProdFinEquiv, Equiv.prodCongr_apply]
  omega

theorem rowBits_getElem {n : ℕ} (v : Vert n) (q : ℕ) (hq : q < 4 * (n + 1)) :
    (rowBits v)[q]'(by rw [length_rowBits]; exact hq) =
      v (⟨q / 4, by omega⟩, ⟨(q % 4) / 2, by omega⟩, ⟨q % 2, by omega⟩) := by
  simp only [rowBits, List.getElem_ofFn, toCube, Function.comp_apply]
  rw [idx_symm]

theorem rowBits_eq_map {n : ℕ} (v : Vert n) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ q (hq : q < 4 * (n + 1)),
      v (⟨q / 4, by omega⟩, ⟨(q % 4) / 2, by omega⟩, ⟨q % 2, by omega⟩) = true ↔ P q) :
    rowBits v = (List.range (4 * (n + 1))).map (fun q => decide (P q)) := by
  apply List.ext_getElem
  · simp [length_rowBits]
  · intro q h1 h2
    have hq : q < 4 * (n + 1) := by simpa [length_rowBits] using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [rowBits_getElem v q hq]
    have := h q hq
    by_cases hP : P q
    · simpa [hP] using this
    · simpa [hP] using this

theorem rowBits_pairV {n : ℕ} (b : Fin (n + 1)) (u : Fin 2) :
    rowBits (pairV b u) =
      (List.range (4 * (n + 1))).map (fun q => decide (q / 2 = 2 * b.val + u.val)) := by
  apply rowBits_eq_map
  intro q hq
  simp only [pairV, decide_eq_true_eq, Fin.ext_iff]
  omega

theorem rowBits_copairV {n : ℕ} (b : Fin (n + 1)) (u : Fin 2) :
    rowBits (copairV b u) =
      (List.range (4 * (n + 1))).map (fun q => !decide (q / 2 = 2 * b.val + u.val)) := by
  have : ∀ q, (!decide (q / 2 = 2 * b.val + u.val)) = decide (¬ (q / 2 = 2 * b.val + u.val)) := by
    intro q; simp
  simp only [this]
  apply rowBits_eq_map
  intro q hq
  simp only [copairV, pairV, Bool.not_eq_true', decide_eq_false_iff_not, Fin.ext_iff]
  omega

theorem rowBits_singleV {n : ℕ} (x : Idx n) :
    rowBits (singleV x) = (List.range (4 * (n + 1))).map
      (fun q => decide (q = 4 * x.1.val + 2 * x.2.1.val + x.2.2.val)) := by
  apply rowBits_eq_map
  intro q hq
  obtain ⟨b, u, s⟩ := x
  simp only [singleV, decide_eq_true_eq, Prod.mk.injEq, Fin.ext_iff]
  omega

theorem rowBits_zeroV (n : ℕ) : rowBits (zeroV n) = List.replicate (4 * (n + 1)) false := by
  apply List.ext_getElem
  · simp [length_rowBits]
  · intro q h1 h2
    have hq : q < 4 * (n + 1) := by simpa [length_rowBits] using h1
    simp [rowBits_getElem _ q hq, zeroV]

theorem rowBits_oneV (n : ℕ) : rowBits (oneV n) = List.replicate (4 * (n + 1)) true := by
  apply List.ext_getElem
  · simp [length_rowBits]
  · intro q h1 h2
    have hq : q < 4 * (n + 1) := by simpa [length_rowBits] using h1
    simp [rowBits_getElem _ q hq, oneV]

theorem flatMap_range_two {α : Type} (F : ℕ → List α) (m : ℕ) :
    (List.range (2 * m)).flatMap F =
      (List.range m).flatMap (fun b => F (2 * b) ++ F (2 * b + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append, ih, List.range_succ (n := m),
      List.flatMap_append]
    simp [List.append_assoc]

theorem flatMap_finRange_eq_range {α : Type} (m : ℕ) (g : ℕ → List α) :
    (List.finRange m).flatMap (fun b : Fin m => g b.val) = (List.range m).flatMap g := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem forcingRowsFn_eq (n : ℕ) (u : List Bool) (hu : u.length = n) :
    forcingRowsFn u = (forcingRows n).map rowBits := by
  subst hu
  have hfr2 : List.finRange 2 = [0, 1] := rfl
  have hA : (List.range (2 * (u.length + 1))).flatMap (fun P =>
      [(List.range (4 * (u.length + 1))).map (fun q => decide (q / 2 = P)),
        (List.range (4 * (u.length + 1))).map (fun q => !decide (q / 2 = P))]) =
      ((List.finRange (u.length + 1)).flatMap (fun b =>
        (List.finRange 2).flatMap fun v => [pairV b v, copairV b v])).map rowBits := by
    rw [flatMap_range_two, List.map_flatMap]
    simp only [
      hfr2, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← flatMap_finRange_eq_range]
    simp [rowBits_pairV, rowBits_copairV]
  have hB : (List.range u.length).map (fun j =>
      (List.range (4 * (u.length + 1))).map (fun q => decide (q = 4 * j + 2))) =
      ((List.finRange u.length).map (fun j => singleV (j.castSucc, (1 : Fin 2), (0 : Fin 2)))).map
        rowBits := by
    rw [← List.map_coe_finRange_eq_range (n := u.length), List.map_map, List.map_map]
    apply List.map_congr_left
    intro j _
    simp [Function.comp, rowBits_singleV]
  unfold forcingRowsFn forcingRows
  simp only [List.map_append, List.map_cons, List.map_nil, rowBits_zeroV, rowBits_oneV, hA, hB,
    rowBits_singleV]
  simp

theorem getElem?_flatMap_const {α β : Type} (f : α → List β) (k : ℕ) (hk0 : 0 < k)
    (hk : ∀ a, (f a).length = k) :
    ∀ (l : List α) (i : ℕ), (l.flatMap f)[i]? = (l[i / k]?).bind fun a => (f a)[i % k]? := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons a t ih =>
    intro i
    rw [List.flatMap_cons]
    by_cases hi : i < k
    · rw [List.getElem?_append_left (by rw [hk]; exact hi), Nat.div_eq_of_lt hi,
        Nat.mod_eq_of_lt hi]
      simp
    · push Not at hi
      rw [List.getElem?_append_right (by rw [hk]; exact hi), hk, ih]
      have h1 : i / k = (i - k) / k + 1 := by
        rw [show i = (i - k) + k * 1 by omega, Nat.add_mul_div_left _ _ hk0]
        simp
      have h2 : i % k = (i - k) % k := by
        rw [show i = (i - k) + k * 1 by omega, Nat.add_mul_mod_self_left]
        simp
      rw [h1, h2]
      simp

/-- The four bits of a dense slot's block. -/
def blk : Option Bool → List Bool
  | none => [false, false, false, false]
  | some true => [true, false, true, false]
  | some false => [false, true, true, false]

theorem slotBlocks_flatMap (l : List (Option Bool)) :
    slotBlocks (l.flatMap encodeSlot) = l.flatMap blk := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rcases s with _ | _ | _ <;> simp [encodeSlot, slotBlocks, slotBlock, blk, ih]

theorem blk_get (s : Option Bool) (r : ℕ) (hr : r < 4) :
    (blk s)[r]? = some (rBit s ⟨r / 2, by omega⟩ ⟨r % 2, by omega⟩) := by
  rcases s with _ | _ | _ <;> interval_cases r <;> rfl

theorem length_flatMap_blk (l : List (Option Bool)) : (l.flatMap blk).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih => rcases s with _ | _ | _ <;> simp [blk, ih] <;> omega

theorem clauseRowBits_dense {n : ℕ} (cl : Cl n) :
    clauseRowBits ((List.ofFn cl).flatMap encodeSlot) = rowBits (clauseV cl) := by
  unfold clauseRowBits
  rw [slotBlocks_flatMap]
  apply List.ext_getElem?
  intro i
  symm
  have hlen : ((List.ofFn cl).flatMap blk).length = 4 * n := by
    rw [length_flatMap_blk]; simp
  by_cases hi : i < 4 * (n + 1)
  · rw [List.getElem?_eq_getElem (by rw [length_rowBits]; exact hi), rowBits_getElem _ i hi]
    by_cases hn : i < 4 * n
    · rw [List.getElem?_append_left (by rw [hlen]; exact hn),
        getElem?_flatMap_const blk 4 (by norm_num) (fun s => by rcases s with _ | _ | _ <;> rfl)]
      have h1 : (List.ofFn cl)[i / 4]? = some (cl ⟨i / 4, by omega⟩) := by
        simp [List.getElem?_ofFn]
        omega
      rw [h1, Option.bind_some, blk_get _ _ (by omega)]
      simp only [clauseV, show i / 4 < n by omega, dite_eq_left]
      congr 2
      apply Fin.ext
      simp
    · have h2 : i - 4 * n < 4 := by omega
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      have h3 : ¬ (i / 4 < n) := by omega
      have key : ∀ r, r < 4 → ([true, false, true, false] : List Bool)[r]? =
          some (decide (r % 2 = 0)) := by
        intro r hr; interval_cases r <;> rfl
      rw [key (i - 4 * n) h2]
      simp [clauseV, h3, mBitR, Fin.ext_iff]
      omega
  · rw [List.getElem?_eq_none (by rw [length_rowBits]; omega)]
    symm
    rw [List.getElem?_eq_none]
    simp [hlen]
    omega

theorem cubeWord_ofFn {L : ℕ} (σ : Fin L → Bool) :
    cubeWord (List.ofFn σ) = permWord (cube σ) := by
  unfold cubeWord permWord
  apply List.ext_getElem?
  intro i
  rw [List.length_ofFn]
  rw [getElem?_flatMap_const (fun j => if (List.ofFn σ).getD j false then [2 * j + 2, 2 * j + 1]
    else [2 * j + 1, 2 * j + 2]) 2 (by norm_num)
    (fun j => by split_ifs <;> rfl), List.getElem?_ofFn]
  by_cases hi : i < L * 2
  · have ha : i / 2 < L := by omega
    simp only [hi, List.getElem?_range, ha, Option.bind_some, dite_eq_left]
    have hget : (List.ofFn σ).getD (i / 2) false = σ ⟨i / 2, ha⟩ := by
      simp [List.getD_eq_getElem?_getD, ha]
    rw [hget]
    have hp : (⟨i, hi⟩ : Fin (L * 2)) = pairEquiv L (⟨i / 2, ha⟩, ⟨i % 2, by omega⟩) := by
      apply Fin.ext
      rw [pairEquiv_val]
      simp only
      omega
    rw [hp, cube_apply, pairEquiv_val]
    have hu : (i % 2 = 0 ∨ i % 2 = 1) := by omega
    rcases hu with hu | hu <;> cases hσ : σ ⟨i / 2, ha⟩ <;> simp [hu] <;> omega
  · have ha : ¬ (i / 2 < L) := by omega
    simp [hi, ha]

/-- The bits of a dense clause over `n` slots. -/
def denseBits {n : ℕ} (cl : Cl n) : List Bool := (List.ofFn cl).flatMap encodeSlot

theorem permRows_eq (n : ℕ) (φ : List (Cl n)) :
    permRows n φ = cubeRowsFn (forcingRowsFn (List.replicate n true) ++
      clauseRowsFn (φ.map denseBits)) := by
  have h1 : permRows n φ = ((hamRows n φ).map rowBits).map cubeWord := by
    simp only [permRows, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro v _
    exact (cubeWord_ofFn (toCube v)).symm
  rw [h1, cubeRowsFn]
  congr 1
  simp only [hamRows, List.map_append, List.map_map]
  rw [forcingRowsFn_eq n (List.replicate n true) (by simp), clauseRowsFn, List.map_map]
  congr 1
  apply List.map_congr_left
  intro cl _
  exact (clauseRowBits_dense cl).symm

end Cslib.Complexity.PermutationConsensus.Machine
