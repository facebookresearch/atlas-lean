/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.BinPacking
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Basic.Real.Basic
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
import MathlibExt.Computability.TuringMachine.Composition

/-!
# An absolute bin-packing approximation below 3/2 implies P = NP

This module proves `p_eq_np_of_bin_packing_approximation_lt_three_halves`
(Williamson–Shmoys 2011; Karp 1972): if a polynomial-time algorithm `pack` packs every finite
list of positive integer item sizes bounded by a positive capacity into at most $\rho < 3/2$
times the optimal number of bins, then $\mathrm{P} = \mathrm{NP}$.

## Proof overview

1. **Positive-item reduction from `PARTITION` to 2-bin `BIN PACKING`**: Given a list of
   natural numbers $a_1, \dots, a_n$ with sum $S = \sum_i a_i$, set capacity $B = 2S + 1 > 0$
   and items
   $$\text{items}(a) = [S + 1, S + 1] \mathbin{+\!+} [2 a_i : a_i > 0].$$
   Every item satisfies $0 < s \le B$, and the two $(S+1)$-items cannot share a bin of capacity
   $2S+1$, so $\text{items}(a)$ fits in $2$ bins of capacity $B$ if and only if $a$ is a
   yes-instance of `PARTITION`.
2. **Polynomial-time composition**: We compose three polynomial-time maps:
   - `prep : List Bool → List ℕ × ℕ` (built from `Partition.reduceToSubsetSum` and a
     linear-time `TM2` component machine that drops zero blocks, computes $S + 1$ and $2S + 1$
     in LSB-first binary, and sends malformed inputs to `([1, 1, 1], 1)`),
   - `pack : List ℕ × ℕ → List (List ℕ)` (given),
   - `checkLen : List (List ℕ) → Bool` (`bins.length ≤ 2`, computed by a 7-label linear-time
     `TM2` component machine counting self-delimiting blocks).
   Since $\rho < 3/2$ gives $\rho \cdot 2 < 3$, `checkLen (pack (prep x)) = partitionDec x` for
   every bitstring $x$, so `partitionDec ∈ P` and hence $\mathrm{P} = \mathrm{NP}$ by
   NP-completeness of `PARTITION`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.BinPackingApproximationWanted

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete MetaMathlibExt.Complexity.NPComplete.BinPacking

/-! ### Section 1: Combinatorial reduction from `PARTITION` to positive-item 2-bin `BIN PACKING` -/

private lemma sublist_complement {α : Type} {s a : List α} (hs : s.Sublist a) :
    ∃ r, (s ++ r).Perm a := by
  induction hs with
  | slnil => exact ⟨[], .rfl⟩
  | @cons s a x _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨x :: r, List.perm_middle.trans (hr.cons x)⟩
  | cons_cons x _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r, hr.cons x⟩

private lemma sum_filter_ne_zero (as : List ℕ) :
    (as.filter (fun n => decide (n ≠ 0))).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a = 0
    · subst ha; simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.sum_cons, zero_add, ih]
    · simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte,
        List.sum_cons, ih]

private lemma partitionFeasible_filter_ne_zero (as : List ℕ) :
    Partition.PartitionFeasible (as.filter (fun n => decide (n ≠ 0))) ↔
      Partition.PartitionFeasible as := by
  rw [Partition.feasible_iff_doubled_sublist, Partition.feasible_iff_doubled_sublist,
    sum_filter_ne_zero]
  constructor
  · rintro ⟨s, hs, hsum⟩
    exact ⟨s, hs.trans (List.filter_sublist.map (· * 2)), hsum⟩
  · rintro ⟨s, hs, hsum⟩
    have hfm : ∀ l : List ℕ, (l.map (· * 2)).filter (fun n => decide (n ≠ 0)) =
        (l.filter (fun n => decide (n ≠ 0))).map (· * 2) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases ha : a = 0
        · subst ha
          simp only [List.map_cons, zero_mul, List.filter_cons, ne_eq, not_true_eq_false,
            decide_false, Bool.false_eq_true, ↓reduceIte, ih]
        · have ha2 : a * 2 ≠ 0 := by omega
          simp only [List.map_cons, List.filter_cons, ne_eq, ha, ha2, not_false_eq_true,
            decide_true, ↓reduceIte, ih]
    refine ⟨s.filter (fun n => decide (n ≠ 0)), hfm as ▸ List.Sublist.filter _ hs, ?_⟩
    rw [sum_filter_ne_zero]
    exact hsum

private def paddedItems (as : List ℕ) : List ℕ :=
  (as.sum + 1) :: (as.sum + 1) :: (as.filter (fun n => decide (n ≠ 0))).map (· * 2)

private lemma paddedItems_bounds (as : List ℕ) :
    0 < 2 * as.sum + 1 ∧
      ∀ size ∈ paddedItems as, 0 < size ∧ size ≤ 2 * as.sum + 1 := by
  refine ⟨by omega, fun size hsize => ?_⟩
  simp only [paddedItems, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq] at hsize
  rcases hsize with rfl | rfl | ⟨a, ⟨ha_mem, ha_ne⟩, rfl⟩
  · omega
  · omega
  · have hle : a ≤ as.sum := List.le_sum_of_mem ha_mem
    omega

private lemma paddedItems_sum (as : List ℕ) :
    (paddedItems as).sum = 4 * as.sum + 2 := by
  have hd : ((as.filter (fun n => decide (n ≠ 0))).map (· * 2)).sum = as.sum * 2 := by
    have h1 : ((as.filter (fun n => decide (n ≠ 0))).map (· * 2)).sum =
        (as.filter (fun n => decide (n ≠ 0))).sum * 2 := by
      simpa using List.sum_map_mul_right (as.filter (fun n => decide (n ≠ 0))) id 2
    rw [h1, sum_filter_ne_zero]
  simp only [paddedItems, List.sum_cons, hd]
  omega

private lemma count_mul_le_sum (b : List ℕ) (x : ℕ) : b.count x * x ≤ b.sum := by
  induction b with
  | nil => simp
  | cons y b ih =>
    by_cases h : y = x
    · subst h; simp only [List.count_cons_self, List.sum_cons, add_mul, one_mul]; omega
    · rw [List.count_cons, beq_eq_false_iff_ne.mpr h]
      simp only [List.sum_cons, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega

private lemma padded_two_bins_iff (as : List ℕ) :
    BinPackingFeasible (paddedItems as, 2 * as.sum + 1, 2) ↔ Partition.PartitionFeasible as := by
  rw [← partitionFeasible_filter_ne_zero as, Partition.feasible_iff_doubled_sublist,
    sum_filter_ne_zero]
  let pos := as.filter (fun n => decide (n ≠ 0))
  have hpos_sum : pos.sum = as.sum := sum_filter_ne_zero as
  have hmap_sum : (pos.map (· * 2)).sum = as.sum * 2 := by
    have h1 : (pos.map (· * 2)).sum = pos.sum * 2 := by
      simpa using List.sum_map_mul_right pos id 2
    rw [h1, hpos_sum]
  constructor
  · rintro ⟨bins, hlen, hperm, hcap⟩
    obtain ⟨b₁, b₂, rfl⟩ : ∃ b₁ b₂, bins = [b₁, b₂] := by
      match bins with
      | [b₁, b₂] => exact ⟨b₁, b₂, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hperm
    have hsum₁ : b₁.sum ≤ 2 * as.sum + 1 := hcap b₁ (by simp)
    have hsum₂ : b₂.sum ≤ 2 * as.sum + 1 := hcap b₂ (by simp)
    have htot : b₁.sum + b₂.sum = 4 * as.sum + 2 := by
      rw [← List.sum_append, hperm.sum_eq, paddedItems_sum]
    have hcnt : (b₁ ++ b₂).count (as.sum + 1) = (paddedItems as).count (as.sum + 1) :=
      hperm.count_eq (as.sum + 1)
    have hcnt_ge : 2 ≤ (b₁ ++ b₂).count (as.sum + 1) := by
      rw [hcnt]
      simp [paddedItems]
    rw [List.count_append] at hcnt_ge
    have hc1_le : b₁.count (as.sum + 1) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hle_sum : b₁.count (as.sum + 1) * (as.sum + 1) ≤ b₁.sum :=
        count_mul_le_sum b₁ (as.sum + 1)
      have h2 : 2 * (as.sum + 1) ≤ b₁.count (as.sum + 1) * (as.sum + 1) :=
        Nat.mul_le_mul_right _ hgt
      omega
    have hc2_le : b₂.count (as.sum + 1) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hle_sum : b₂.count (as.sum + 1) * (as.sum + 1) ≤ b₂.sum :=
        count_mul_le_sum b₂ (as.sum + 1)
      have h2 : 2 * (as.sum + 1) ≤ b₂.count (as.sum + 1) * (as.sum + 1) :=
        Nat.mul_le_mul_right _ hgt
      omega
    have hmem₁ : as.sum + 1 ∈ b₁ := List.count_pos_iff.mp (by omega)
    have hmem₂ : as.sum + 1 ∈ b₂ := List.count_pos_iff.mp (by omega)
    let b₁' := b₁.erase (as.sum + 1)
    let b₂' := b₂.erase (as.sum + 1)
    have hp₁ : ((as.sum + 1) :: b₁').Perm b₁ := (List.perm_cons_erase hmem₁).symm
    have hp₂ : ((as.sum + 1) :: b₂').Perm b₂ := (List.perm_cons_erase hmem₂).symm
    have hcomb : ((as.sum + 1) :: (as.sum + 1) :: (b₁' ++ b₂')).Perm (b₁ ++ b₂) := by
      have h1 : ((as.sum + 1) :: b₁' ++ (as.sum + 1) :: b₂').Perm (b₁ ++ b₂) :=
        hp₁.append hp₂
      have h2 : ((as.sum + 1) :: (as.sum + 1) :: (b₁' ++ b₂')).Perm
          ((as.sum + 1) :: b₁' ++ (as.sum + 1) :: b₂') := by
        simpa [List.cons_append] using
          (List.perm_middle (a := as.sum + 1) (l₁ := b₁') (l₂ := b₂')).symm.cons
            (as.sum + 1)
      exact h2.trans h1
    have hperm_rest : (b₁' ++ b₂').Perm (pos.map (· * 2)) := by
      have hfull : ((as.sum + 1) :: (as.sum + 1) :: (b₁' ++ b₂')).Perm
          ((as.sum + 1) :: (as.sum + 1) :: pos.map (· * 2)) := hcomb.trans hperm
      exact (List.perm_cons (as.sum + 1)).mp ((List.perm_cons (as.sum + 1)).mp hfull)
    have hsum₁' : b₁'.sum = as.sum := by
      have h1 := hp₁.sum_eq
      simp only [List.sum_cons] at h1
      omega
    obtain ⟨s, hsp, hss⟩ :=
      List.exists_perm_sublist (List.sublist_append_left b₁' b₂') hperm_rest
    exact ⟨s, hss, by rw [hsp.sum_eq, hsum₁']⟩
  · rintro ⟨s, hs, hsum_s⟩
    obtain ⟨r, hr⟩ := sublist_complement hs
    have hsum_r : r.sum = as.sum := by
      have ht := hr.sum_eq
      rw [List.sum_append, hmap_sum] at ht
      omega
    refine ⟨[(as.sum + 1) :: s, (as.sum + 1) :: r], rfl, ?_, ?_⟩
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, paddedItems]
      have h1 : ((as.sum + 1) :: s ++ (as.sum + 1) :: r).Perm
          ((as.sum + 1) :: (as.sum + 1) :: (s ++ r)) := by
        simp [List.cons_append]
      exact h1.trans ((hr.cons (as.sum + 1)).cons (as.sum + 1))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> simp [List.sum_cons, hsum_s, hsum_r] <;> omega

/-! ### Section 2: LSB-first binary arithmetic helpers for `Computability.encodeNat` -/

private def incBits : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: incBits rest

private lemma incBits_encodePosNum (p : PosNum) :
    incBits (Computability.encodePosNum p) = Computability.encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 p _ => rfl
  | bit1 p ih => simp [Computability.encodePosNum, PosNum.succ, incBits, ih]

private lemma incBits_encodeNat (n : ℕ) :
    incBits (Computability.encodeNat n) = Computability.encodeNat (n + 1) := by
  have hcast : ((n + 1 : ℕ) : Num) = (n : Num).succ := by
    rw [Nat.cast_succ]
    cases (n : Num) with
    | zero => rfl
    | pos p => cases p <;> rfl
  rw [Computability.encodeNat, Computability.encodeNat, hcast]
  cases h : (n : Num) with
  | zero => rfl
  | pos p => exact incBits_encodePosNum p

private lemma encodeNat_two_mul_add_one (n : ℕ) :
    Computability.encodeNat (2 * n + 1) = true :: Computability.encodeNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [h1, ← incBits_encodeNat, ← incBits_encodeNat, ih]
    simp [incBits, incBits_encodeNat]

private def filterNonemptyBlocks : List Bool → List Bool
  | [] => []
  | false :: rest => filterNonemptyBlocks rest
  | true :: b :: rest => true :: b :: filterNonemptyCont rest
  | true :: [] => []
where
  filterNonemptyCont : List Bool → List Bool
  | [] => []
  | false :: rest => false :: filterNonemptyBlocks rest
  | true :: b :: rest => true :: b :: filterNonemptyCont rest
  | true :: [] => []

private lemma filterNonemptyCont_delimit (l rest : List Bool) :
    filterNonemptyBlocks.filterNonemptyCont (delimit l ++ rest) =
      delimit l ++ filterNonemptyBlocks rest := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, filterNonemptyBlocks.filterNonemptyCont, ih]

private lemma filterNonemptyBlocks_delimit_append (l rest : List Bool) :
    filterNonemptyBlocks (delimit l ++ rest) =
      (if l.isEmpty then [] else delimit l) ++ filterNonemptyBlocks rest := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [delimit, List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      filterNonemptyBlocks, filterNonemptyCont_delimit]

private lemma encodeNat_eq_nil_iff (n : ℕ) :
    Computability.encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have hlen : (Computability.encodeNat n).length = 0 := by rw [h]; rfl
    rw [BinaryNatEncoding.length_encodeNat] at hlen
    exact Nat.size_eq_zero.mp hlen
  · rintro rfl; rfl

private lemma filterNonemptyBlocks_bitEncode_nat (as : List ℕ) :
    filterNonemptyBlocks (bitEncode (as.map (· * 2))) =
      bitEncode ((as.filter (fun n => decide (n ≠ 0))).map (· * 2)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hcons : bitEncode ((a :: as).map (· * 2)) =
        delimit (Computability.encodeNat (a * 2)) ++ bitEncode (as.map (· * 2)) := rfl
    rw [hcons, filterNonemptyBlocks_delimit_append, ih]
    by_cases ha : a = 0
    · subst ha
      simp [Computability.encodeNat, Computability.encodeNum]
    · have hne : (Computability.encodeNat (a * 2)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        have h0 : Computability.encodeNat (a * 2) ≠ [] := by
          intro h
          have := (encodeNat_eq_nil_iff (a * 2)).mp h
          omega
        exact List.exists_mem_of_ne_nil _ h0
      have hfilt : (a :: as).filter (fun n => decide (n ≠ 0)) =
          a :: as.filter (fun n => decide (n ≠ 0)) := by
        simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte]
      rw [hne, hfilt]
      rfl

/-! ### Section 3: Linear-time `TM2` component for `checkLen (bins : List (List ℕ))` -/

namespace CheckLenMachine

open Turing Function TM2Program Cslib.Complexity

private def evalB2 : List Bool → Bool
  | [] => true
  | _ :: _ => false

mutual
private def evalB1 : List Bool → Bool
  | [] => true
  | false :: rest => evalB2 rest
  | true :: rest => evalB1p rest

private def evalB1p : List Bool → Bool
  | [] => false
  | _ :: rest => evalB1 rest
end

mutual
private def evalB0 : List Bool → Bool
  | [] => true
  | false :: rest => evalB1 rest
  | true :: rest => evalB0p rest

private def evalB0p : List Bool → Bool
  | [] => false
  | _ :: rest => evalB0 rest
end

private lemma evalB0_delimit (l rest : List Bool) :
    evalB0 (delimit l ++ rest) = evalB1 rest := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, evalB0, evalB0p, ih]

private lemma evalB1_delimit (l rest : List Bool) :
    evalB1 (delimit l ++ rest) = evalB2 rest := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, evalB1, evalB1p, ih]

private lemma evalB0_bitEncode (bins : List (List ℕ)) :
    evalB0 (bitEncode bins) = decide (bins.length ≤ 2) := by
  change evalB0 (((bins.map bitEncode).map delimit).flatten) = decide (bins.length ≤ 2)
  match bins with
  | [] => rfl
  | [b₁] =>
    simpa [evalB1] using evalB0_delimit (bitEncode b₁) []
  | [b₁, b₂] =>
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_cons, List.length_nil, Nat.reduceAdd, le_refl, decide_true]
    rw [evalB0_delimit, ← List.append_nil (delimit (bitEncode b₂)), evalB1_delimit]
    rfl
  | b₁ :: b₂ :: b₃ :: bs =>
    simp only [List.map_cons, List.flatten_cons, List.length_cons]
    have hle : ¬ (bs.length + 1 + 1 + 1 ≤ 2) := by omega
    simp only [hle, decide_false]
    rw [evalB0_delimit, evalB1_delimit]
    cases h : delimit (bitEncode b₃) with
    | nil => cases hb : bitEncode b₃ <;> rw [hb] at h <;> cases h
    | cons c cs => rfl

private inductive Lab | b0 | b0p | b1 | b1p | b2 | yes | no | done
  deriving DecidableEq

private instance : Fintype Lab where
  elems := ⟨↑[Lab.b0, .b0p, .b1, .b1p, .b2, .yes, .no, .done], by decide⟩
  complete l := by cases l <;> decide

private def prog : Lab → TM2.Stmt (fun _ : Bool => Bool) Lab Bool
  | .b0 => .peek false (fun _ o => o.isNone) <| .branch id (.goto fun _ => .yes)
      (.pop false (fun _ o => o.getD false) <|
        .branch id (.goto fun _ => .b0p) (.goto fun _ => .b1))
  | .b0p => .pop false (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .b0) (.goto fun _ => .no)
  | .b1 => .peek false (fun _ o => o.isNone) <| .branch id (.goto fun _ => .yes)
      (.pop false (fun _ o => o.getD false) <|
        .branch id (.goto fun _ => .b1p) (.goto fun _ => .b2))
  | .b1p => .pop false (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .b1) (.goto fun _ => .no)
  | .b2 => .pop false (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .no) (.goto fun _ => .yes)
  | .yes => .push true (fun _ => true) (.goto fun _ => .done)
  | .no => .push true (fun _ => false) (.goto fun _ => .done)
  | .done => .halt

private def st (inp out : List Bool) : Bool → List Bool
  | false => inp
  | true => out

private lemma run_finish (b : Bool) (inp : List Bool) (v : Bool) :
    ∃ w S', Run prog 1 ⟨some (if b then Lab.yes else Lab.no), v, st inp []⟩
      ⟨some .done, w, S'⟩ ∧ S' true = [b] := by
  cases b with
  | true =>
    refine ⟨v, update (st inp []) true [true], Run.single ?_, by simp⟩
    simp [prog, TM2.stepAux, st]
  | false =>
    refine ⟨v, update (st inp []) true [false], Run.single ?_, by simp⟩
    simp [prog, TM2.stepAux, st]

private lemma run_b2 (x : List Bool) (v : Bool) :
    ∃ w inp, RunLe prog (x.length + 1) ⟨some .b2, v, st x []⟩
      ⟨some (if evalB2 x then .yes else .no), w, st inp []⟩ := by
  cases x with
  | nil =>
    refine ⟨false, [], 1, by omega, Run.single ?_⟩
    simp [prog, TM2.stepAux, st, evalB2]
  | cons a rest =>
    refine ⟨true, rest, 1, by omega, Run.single ?_⟩
    change TM2.Cfg.mk (some Lab.no) true (update (st (a :: rest) []) false rest) =
      TM2.Cfg.mk (some Lab.no) true (st rest [])
    congr 1; funext k; cases k <;> rfl

private lemma run_b1 (x : List Bool) : ∀ (v : Bool),
    (∃ w inp, RunLe prog (x.length + 1) ⟨some .b1, v, st x []⟩
      ⟨some (if evalB1 x then .yes else .no), w, st inp []⟩) ∧
    (∃ w inp, RunLe prog (x.length + 1) ⟨some .b1p, v, st x []⟩
      ⟨some (if evalB1p x then .yes else .no), w, st inp []⟩) := by
  induction x with
  | nil =>
    intro v
    constructor
    · refine ⟨true, [], 1, le_rfl, Run.single ?_⟩
      simp [prog, TM2.stepAux, st, evalB1]
    · refine ⟨false, [], 1, le_rfl, Run.single ?_⟩
      simp [prog, TM2.stepAux, st, evalB1p]
  | cons a rest ih =>
    intro v
    constructor
    · cases a with
      | false =>
        have r1 : Run prog 1 ⟨some .b1, v, st (false :: rest) []⟩
            ⟨some .b2, false, st rest []⟩ := by
          apply Run.single
          change TM2.Cfg.mk (some Lab.b2) false (update (st (false :: rest) []) false rest) = _
          congr 1; funext k; cases k <;> rfl
        obtain ⟨w, inp, r2⟩ := run_b2 rest false
        exact ⟨w, inp, ((r1.le le_rfl).trans r2).mono (by simp; omega)⟩
      | true =>
        have r1 : Run prog 1 ⟨some .b1, v, st (true :: rest) []⟩
            ⟨some .b1p, true, st rest []⟩ := by
          apply Run.single
          change TM2.Cfg.mk (some Lab.b1p) true (update (st (true :: rest) []) false rest) = _
          congr 1; funext k; cases k <;> rfl
        obtain ⟨w, inp, r2⟩ := (ih true).2
        exact ⟨w, inp, ((r1.le le_rfl).trans r2).mono (by simp; omega)⟩
    · have r1 : Run prog 1 ⟨some .b1p, v, st (a :: rest) []⟩
          ⟨some .b1, true, st rest []⟩ := by
        apply Run.single
        change TM2.Cfg.mk (some Lab.b1) true (update (st (a :: rest) []) false rest) = _
        congr 1; funext k; cases k <;> rfl
      obtain ⟨w, inp, r2⟩ := (ih true).1
      exact ⟨w, inp, ((r1.le le_rfl).trans r2).mono (by simp; omega)⟩

private lemma run_b0 (x : List Bool) : ∀ (v : Bool),
    (∃ w inp, RunLe prog (x.length + 1) ⟨some .b0, v, st x []⟩
      ⟨some (if evalB0 x then .yes else .no), w, st inp []⟩) ∧
    (∃ w inp, RunLe prog (x.length + 1) ⟨some .b0p, v, st x []⟩
      ⟨some (if evalB0p x then .yes else .no), w, st inp []⟩) := by
  induction x with
  | nil =>
    intro v
    constructor
    · refine ⟨true, [], 1, le_rfl, Run.single ?_⟩
      simp [prog, TM2.stepAux, st, evalB0]
    · refine ⟨false, [], 1, le_rfl, Run.single ?_⟩
      simp [prog, TM2.stepAux, st, evalB0p]
  | cons a rest ih =>
    intro v
    constructor
    · cases a with
      | false =>
        have r1 : Run prog 1 ⟨some .b0, v, st (false :: rest) []⟩
            ⟨some .b1, false, st rest []⟩ := by
          apply Run.single
          change TM2.Cfg.mk (some Lab.b1) false (update (st (false :: rest) []) false rest) = _
          congr 1; funext k; cases k <;> rfl
        obtain ⟨w, inp, r2⟩ := (run_b1 rest false).1
        exact ⟨w, inp, ((r1.le le_rfl).trans r2).mono (by simp; omega)⟩
      | true =>
        have r1 : Run prog 1 ⟨some .b0, v, st (true :: rest) []⟩
            ⟨some .b0p, true, st rest []⟩ := by
          apply Run.single
          change TM2.Cfg.mk (some Lab.b0p) true (update (st (true :: rest) []) false rest) = _
          congr 1; funext k; cases k <;> rfl
        obtain ⟨w, inp, r2⟩ := (ih true).2
        exact ⟨w, inp, ((r1.le le_rfl).trans r2).mono (by simp; omega)⟩
    · have r1 : Run prog 1 ⟨some .b0p, v, st (a :: rest) []⟩
          ⟨some .b0, true, st rest []⟩ := by
        apply Run.single
        change TM2.Cfg.mk (some Lab.b0) true (update (st (a :: rest) []) false rest) = _
        congr 1; funext k; cases k <;> rfl
      obtain ⟨w, inp, r2⟩ := (ih true).1
      exact ⟨w, inp, ((r1.le le_rfl).trans r2).mono (by simp; omega)⟩

private noncomputable def comp : Host.Comp where
  K := Bool
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [false, true]
  ks_nodup := by decide
  mem_ks k := by cases k <;> simp

private lemma run_raw (x : List Bool) :
    ∃ v S', RunLe prog (x.length + 2)
      ⟨some .b0, false, update (fun _ => []) false x⟩
      ⟨some .done, v, S'⟩ ∧ S' true = [evalB0 x] := by
  have hst : update (fun _ : Bool => ([] : List Bool)) false x = st x [] := by
    funext k; cases k <;> rfl
  rw [hst]
  obtain ⟨w, inp, h1⟩ := (run_b0 x false).1
  obtain ⟨w', S', h2, hout⟩ := run_finish (evalB0 x) inp w
  exact ⟨w', S', (h1.trans (h2.le le_rfl)).mono (by omega), hout⟩

private def checkLen (bins : List (List ℕ)) : Bool :=
  decide (bins.length ≤ 2)

private theorem isPolyTime_checkLen : IsPolyTime checkLen := by
  let M : TM2ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l)
      (fun x => [evalB0 x]) :=
    Host.reduction (c := comp) (cX := false) (cO := true) (gX := id)
      (start := .b0) (done := .done) (Equiv.refl Bool) (fun x => [evalB0 x])
      (Polynomial.X + 2) rfl (fun x => by
        obtain ⟨v, S', h, hout⟩ := run_raw x
        refine ⟨v, S', ?_, ?_⟩
        · dsimp only [comp]
          rw [List.map_id, Polynomial.eval_add, Polynomial.eval_X]
          have h2 : (2 : Polynomial ℕ).eval x.length = 2 := by simp
          rwa [h2]
        · change S' true = [evalB0 x]
          exact hout)
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun bins => by
      have h := M.outputsFun (bitEncode bins)
      have heq : [evalB0 (bitEncode bins)] = bitEncode (checkLen bins) := by
        rw [evalB0_bitEncode]; rfl
      rw [heq] at h
      exact h
  }⟩

end CheckLenMachine

/-! ### Section 4: Linear-time `TM2` component for `prep : List Bool → List ℕ × ℕ` -/

namespace PrepMachine

open Turing Function TM2Program TM2Embedding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private def badInstance : List ℕ × ℕ := ([1, 1, 1], 1)

private def badBits : List Bool := bitEncode badInstance

private def prepRaw (x : List Bool) : List Bool :=
  match undelimit x with
  | some (p, r) =>
    if r.isEmpty && !p.isEmpty then badBits
    else
      delimit (delimit (incBits p) ++ delimit (incBits p) ++ filterNonemptyBlocks r) ++
        (true :: p)
  | none => badBits

private noncomputable def prep (x : List Bool) : List ℕ × ℕ :=
  match bitDecode (α := List ℕ) x with
  | some as => (paddedItems as, 2 * as.sum + 1)
  | none => badInstance

private lemma prepRaw_reduceToSubsetSum (x : List Bool) :
    prepRaw (Partition.reduceToSubsetSum x) = bitEncode (prep x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    rw [Partition.reduceToSubsetSum, hd, prep, hd]
    rfl
  | some as =>
    rw [Partition.reduceToSubsetSum, hd, prep, hd]
    have hr : encodeSS (as.map (· * 2)) as.sum =
        delimit (Computability.encodeNat as.sum) ++ bitEncode (as.map (· * 2)) := by
      simp only [encodeSS, List.flatMap_def]
      change _ = delimit (Computability.encodeNat as.sum) ++
        (((as.map (· * 2)).map Computability.encodeNat).map delimit).flatten
      simp only [List.map_map, Function.comp_def]
    have hn' : ((bitEncode (as.map (· * 2))).isEmpty &&
        !(Computability.encodeNat as.sum).isEmpty) = false := by
      cases as with
      | nil => rfl
      | cons a as =>
        change (((((a * 2 :: as.map (· * 2)).map Computability.encodeNat).map
          delimit).flatten).isEmpty && _) = false
        simp only [List.map_cons, List.flatten_cons, List.isEmpty_append]
        have h : (delimit (Computability.encodeNat (a * 2))).isEmpty = false := by
          generalize Computability.encodeNat (a * 2) = q
          cases q <;> rfl
        rw [h]; rfl
    dsimp only
    rw [prepRaw, hr, undelimit_delimit]
    simp only [hn', Bool.false_eq_true, ↓reduceIte, incBits_encodeNat,
      filterNonemptyBlocks_bitEncode_nat]
    change delimit (delimit (bitEncode (as.sum + 1)) ++ delimit (bitEncode (as.sum + 1)) ++
        bitEncode ((as.filter (fun n => decide (n ≠ 0))).map (· * 2))) ++
      (true :: Computability.encodeNat as.sum) =
      delimit (bitEncode (paddedItems as)) ++ bitEncode (2 * as.sum + 1)
    have hcap : true :: Computability.encodeNat as.sum = bitEncode (2 * as.sum + 1) := by
      rw [← encodeNat_two_mul_add_one]; rfl
    have hitems : delimit (bitEncode (as.sum + 1)) ++ delimit (bitEncode (as.sum + 1)) ++
        bitEncode ((as.filter (fun n => decide (n ≠ 0))).map (· * 2)) =
        bitEncode (paddedItems as) := by
      simp only [paddedItems, List.append_assoc]
      rfl
    rw [hcap, hitems]

private abbrev K := PairSplit.K ⊕ Fin 4

private abbrev Lab := PairSplit.Lab ⊕ Fin 22

private def emb : SEmb (fun _ : PairSplit.K => Bool) (fun _ : K => Bool) where
  e := Sum.inl
  inj _ _ := Sum.inl.inj
  ι _ := Equiv.refl Bool

private def redirect : PairSplit.Lab → Lab
  | .good => .inr 0
  | .bad => .inr 20
  | l => .inl l

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .inl l => mapS emb redirect (PairSplit.prog l)
  -- 0: check malformed `r.isEmpty && !p.isEmpty`
  | .inr 0 => .peek (.inl .input) (fun _ o => o.isNone) <| .branch id
      (.peek (.inl .left) (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => .inr 20) (.goto fun _ => .inr 1))
      (.goto fun _ => .inr 1)
  -- 1: split `left` (= `p`) into `s1` and `s2` (both `p.reverse`)
  | .inr 1 => splitB (.inl .left) (.inr 1) (.inr 2) some id id (.inr 1) (.inr 2)
  -- 2: move `s1` (`p.reverse`) to `s0` (`p`)
  | .inr 2 => moveB (.inr 1) (.inr 0) some id (.inr 2) (.inr 3)
  -- 3: push `true` onto `s0` → `s0 = true :: p`
  | .inr 3 => .push (.inr 0) (fun _ => true) (.goto fun _ => .inr 4)
  -- 4: move `s2` (`p.reverse`) back to `left` (`p`)
  | .inr 4 => moveB (.inr 2) (.inl .left) some id (.inr 4) (.inr 5)
  -- 5: `incCarry`: pop `left`, carry=1, push onto `s1`
  | .inr 5 => .peek (.inl .left) (fun _ o => o.isNone) <| .branch id
      (.push (.inr 1) (fun _ => true) (.goto fun _ => .inr 7))
      (.pop (.inl .left) (fun _ o => o.getD false) <| .branch id
        (.push (.inr 1) (fun _ => false) (.goto fun _ => .inr 5))
        (.push (.inr 1) (fun _ => true) (.goto fun _ => .inr 6)))
  -- 6: `incCopy`: pop remaining `left` onto `s1`
  | .inr 6 => .peek (.inl .left) (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .inr 7)
      (.pop (.inl .left) (fun _ o => o.getD false) <|
        .push (.inr 1) id (.goto fun _ => .inr 6))
  -- 7: split `s1` (`(incBits p).reverse`) into `s2` and `s3` (both `incBits p`)
  | .inr 7 => splitB (.inr 1) (.inr 2) (.inr 3) some id id (.inr 7) (.inr 8)
  -- 8..11: filter `input` (`r`) onto `s1` (`(filterNonemptyBlocks r).reverse`)
  | .inr 8 => .peek (.inl .input) (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .inr 12)
      (.pop (.inl .input) (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => .inr 9) (.goto fun _ => .inr 8))
  | .inr 9 => .peek (.inl .input) (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .inr 12)
      (.pop (.inl .input) (fun _ o => o.getD false) <|
        .push (.inr 1) (fun _ => true) <| .push (.inr 1) id (.goto fun _ => .inr 10))
  | .inr 10 => .peek (.inl .input) (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .inr 12)
      (.pop (.inl .input) (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => .inr 11)
        (.push (.inr 1) (fun _ => false) (.goto fun _ => .inr 8)))
  | .inr 11 => .peek (.inl .input) (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .inr 12)
      (.pop (.inl .input) (fun _ o => o.getD false) <|
        .push (.inr 1) (fun _ => true) <| .push (.inr 1) id (.goto fun _ => .inr 10))
  -- 12: move `s1` (`(filterNonemptyBlocks r).reverse`) to `left`
  | .inr 12 => moveB (.inr 1) (.inl .left) some id (.inr 12) (.inr 13)
  -- 13..14: frame `s2` (`incBits p`) via `s1` onto `left`
  | .inr 13 => emitFrame (.inr 2) (.inr 1) some id (.inr 13) (.inr 14)
  | .inr 14 => moveB (.inr 1) (.inl .left) some id (.inr 14) (.inr 15)
  -- 15..16: frame `s3` (`incBits p`) via `s1` onto `left`
  | .inr 15 => emitFrame (.inr 3) (.inr 1) some id (.inr 15) (.inr 16)
  | .inr 16 => moveB (.inr 1) (.inl .left) some id (.inr 16) (.inr 17)
  -- 17..18: frame `left` (`inner`) via `s1` onto `s0` (`true :: p`)
  | .inr 17 => emitFrame (.inl .left) (.inr 1) some id (.inr 17) (.inr 18)
  | .inr 18 => moveB (.inr 1) (.inr 0) some id (.inr 18) (.inr 21)
  -- 19: unused
  | .inr 19 => .halt
  -- 20: emit `badBits` onto `s0` and halt at 21
  | .inr 20 => emitR (.inr 0) badBits (.inr 21)
  -- 21: halt
  | .inr _ => .halt

private theorem embeds : Embeds emb redirect PairSplit.prog prog := by
  intro l
  cases l with
  | good | bad => exact Or.inr rfl
  | read | copy => exact Or.inl rfl

private lemma run_incCopy (q : List Bool) : ∀ (v : Bool) (S : K → List Bool),
    S (.inl .left) = q →
    ∃ w S', Run prog (q.length + 1) ⟨some (.inr 6), v, S⟩ ⟨some (.inr 7), w, S'⟩ ∧
      S' (.inl .left) = [] ∧ S' (.inr 1) = q.reverse ++ S (.inr 1) ∧
      ∀ k, k ≠ .inl .left → k ≠ .inr 1 → S' k = S k := by
  induction q with
  | nil =>
    intro v S hq
    refine ⟨true, S, Run.single ?_, hq, by simp, fun _ _ _ => rfl⟩
    simp [prog, TM2.stepAux, hq]
  | cons b q ih =>
    intro v S hq
    let T := update (update S (.inl .left) q) (.inr 1) (b :: S (.inr 1))
    have r1 : Run prog 1 ⟨some (.inr 6), v, S⟩ ⟨some (.inr 6), b, T⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, hq, T]
    obtain ⟨w, S', r2, hl, h1, hrest⟩ := ih b T (by simp [T])
    refine ⟨w, S', (r1.trans r2).of_eq (by simp; omega), hl, ?_, ?_⟩
    · simpa [T, List.reverse_cons, List.append_assoc] using h1
    · intro k hkl hk1
      rw [hrest k hkl hk1]
      simp [T, hkl, hk1]

private lemma run_incCarry (q : List Bool) : ∀ (v : Bool) (S : K → List Bool),
    S (.inl .left) = q →
    ∃ w S', Run prog (q.length + 1) ⟨some (.inr 5), v, S⟩ ⟨some (.inr 7), w, S'⟩ ∧
      S' (.inl .left) = [] ∧ S' (.inr 1) = (incBits q).reverse ++ S (.inr 1) ∧
      ∀ k, k ≠ .inl .left → k ≠ .inr 1 → S' k = S k := by
  induction q with
  | nil =>
    intro v S hq
    let T := update S (.inr 1) (true :: S (.inr 1))
    refine ⟨true, T, Run.single ?_, by simp [T, hq], by simp [T, incBits], ?_⟩
    · simp [prog, TM2.stepAux, hq, T]
    · intro k _ hk1; simp [T, hk1]
  | cons b q ih =>
    intro v S hq
    cases b with
    | false =>
      let T := update (update S (.inl .left) q) (.inr 1) (true :: S (.inr 1))
      have r1 : Run prog 1 ⟨some (.inr 5), v, S⟩ ⟨some (.inr 6), false, T⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, hq, T]
      obtain ⟨w, S', r2, hl, h1, hrest⟩ := run_incCopy q false T (by simp [T])
      refine ⟨w, S', (r1.trans r2).of_eq (by simp; omega), hl, ?_, ?_⟩
      · simpa [T, incBits, List.reverse_cons, List.append_assoc] using h1
      · intro k hkl hk1
        rw [hrest k hkl hk1]
        simp [T, hkl, hk1]
    | true =>
      let T := update (update S (.inl .left) q) (.inr 1) (false :: S (.inr 1))
      have r1 : Run prog 1 ⟨some (.inr 5), v, S⟩ ⟨some (.inr 5), true, T⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, hq, T]
      obtain ⟨w, S', r2, hl, h1, hrest⟩ := ih true T (by simp [T])
      refine ⟨w, S', (r1.trans r2).of_eq (by simp; omega), hl, ?_, ?_⟩
      · simpa [T, incBits, List.reverse_cons, List.append_assoc] using h1
      · intro k hkl hk1
        rw [hrest k hkl hk1]
        simp [T, hkl, hk1]

private lemma run_filter_aux : ∀ (n : ℕ) (r : List Bool), r.length = n →
    ∀ (v : Bool) (S : K → List Bool), S (.inl .input) = r →
    (∃ w S', Run prog (r.length + 1) ⟨some (.inr 8), v, S⟩ ⟨some (.inr 12), w, S'⟩ ∧
      S' (.inl .input) = [] ∧ S' (.inr 1) = (filterNonemptyBlocks r).reverse ++ S (.inr 1) ∧
      ∀ k, k ≠ .inl .input → k ≠ .inr 1 → S' k = S k) ∧
    (∃ w S', Run prog (r.length + 1) ⟨some (.inr 10), v, S⟩ ⟨some (.inr 12), w, S'⟩ ∧
      S' (.inl .input) = [] ∧
      S' (.inr 1) = (filterNonemptyBlocks.filterNonemptyCont r).reverse ++ S (.inr 1) ∧
      ∀ k, k ≠ .inl .input → k ≠ .inr 1 → S' k = S k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hrlen v S hr
    match r with
    | [] =>
      constructor
      · refine ⟨true, S, Run.single ?_, hr, by simp [filterNonemptyBlocks], fun _ _ _ => rfl⟩
        simp [prog, TM2.stepAux, hr]
      · refine ⟨true, S, Run.single ?_, hr,
          by simp [filterNonemptyBlocks.filterNonemptyCont], fun _ _ _ => rfl⟩
        simp [prog, TM2.stepAux, hr]
    | [a] =>
      constructor
      · cases a with
        | false =>
          let T := update S (.inl .input) []
          have r1 : Run prog 1 ⟨some (.inr 8), v, S⟩ ⟨some (.inr 8), false, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, hr, T]
          have r2 : Run prog 1 ⟨some (.inr 8), false, T⟩ ⟨some (.inr 12), true, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, T]
          refine ⟨true, T, (r1.trans r2).of_eq (by simp), by simp [T],
            by simp [T, filterNonemptyBlocks], fun k hki _ => by simp [T, hki]⟩
        | true =>
          let T := update S (.inl .input) []
          have r1 : Run prog 1 ⟨some (.inr 8), v, S⟩ ⟨some (.inr 9), true, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, hr, T]
          have r2 : Run prog 1 ⟨some (.inr 9), true, T⟩ ⟨some (.inr 12), true, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, T]
          refine ⟨true, T, (r1.trans r2).of_eq (by simp), by simp [T],
            by simp [T, filterNonemptyBlocks], fun k hki _ => by simp [T, hki]⟩
      · cases a with
        | false =>
          let T := update (update S (.inl .input) []) (.inr 1) (false :: S (.inr 1))
          have r1 : Run prog 1 ⟨some (.inr 10), v, S⟩ ⟨some (.inr 8), false, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, hr, T]
          have r2 : Run prog 1 ⟨some (.inr 8), false, T⟩ ⟨some (.inr 12), true, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, T]
          refine ⟨true, T, (r1.trans r2).of_eq (by simp), by simp [T],
            by simp [T, filterNonemptyBlocks.filterNonemptyCont, filterNonemptyBlocks],
            fun k hki hk1 => by simp [T, hki, hk1]⟩
        | true =>
          let T := update S (.inl .input) []
          have r1 : Run prog 1 ⟨some (.inr 10), v, S⟩ ⟨some (.inr 11), true, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, hr, T]
          have r2 : Run prog 1 ⟨some (.inr 11), true, T⟩ ⟨some (.inr 12), true, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, T]
          refine ⟨true, T, (r1.trans r2).of_eq (by simp), by simp [T],
            by simp [T, filterNonemptyBlocks.filterNonemptyCont],
            fun k hki _ => by simp [T, hki]⟩
    | a :: b :: rest =>
      constructor
      · cases a with
        | false =>
          let T := update S (.inl .input) (b :: rest)
          have r1 : Run prog 1 ⟨some (.inr 8), v, S⟩ ⟨some (.inr 8), false, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, hr, T]
          obtain ⟨w, S', r2, hi, h1, hrest⟩ :=
            (ih (b :: rest).length (by simp only [List.length_cons] at hrlen ⊢; omega)
              (b :: rest) rfl false T (by simp [T])).1
          refine ⟨w, S', (r1.trans r2).of_eq (by simp; omega), hi, ?_, ?_⟩
          · simpa [T, filterNonemptyBlocks] using h1
          · intro k hki hk1; rw [hrest k hki hk1]; simp [T, hki]
        | true =>
          let T1 := update S (.inl .input) (b :: rest)
          let T2 := update (update (update T1 (.inl .input) rest) (.inr 1) (true :: T1 (.inr 1)))
            (.inr 1) (b :: true :: T1 (.inr 1))
          have r1 : Run prog 1 ⟨some (.inr 8), v, S⟩ ⟨some (.inr 9), true, T1⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, hr, T1]
          have r2 : Run prog 1 ⟨some (.inr 9), true, T1⟩ ⟨some (.inr 10), b, T2⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, T1, T2]
          obtain ⟨w, S', r3, hi, h1, hrest⟩ :=
            (ih rest.length (by simp at hrlen; omega) rest rfl b T2 (by simp [T2])).2
          refine ⟨w, S', ((r1.trans r2).trans r3).of_eq (by simp; omega), hi, ?_, ?_⟩
          · simpa [T1, T2, filterNonemptyBlocks, List.reverse_cons, List.append_assoc] using h1
          · intro k hki hk1; rw [hrest k hki hk1]; simp [T1, T2, hki, hk1]
      · cases a with
        | false =>
          let T := update (update S (.inl .input) (b :: rest)) (.inr 1) (false :: S (.inr 1))
          have r1 : Run prog 1 ⟨some (.inr 10), v, S⟩ ⟨some (.inr 8), false, T⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, hr, T]
          obtain ⟨w, S', r2, hi, h1, hrest⟩ :=
            (ih (b :: rest).length (by simp only [List.length_cons] at hrlen ⊢; omega)
              (b :: rest) rfl false T (by simp [T])).1
          refine ⟨w, S', (r1.trans r2).of_eq (by simp; omega), hi, ?_, ?_⟩
          · simpa [T, filterNonemptyBlocks.filterNonemptyCont, List.reverse_cons,
              List.append_assoc] using h1
          · intro k hki hk1; rw [hrest k hki hk1]; simp [T, hki, hk1]
        | true =>
          let T1 := update S (.inl .input) (b :: rest)
          let T2 := update (update (update T1 (.inl .input) rest) (.inr 1) (true :: T1 (.inr 1)))
            (.inr 1) (b :: true :: T1 (.inr 1))
          have r1 : Run prog 1 ⟨some (.inr 10), v, S⟩ ⟨some (.inr 11), true, T1⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, hr, T1]
          have r2 : Run prog 1 ⟨some (.inr 11), true, T1⟩ ⟨some (.inr 10), b, T2⟩ := by
            apply Run.single; simp [prog, TM2.stepAux, T1, T2]
          obtain ⟨w, S', r3, hi, h1, hrest⟩ :=
            (ih rest.length (by simp at hrlen; omega) rest rfl b T2 (by simp [T2])).2
          refine ⟨w, S', ((r1.trans r2).trans r3).of_eq (by simp; omega), hi, ?_, ?_⟩
          · simpa [T1, T2, filterNonemptyBlocks.filterNonemptyCont, List.reverse_cons,
              List.append_assoc] using h1
          · intro k hki hk1; rw [hrest k hki hk1]; simp [T1, T2, hki, hk1]

private lemma length_incBits (p : List Bool) : (incBits p).length ≤ p.length + 1 := by
  induction p with
  | nil => simp [incBits]
  | cons b p ih =>
    cases b with
    | false => simp [incBits]
    | true => simp [incBits]; omega

private lemma length_filterNonemptyBlocks (r : List Bool) :
    (filterNonemptyBlocks r).length ≤ r.length ∧
    (filterNonemptyBlocks.filterNonemptyCont r).length ≤ r.length := by
  have haux : ∀ (n : ℕ) (r : List Bool), r.length = n →
      (filterNonemptyBlocks r).length ≤ r.length ∧
      (filterNonemptyBlocks.filterNonemptyCont r).length ≤ r.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hrlen
      match r with
      | [] => simp [filterNonemptyBlocks, filterNonemptyBlocks.filterNonemptyCont]
      | [a] => cases a <;> simp [filterNonemptyBlocks, filterNonemptyBlocks.filterNonemptyCont]
      | a :: b :: rest =>
        cases a with
        | false =>
          have h1 := (ih (b :: rest).length (by simp only [List.length_cons] at hrlen ⊢; omega)
            (b :: rest) rfl).1
          simp only [filterNonemptyBlocks, filterNonemptyBlocks.filterNonemptyCont,
            List.length_cons] at h1 ⊢
          omega
        | true =>
          have h2 := (ih rest.length (by simp only [List.length_cons] at hrlen ⊢; omega)
            rest rfl).2
          simp only [filterNonemptyBlocks, filterNonemptyBlocks.filterNonemptyCont,
            List.length_cons] at h2 ⊢
          omega
  exact haux r.length r rfl

private theorem run_valid (S : K → List Bool) (p r : List Bool) (v : Bool)
    (hp : S (.inl .left) = p) (hr : S (.inl .input) = r)
    (h0 : S (.inr 0) = []) (h1 : S (.inr 1) = [])
    (h2 : S (.inr 2) = []) (h3 : S (.inr 3) = []) :
    ∃ w T, RunLe prog (40 * (p.length + r.length) + 80) ⟨some (.inr 1), v, S⟩
      ⟨some (.inr 21), w, T⟩ ∧
      T (.inr 0) =
        delimit (delimit (incBits p) ++ delimit (incBits p) ++ filterNonemptyBlocks r) ++
          (true :: p) := by
  -- 1: split `left` (`p`) into `s1` and `s2`
  obtain ⟨S1, r1, hl1, hs1_1, hs2_1, hf1⟩ := splitB_run
    (M := prog) (self := .inr 1) (next := .inr 2)
    (a := .inl .left) (b := .inr 1) (c := .inr 2) (d := some) (gb := id) (gc := id)
    rfl (by decide) (by decide) (by decide) id (fun _ => rfl) p [] v S rfl (by simpa using hp)
  have h1_s1 : S1 (.inr 1) = p.reverse := by simpa [h1] using hs1_1
  have h1_s2 : S1 (.inr 2) = p.reverse := by simpa [h2] using hs2_1
  have h1_s0 : S1 (.inr 0) = [] := by rw [hf1 _ (by decide) (by decide) (by decide), h0]
  have h1_s3 : S1 (.inr 3) = [] := by rw [hf1 _ (by decide) (by decide) (by decide), h3]
  have h1_in : S1 (.inl .input) = r := by rw [hf1 _ (by decide) (by decide) (by decide), hr]
  -- 2: move `s1` (`p.reverse`) to `s0` (`p`)
  obtain ⟨v2, S2, r2, hs1_2, hs0_2, hf2⟩ := moveB_run
    (M := prog) (self := .inr 2) (next := .inr 3)
    (a := .inr 1) (b := .inr 0) (d := some) (g := id)
    rfl (by decide) p.reverse p.reverse [] false S1
    (by simpa using h1_s1) (by simp [IsBitBlock]) rfl
  have h2_s0 : S2 (.inr 0) = p := by simpa [h1_s0] using hs0_2
  have h2_s2 : S2 (.inr 2) = p.reverse := by rw [hf2 _ (by decide) (by decide), h1_s2]
  have h2_s3 : S2 (.inr 3) = [] := by rw [hf2 _ (by decide) (by decide), h1_s3]
  have h2_l : S2 (.inl .left) = [] := by rw [hf2 _ (by decide) (by decide), hl1]
  have h2_in : S2 (.inl .input) = r := by rw [hf2 _ (by decide) (by decide), h1_in]
  -- 3: push `true` onto `s0`
  let S3 := update S2 (.inr 0) (true :: S2 (.inr 0))
  have r3 : Run prog 1 ⟨some (.inr 3), v2, S2⟩ ⟨some (.inr 4), v2, S3⟩ := by
    apply Run.single; simp [prog, TM2.stepAux, S3]
  have h3_s0 : S3 (.inr 0) = true :: p := by simp [S3, h2_s0]
  have h3_s1 : S3 (.inr 1) = [] := by simp [S3, hs1_2]
  have h3_s2 : S3 (.inr 2) = p.reverse := by simp [S3, h2_s2]
  have h3_s3 : S3 (.inr 3) = [] := by simp [S3, h2_s3]
  have h3_l : S3 (.inl .left) = [] := by simp [S3, h2_l]
  have h3_in : S3 (.inl .input) = r := by simp [S3, h2_in]
  -- 4: move `s2` (`p.reverse`) back to `left` (`p`)
  obtain ⟨v4, S4, r4, hs2_4, hl_4, hf4⟩ := moveB_run
    (M := prog) (self := .inr 4) (next := .inr 5)
    (a := .inr 2) (b := .inl .left) (d := some) (g := id)
    rfl (by decide) p.reverse p.reverse [] v2 S3 (by simpa using h3_s2) (by simp [IsBitBlock]) rfl
  have h4_l : S4 (.inl .left) = p := by simpa [h3_l] using hl_4
  have h4_s0 : S4 (.inr 0) = true :: p := by rw [hf4 _ (by decide) (by decide), h3_s0]
  have h4_s1 : S4 (.inr 1) = [] := by rw [hf4 _ (by decide) (by decide), h3_s1]
  have h4_s3 : S4 (.inr 3) = [] := by rw [hf4 _ (by decide) (by decide), h3_s3]
  have h4_in : S4 (.inl .input) = r := by rw [hf4 _ (by decide) (by decide), h3_in]
  -- 5..6: `incCarry` + `incCopy`: `left` (`p`) → `s1` (`(incBits p).reverse`)
  obtain ⟨v5, S5, r5, hl_5, hs1_5, hf5⟩ := run_incCarry p v4 S4 h4_l
  have h5_s1 : S5 (.inr 1) = (incBits p).reverse := by simpa [h4_s1] using hs1_5
  have h5_s0 : S5 (.inr 0) = true :: p := by rw [hf5 _ (by decide) (by decide), h4_s0]
  have h5_s2 : S5 (.inr 2) = [] := by rw [hf5 _ (by decide) (by decide), hs2_4]
  have h5_s3 : S5 (.inr 3) = [] := by rw [hf5 _ (by decide) (by decide), h4_s3]
  have h5_in : S5 (.inl .input) = r := by rw [hf5 _ (by decide) (by decide), h4_in]
  -- 7: split `s1` (`(incBits p).reverse`) into `s2` and `s3` (both `incBits p`)
  obtain ⟨S7, r7, hs1_7, hs2_7, hs3_7, hf7⟩ := splitB_run
    (M := prog) (self := .inr 7) (next := .inr 8)
    (a := .inr 1) (b := .inr 2) (c := .inr 3) (d := some) (gb := id) (gc := id)
    rfl (by decide) (by decide) (by decide) id (fun _ => rfl) (incBits p).reverse [] v5 S5 rfl
    (by simpa using h5_s1)
  have h7_s2 : S7 (.inr 2) = incBits p := by simpa [h5_s2] using hs2_7
  have h7_s3 : S7 (.inr 3) = incBits p := by simpa [h5_s3] using hs3_7
  have h7_s0 : S7 (.inr 0) = true :: p := by rw [hf7 _ (by decide) (by decide) (by decide), h5_s0]
  have h7_l : S7 (.inl .left) = [] := by rw [hf7 _ (by decide) (by decide) (by decide), hl_5]
  have h7_in : S7 (.inl .input) = r := by rw [hf7 _ (by decide) (by decide) (by decide), h5_in]
  -- 8..11: filter `input` (`r`) onto `s1` (`(filterNonemptyBlocks r).reverse`)
  obtain ⟨v8, S8, r8, _, hs1_8, hf8⟩ := (run_filter_aux r.length r rfl false S7 h7_in).1
  have h8_s1 : S8 (.inr 1) = (filterNonemptyBlocks r).reverse := by simpa [hs1_7] using hs1_8
  have h8_s0 : S8 (.inr 0) = true :: p := by rw [hf8 _ (by decide) (by decide), h7_s0]
  have h8_s2 : S8 (.inr 2) = incBits p := by rw [hf8 _ (by decide) (by decide), h7_s2]
  have h8_s3 : S8 (.inr 3) = incBits p := by rw [hf8 _ (by decide) (by decide), h7_s3]
  have h8_l : S8 (.inl .left) = [] := by rw [hf8 _ (by decide) (by decide), h7_l]
  -- 12: move `s1` to `left` (`filterNonemptyBlocks r`)
  obtain ⟨v12, S12, r12, hs1_12, hl_12, hf12⟩ := moveB_run
    (M := prog) (self := .inr 12) (next := .inr 13)
    (a := .inr 1) (b := .inl .left) (d := some) (g := id)
    rfl (by decide) (filterNonemptyBlocks r).reverse (filterNonemptyBlocks r).reverse [] v8 S8
    (by simpa using h8_s1) (by simp [IsBitBlock]) rfl
  have h12_l : S12 (.inl .left) = filterNonemptyBlocks r := by simpa [h8_l] using hl_12
  have h12_s0 : S12 (.inr 0) = true :: p := by rw [hf12 _ (by decide) (by decide), h8_s0]
  have h12_s2 : S12 (.inr 2) = incBits p := by rw [hf12 _ (by decide) (by decide), h8_s2]
  have h12_s3 : S12 (.inr 3) = incBits p := by rw [hf12 _ (by decide) (by decide), h8_s3]
  -- 13..14: frame `s2` (`incBits p`) via `s1` onto `left`
  obtain ⟨S13, r13, _, hs1_13, hf13⟩ := emitFrame_run
    (M := prog) (self := .inr 13) (next := .inr 14)
    (a := .inr 2) (b := .inr 1) (d := some) (g := id)
    rfl (by decide) id (fun _ => rfl) (incBits p) [] v12 S12 rfl (by simpa using h12_s2)
  have h13_s1 : S13 (.inr 1) = (delimit (incBits p)).reverse := by simpa [hs1_12] using hs1_13
  have h13_l : S13 (.inl .left) = filterNonemptyBlocks r := by
    rw [hf13 _ (by decide) (by decide), h12_l]
  have h13_s0 : S13 (.inr 0) = true :: p := by rw [hf13 _ (by decide) (by decide), h12_s0]
  have h13_s3 : S13 (.inr 3) = incBits p := by rw [hf13 _ (by decide) (by decide), h12_s3]
  obtain ⟨v14, S14, r14, hs1_14, hl_14, hf14⟩ := moveB_run
    (M := prog) (self := .inr 14) (next := .inr 15)
    (a := .inr 1) (b := .inl .left) (d := some) (g := id)
    rfl (by decide) (delimit (incBits p)).reverse (delimit (incBits p)).reverse [] false S13
    (by simpa using h13_s1) (by simp [IsBitBlock]) rfl
  have h14_l : S14 (.inl .left) = delimit (incBits p) ++ filterNonemptyBlocks r := by
    simpa [h13_l] using hl_14
  have h14_s0 : S14 (.inr 0) = true :: p := by rw [hf14 _ (by decide) (by decide), h13_s0]
  have h14_s3 : S14 (.inr 3) = incBits p := by rw [hf14 _ (by decide) (by decide), h13_s3]
  -- 15..16: frame `s3` (`incBits p`) via `s1` onto `left`
  obtain ⟨S15, r15, _, hs1_15, hf15⟩ := emitFrame_run
    (M := prog) (self := .inr 15) (next := .inr 16)
    (a := .inr 3) (b := .inr 1) (d := some) (g := id)
    rfl (by decide) id (fun _ => rfl) (incBits p) [] v14 S14 rfl (by simpa using h14_s3)
  have h15_s1 : S15 (.inr 1) = (delimit (incBits p)).reverse := by simpa [hs1_14] using hs1_15
  have h15_l : S15 (.inl .left) = delimit (incBits p) ++ filterNonemptyBlocks r := by
    rw [hf15 _ (by decide) (by decide), h14_l]
  have h15_s0 : S15 (.inr 0) = true :: p := by rw [hf15 _ (by decide) (by decide), h14_s0]
  obtain ⟨v16, S16, r16, hs1_16, hl_16, hf16⟩ := moveB_run
    (M := prog) (self := .inr 16) (next := .inr 17)
    (a := .inr 1) (b := .inl .left) (d := some) (g := id)
    rfl (by decide) (delimit (incBits p)).reverse (delimit (incBits p)).reverse [] false S15
    (by simpa using h15_s1) (by simp [IsBitBlock]) rfl
  let inner := delimit (incBits p) ++ delimit (incBits p) ++ filterNonemptyBlocks r
  have h16_l : S16 (.inl .left) = inner := by
    simpa [inner, h15_l, List.append_assoc] using hl_16
  have h16_s0 : S16 (.inr 0) = true :: p := by rw [hf16 _ (by decide) (by decide), h15_s0]
  -- 17..18: frame `left` (`inner`) via `s1` onto `s0` (`true :: p`)
  obtain ⟨S17, r17, _, hs1_17, hf17⟩ := emitFrame_run
    (M := prog) (self := .inr 17) (next := .inr 18)
    (a := .inl .left) (b := .inr 1) (d := some) (g := id)
    rfl (by decide) id (fun _ => rfl) inner [] v16 S16 rfl (by simpa using h16_l)
  have h17_s1 : S17 (.inr 1) = (delimit inner).reverse := by simpa [hs1_16] using hs1_17
  have h17_s0 : S17 (.inr 0) = true :: p := by rw [hf17 _ (by decide) (by decide), h16_s0]
  obtain ⟨v18, S18, r18, _, hs0_18, _⟩ := moveB_run
    (M := prog) (self := .inr 18) (next := .inr 21)
    (a := .inr 1) (b := .inr 0) (d := some) (g := id)
    rfl (by decide) (delimit inner).reverse (delimit inner).reverse [] false S17
    (by simpa using h17_s1) (by simp [IsBitBlock]) rfl
  have hall := ((((((((((((r1.trans r2).trans r3).trans r4).trans r5).trans r7).trans r8).trans
    r12).trans r13).trans r14).trans r15).trans r16).trans r17).trans r18
  refine ⟨v18, S18, hall.le ?_, ?_⟩
  · have hinc : (incBits p).length ≤ p.length + 1 := length_incBits p
    have hfilt : (filterNonemptyBlocks r).length ≤ r.length := (length_filterNonemptyBlocks r).1
    simp only [inner, List.length_reverse, List.length_append, length_delimit]
    omega
  · simpa [h17_s0, inner] using hs0_18

private theorem run (x : List Bool) :
    ∃ v S, RunLe prog (45 * (x.length + 1) + 80)
      ⟨some (.inl .read), false, update (fun _ => []) (.inl .input) x⟩
      ⟨some (.inr 21), v, S⟩ ∧ S (.inr 0) = prepRaw x := by
  let S₀ : K → List Bool := update (fun _ => []) (.inl .input) x
  have h₀ : Agree emb (PairSplit.st x [] []) S₀ := by
    intro k; cases k <;> simp [emb, S₀, PairSplit.st]
  obtain ⟨v, S, h, hf, ha⟩ := PairSplit.run_embedded emb redirect embeds x false S₀ h₀
  have h0 : S (.inr 0) = [] := by simpa [S₀] using hf (.inr 0) (by simp [emb])
  have h1 : S (.inr 1) = [] := by simpa [S₀] using hf (.inr 1) (by simp [emb])
  have h2 : S (.inr 2) = [] := by simpa [S₀] using hf (.inr 2) (by simp [emb])
  have h3 : S (.inr 3) = [] := by simpa [S₀] using hf (.inr 3) (by simp [emb])
  cases hd : undelimit x with
  | none =>
    simp only [hd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, redirect] at h
    have hemit : Run prog 1 ⟨some (.inr 20), v, S⟩
        ⟨some (.inr 21), v, update S (.inr 0) (badBits ++ S (.inr 0))⟩ :=
      emitR_run (M := prog) (self := .inr 20) (next := .inr 21) (k := .inr 0) (ys := badBits)
        rfl v S
    refine ⟨v, update S (.inr 0) (badBits ++ S (.inr 0)),
      (h.trans (hemit.le le_rfl)).mono (by omega), ?_⟩
    simp [prepRaw, hd, h0]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    simp only [hd, Option.isSome_some, ↓reduceIte, redirect] at h
    have hp : S (.inl .left) = p := by simpa [emb, PairSplit.st] using ha p r hd .left
    have hr : S (.inl .input) = r := by simpa [emb, PairSplit.st] using ha p r hd .input
    let reject := r.isEmpty && !p.isEmpty
    let v₁ := if r.isEmpty then !p.isEmpty else false
    have hcheck : Run prog 1 ⟨some (.inr 0), v, S⟩
        ⟨some (.inr (if reject then 20 else 1)), v₁, S⟩ := by
      apply Run.single
      cases p <;> cases r <;> simp [prog, TM2.stepAux, hp, hr, reject, v₁]
    cases he : reject with
    | true =>
      rw [he] at hcheck
      have hemit : Run prog 1 ⟨some (.inr 20), v₁, S⟩
          ⟨some (.inr 21), v₁, update S (.inr 0) (badBits ++ S (.inr 0))⟩ :=
        emitR_run (M := prog) (self := .inr 20) (next := .inr 21) (k := .inr 0) (ys := badBits)
          rfl v₁ S
      refine ⟨v₁, update S (.inr 0) (badBits ++ S (.inr 0)),
        ((h.trans (hcheck.le le_rfl)).trans (hemit.le le_rfl)).mono (by omega), ?_⟩
      rw [prepRaw, hd]
      change update S (.inr 0) (badBits ++ S (.inr 0)) (.inr 0) = if reject then _ else _
      rw [he]
      simp [h0]
    | false =>
      rw [he] at hcheck
      obtain ⟨w, T, hn, hout⟩ := run_valid S p r v₁ hp hr h0 h1 h2 h3
      refine ⟨w, T, ((h.trans (hcheck.le le_rfl)).trans hn).mono ?_, ?_⟩
      · have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hd
        rw [hx, List.length_append, length_delimit]
        omega
      · rw [prepRaw, hd]
        change T (.inr 0) = if reject then _ else _
        rw [he]
        exact hout

private noncomputable def comp : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

private theorem isPolyTime_prep : IsPolyTime prep := by
  let Mraw : TM2ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) prepRaw :=
    Host.reduction (c := comp) (cX := .inl .input) (cO := .inr 0) (gX := id)
      (start := .inl .read) (done := .inr 21) (Equiv.refl Bool) prepRaw
      (Polynomial.C 45 * (Polynomial.X + 1) + 80) rfl (fun x => by
        obtain ⟨v, S, h, hout⟩ := run x
        refine ⟨v, S, ?_, ?_⟩
        · dsimp only [comp]
          rw [List.map_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          have h80 : (80 : Polynomial ℕ).eval x.length = 80 := by simp
          rwa [h80]
        · change S (.inr 0) = (prepRaw x).map id
          rwa [List.map_id])
  obtain ⟨Mred⟩ := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  obtain ⟨Mdec⟩ :=
    tm2ComputableInPolyTime_comp Mred Cslib.Complexity.DenseSAT.DecodeBits.computable
  obtain ⟨Mcomp⟩ := tm2ComputableInPolyTime_comp Mdec Mraw
  refine ⟨{
    tm := Mcomp.tm
    inputAlphabet := Mcomp.inputAlphabet
    outputAlphabet := Mcomp.outputAlphabet
    time := Mcomp.time
    outputsFun := fun x => by
      have h := Mcomp.outputsFun x
      have heq : prepRaw (Partition.reduceToSubsetSum x) = bitEncode (prep x) :=
        prepRaw_reduceToSubsetSum x
      change Turing.TM2OutputsInTime Mcomp.tm
        (List.map Mcomp.inputAlphabet.invFun (bitEncode x))
        (some (List.map Mcomp.outputAlphabet.invFun (bitEncode (prep x))))
        (Polynomial.eval (bitEncode x).length Mcomp.time)
      rw [← heq]
      exact h
  }⟩

end PrepMachine

/-! ### Section 5: Main theorem -/

private lemma badInstance_bounds :
    0 < PrepMachine.badInstance.2 ∧
      ∀ size ∈ PrepMachine.badInstance.1, 0 < size ∧ size ≤ PrepMachine.badInstance.2 := by
  refine ⟨by decide, fun size hsize => ?_⟩
  simp only [PrepMachine.badInstance, List.mem_cons, List.not_mem_nil, or_false] at hsize
  rcases hsize with rfl | rfl | rfl <;> decide

private lemma badInstance_min_bins (bins : List (List ℕ))
    (hperm : bins.flatten.Perm [1, 1, 1]) (hcap : ∀ bin ∈ bins, bin.sum ≤ 1) :
    3 ≤ bins.length := by
  have hsum_le : ∀ (bs : List (List ℕ)), (∀ b ∈ bs, b.sum ≤ 1) →
      bs.flatten.sum ≤ bs.length := by
    intro bs
    induction bs with
    | nil => intro _; simp
    | cons b bs ih =>
      intro h
      simp only [List.flatten_cons, List.sum_append, List.length_cons]
      have hb : b.sum ≤ 1 := h b (by simp)
      have hbs : bs.flatten.sum ≤ bs.length := ih (fun c hc => h c (by simp [hc]))
      omega
  have htot : bins.flatten.sum = 3 := by
    rw [hperm.sum_eq]
    rfl
  have hle := hsum_le bins hcap
  omega

private lemma checkLen_pack_prep_eq_partitionDec
    (ρ : ℝ) (hρ : ρ < 3 / 2)
    (pack : List ℕ × ℕ → List (List ℕ))
    (hpacking : ∀ (items : List ℕ) (capacity : ℕ),
      0 < capacity → (∀ size ∈ items, 0 < size ∧ size ≤ capacity) →
      let bins := pack (items, capacity)
      bins.flatten.Perm items ∧ ∀ bin ∈ bins, bin.sum ≤ capacity)
    (happrox : ∀ (items : List ℕ) (capacity : ℕ),
      0 < capacity → (∀ size ∈ items, 0 < size ∧ size ≤ capacity) →
      ∀ K : ℕ, BinPackingFeasible (items, capacity, K) →
        ((pack (items, capacity)).length : ℝ) ≤ ρ * (K : ℝ))
    (x : List Bool) :
    CheckLenMachine.checkLen (pack (PrepMachine.prep x)) = Partition.partitionDec x := by
  classical
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Partition.partitionDec, hd, PrepMachine.prep, CheckLenMachine.checkLen]
    have ⟨hpos, hsz⟩ := badInstance_bounds
    have ⟨hperm, hcap⟩ := hpacking [1, 1, 1] 1 hpos hsz
    have hge3 : 3 ≤ (pack ([1, 1, 1], 1)).length := badInstance_min_bins _ hperm hcap
    have hnot : ¬ ((pack ([1, 1, 1], 1)).length ≤ 2) := by omega
    simp [PrepMachine.badInstance, hnot]
  | some as =>
    simp only [Partition.partitionDec, hd, PrepMachine.prep, CheckLenMachine.checkLen]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← padded_two_bins_iff as]
    have ⟨hpos, hsz⟩ := paddedItems_bounds as
    have ⟨hperm, hcap⟩ := hpacking (paddedItems as) (2 * as.sum + 1) hpos hsz
    constructor
    · intro hle2
      let bins := pack (paddedItems as, 2 * as.sum + 1)
      have hemp : (List.replicate (2 - bins.length) ([] : List ℕ)).flatten = [] := by
        generalize 2 - bins.length = m
        induction m with
        | zero => rfl
        | succ m ih => simp [List.replicate_succ, ih]
      refine ⟨bins ++ List.replicate (2 - bins.length) [], ?_, by simpa [hemp] using hperm, ?_⟩
      · simp only [List.length_append, List.length_replicate, bins]; omega
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hcap b hb
        · rw [List.eq_of_mem_replicate hb]; simp
    · intro hfeas
      have hbd : ((pack (paddedItems as, 2 * as.sum + 1)).length : ℝ) ≤ ρ * (2 : ℕ) :=
        happrox (paddedItems as) (2 * as.sum + 1) hpos hsz 2 hfeas
      have hlt3 : ((pack (paddedItems as, 2 * as.sum + 1)).length : ℝ) < 3 := by
        push_cast at hbd
        linarith
      have hnat : (pack (paddedItems as, 2 * as.sum + 1)).length < 3 := by exact_mod_cast hlt3
      omega

/-- **An absolute bin-packing approximation below 3/2 implies P = NP.** If one fixed
polynomial-time algorithm packs every finite list of positive integer item sizes bounded by
a positive capacity into at most `ρ < 3/2` times the optimal number of bins, then `P = NP`.

The algorithm returns the bins themselves; permutation preserves repeated item occurrences.
Comparing with every feasible `K` expresses the purely multiplicative optimal-value bound,
including for the empty list. Polynomial time uses the canonical binary natural-number,
list and product encodings. Both polynomial time and `P = NP` use the canonical multi-stack
machine model of `MetaMathlibExt.ComplexityTheory`.

Sources: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*,
Cambridge University Press, 2011; R. M. Karp, "Reducibility among Combinatorial Problems",
in *Complexity of Computer Computations*, Plenum, 1972. -/
theorem p_eq_np_of_bin_packing_approximation_lt_three_halves
    (ρ : ℝ) (hρ : ρ < 3 / 2)
    (pack : List ℕ × ℕ → List (List ℕ)) (hpoly : IsPolyTime pack)
    (hpacking : ∀ (items : List ℕ) (capacity : ℕ),
      0 < capacity → (∀ size ∈ items, 0 < size ∧ size ≤ capacity) →
      let bins := pack (items, capacity)
      bins.flatten.Perm items ∧ ∀ bin ∈ bins, bin.sum ≤ capacity)
    (happrox : ∀ (items : List ℕ) (capacity : ℕ),
      0 < capacity → (∀ size ∈ items, 0 < size ∧ size ≤ capacity) →
      ∀ K : ℕ, BinPackingFeasible (items, capacity, K) →
        ((pack (items, capacity)).length : ℝ) ≤ ρ * (K : ℝ)) :
    P = NP := by
  have hcomp : IsPolyTime (CheckLenMachine.checkLen ∘ pack ∘ PrepMachine.prep) :=
    PrepMachine.isPolyTime_prep.comp (hpoly.comp CheckLenMachine.isPolyTime_checkLen)
  have heq : (CheckLenMachine.checkLen ∘ pack ∘ PrepMachine.prep) = Partition.partitionDec := by
    funext x
    exact checkLen_pack_prep_eq_partitionDec ρ hρ pack hpacking happrox x
  have hpartP : Partition.partitionDec ∈ P := by
    rw [← heq]
    exact hcomp
  exact Set.Subset.antisymm Cslib.Complexity.P_subset_NP
    (Cslib.Complexity.NPHard.NP_subset_P Partition.partition_npComplete.2 hpartP)

end Cslib.BinPackingApproximationWanted
