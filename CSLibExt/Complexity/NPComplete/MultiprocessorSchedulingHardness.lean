/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultiprocessorScheduling
import CSLibExt.Computability.Complexity.Karp.BinPacking
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.PartitionDouble
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.PartitionReductions
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# PARTITION reduces to MULTIPROCESSOR SCHEDULING

This module proves `partitionDec_polyManyOneRed_multiprocessorScheduling`: a polynomial-time
many-one reduction from PARTITION to MULTIPROCESSOR SCHEDULING.

Numbers `a₁, …, aₙ` with sum `s` go to the tasks of lengths `4 aᵢ` for the nonzero `aᵢ`, two
tasks of length `1`, two processors and the deadline `2 s + 1`. Every length is positive and the
total length `4 s + 2` is twice the deadline, so in a schedule, which packs the tasks into two
bins of capacity `2 s + 1` (`feasible_iff_binPackingFeasible`), each bin holds tasks of total
length exactly `2 s + 1`. The other lengths are divisible by `4` and this total is odd, so each bin
holds exactly one short task, and its other tasks are `4 aᵢ` for numbers of total `s / 2`.
Conversely, the two halves of a partition, each with one short task, fill the two bins.

On bit strings the map runs the reduction `Partition.reduceToSubsetSum`, which writes the
block of `s` and the blocks of the numbers `2 aᵢ`. It doubles every number once more
(`Partition.DoubleStream.transform`), drops the empty blocks, those of the zeros, and adds the
blocks of the two short tasks; the processors are `2`, and the bits of the deadline are those of
`s` after a low `1`. An input that does not decode gets a final `true` in its field of lengths
(`listRejectSuffix`), which then does not decode either.

Source: derived here, for MULTIPROCESSOR SCHEDULING, problem [SS8] of M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979) (not read).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling

open MetaMathlibExt.Complexity.NPComplete.BinPacking (BinPackingFeasible)

/-! ### Two bins of capacity `2 s + 1` -/

-- The sum of a list is the sum of its entries other than `a`, plus `a` once per occurrence.
private theorem sum_eq_sum_filter_ne_add (a : ℕ) (b : List ℕ) :
    b.sum = (b.filter (· ≠ a)).sum + b.count a * a := by
  induction b with
  | nil => simp
  | cons x b ih =>
    by_cases hx : x = a
    · subst hx
      simp [ih]
      ring
    · simp [hx, ih]
      ring

-- Tasks of lengths `4 aᵢ`, for the nonzero `aᵢ`, and two tasks of length `1` fit into two bins
-- of capacity `2 s + 1`, where `s` is the sum of the `aᵢ`, exactly when some of the `aᵢ` sum to
-- half of `s`.
private theorem binPackingFeasible_iff (as : List ℕ) :
    BinPackingFeasible ((as.filter (· ≠ 0)).map (· * 2 * 2) ++ [1, 1], 2 * as.sum + 1, 2) ↔
      Partition.PartitionFeasible as := by
  set M := as.filter (· ≠ 0) with hM
  have hMsum : M.sum = as.sum := by
    have h := sum_eq_sum_filter_ne_add 0 as
    rw [mul_zero, add_zero] at h
    exact h.symm
  have hM4 : (M.map (· * 2 * 2)).sum = M.sum * 4 := by
    rw [List.sum_map_mul_right, List.sum_map_mul_right]
    simp
    ring
  have hne : ∀ y ∈ M.map (· * 2 * 2), y ≠ 1 := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    have ha0 : a ≠ 0 := by simpa [hM] using (List.mem_filter.mp ha).2
    omega
  constructor
  · rintro ⟨bins, hlen, hperm, hcap⟩
    obtain ⟨b, c, rfl⟩ : ∃ b c, bins = [b, c] := by
      match bins with
      | [b, c] => exact ⟨b, c, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hperm
    have hb := hcap b (by simp)
    have hc := hcap c (by simp)
    dsimp only at hb hc
    have htotal := hperm.sum_eq
    rw [List.sum_append, List.sum_append, hM4, hMsum] at htotal
    simp only [List.sum_cons, List.sum_nil] at htotal
    -- `b` is part of the tasks
    have hsub : b.Subperm (M.map (· * 2 * 2) ++ [1, 1]) :=
      (List.sublist_append_left b c).subperm.trans hperm.subperm
    -- its tasks other than the short ones are `4 aᵢ` for some of the nonzero `aᵢ`
    have hfilter : (M.map (· * 2 * 2) ++ [1, 1]).filter (· ≠ 1) = M.map (· * 2 * 2) := by
      rw [List.filter_append, List.filter_eq_self.mpr (fun y hy => by simpa using hne y hy)]
      simp
    obtain ⟨l, hl, hlsub⟩ := hsub.filter (· ≠ 1)
    rw [hfilter] at hlsub
    obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.mp hlsub
    -- and it holds at most two short tasks
    have hcount : b.count 1 ≤ 2 := by
      have h := hsub.count_le 1
      rw [List.count_append, List.count_eq_zero.mpr (fun h1 => hne 1 h1 rfl)] at h
      simpa using h
    have hbsum := sum_eq_sum_filter_ne_add 1 b
    rw [← hl.sum_eq, List.sum_map_mul_right, List.sum_map_mul_right] at hbsum
    simp only [List.map_id'] at hbsum
    refine ⟨t, ht.trans List.filter_sublist, ?_⟩
    omega
  · rintro ⟨t, ht, hsum⟩
    set t' := t.filter (· ≠ 0) with ht'
    have ht'sum : t'.sum = t.sum := by
      have h := sum_eq_sum_filter_ne_add 0 t
      rw [mul_zero, add_zero] at h
      exact h.symm
    obtain ⟨r, hr⟩ : ∃ r, M.Perm (t' ++ r) := (ht.filter (· ≠ 0)).exists_perm_append
    have hrsum := hr.sum_eq
    rw [List.sum_append, hMsum, ht'sum] at hrsum
    have hmap := hr.map (· * 2 * 2)
    rw [List.map_append] at hmap
    refine ⟨[t'.map (· * 2 * 2) ++ [1], r.map (· * 2 * 2) ++ [1]], rfl, ?_, ?_⟩
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      refine List.perm_iff_count.mpr fun a => ?_
      have hc := (List.perm_iff_count.mp hmap) a
      simp only [List.count_append] at hc ⊢
      rw [hc]
      simp only [List.count_cons, List.count_nil]
      omega
    · intro bin hbin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbin
      rcases hbin with rfl | rfl <;>
        simp only [List.sum_append, List.sum_map_mul_right, List.sum_cons, List.sum_nil,
          List.map_id'] <;> omega

/-! ### The bit-level map -/

open MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open EqualCardinalityPartition (decode_append_true)

-- Copy the nonempty frames of a sequence of frames and drop the empty ones.
private def dropEmpty : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun o => if o.isSome then [false] else [])

-- On the blocks of numbers, `dropEmpty` drops the blocks of the zeros.
private theorem dropEmpty_nums (ns : List ℕ) :
    dropEmpty (ns.flatMap fun n => delimit (encodeNat n)) =
      (ns.filter (· ≠ 0)).flatMap fun n => delimit (encodeNat n) := by
  induction ns with
  | nil => simp [dropEmpty]
  | cons n ns ih =>
    rw [List.flatMap_cons, dropEmpty, blocks_frame, ← dropEmpty, ih]
    by_cases hn : n = 0
    · subst hn
      have h0 : encodeNat 0 = [] := rfl
      simp [h0]
    · have hne : encodeNat n ≠ [] := by
        intro h
        have := decode_encodeNat n
        rw [h] at this
        exact hn this.symm
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
        (List.getLast?_isSome.mpr hne)
      simp [hn, hd, Cslib.Complexity.DenseSAT.Converter.delimit_eq]

-- The PARTITION instance as tasks: the lengths `4 aᵢ` for the nonzero `aᵢ` and two `1`s, two
-- processors, and the deadline `2 s + 1`, whose bits are those of `s` after a low `1`. An input
-- that does not decode gets a final `true` in the field of lengths.
private def reduce (x : List Bool) : List Bool :=
  delimit (dropEmpty (Partition.DoubleStream.transform .start
      (field false true (Partition.reduceToSubsetSum x))) ++
      (delimit [true] ++ delimit [true] ++ listRejectSuffix x)) ++
    (delimit (encodeNat 2) ++ ([true] ++ field true false (Partition.reduceToSubsetSum x)))

private theorem isPolyTime_reduce : IsPolyTime reduce := by
  have hr := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have hitems : IsPolyTime fun x => dropEmpty (Partition.DoubleStream.transform .start
      (field false true (Partition.reduceToSubsetSum x))) :=
    ((hr.comp (polyField false true)).comp Partition.DoubleStream.isPolyTime_transform).comp
      (polyBlocks _ _ _)
  have hlen := polyAppend hitems (polyAppend (KeyTheorems.PHCollapse.polyConst
    (delimit [true] ++ delimit [true])) polyListRejectSuffix)
  exact polyAppend (hlen.comp polyDelimit) (polyAppend
    (KeyTheorems.PHCollapse.polyConst (delimit (encodeNat 2)))
    (polyAppend (KeyTheorems.PHCollapse.polyConst [true]) (hr.comp (polyField true false))))

private theorem partitionDec_eq (x : List Bool) :
    Partition.partitionDec x = multiprocessorSchedulingDec (reduce x) := by
  classical
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    -- the field of lengths ends in `true`, so the output does not decode
    have hb : undelimitBlocks x = none := by
      rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hd
      exact Option.map_eq_none_iff.mp hd
    rw [Partition.partitionDec, hd, reduce, listRejectSuffix, hb]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    delta multiprocessorSchedulingDec
    rw [bitDecode_triple, ← List.append_assoc, decode_append_true]
    rfl
  | some as =>
    have hb : (undelimitBlocks x).isSome := by
      rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hd
      cases h : undelimitBlocks x with
      | none => rw [h] at hd; simp at hd
      | some _ => rfl
    have hy : Partition.reduceToSubsetSum x =
        delimit (encodeNat as.sum) ++ (as.map (· * 2)).flatMap fun n => delimit (encodeNat n) := by
      rw [Partition.reduceToSubsetSum, hd]
      rfl
    have hD : encodeNat (2 * as.sum + 1) = true :: encodeNat as.sum := by
      rw [TM2Recursive.encodeNat_eq_cons (by omega)]
      congr 2
      · simp
      · omega
    -- the output is the canonical encoding of the instance
    have hout : reduce x = bitEncode (α := MultiprocessorSchedulingInstance)
        ((as.filter (· ≠ 0)).map (· * 2 * 2) ++ [1, 1], 2, 2 * as.sum + 1) := by
      rw [reduce, listRejectSuffix, hy, field_delimit, field_delimit]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
        Partition.DoubleStream.transform_nums, List.map_map, dropEmpty_nums]
      change _ = delimit (bitEncode ((as.filter (· ≠ 0)).map (· * 2 * 2) ++ [1, 1])) ++
        (delimit (bitEncode (2 : ℕ)) ++ bitEncode (2 * as.sum + 1))
      simp only [BinaryNatEncoding.bitEncode_nat, hD, List.singleton_append]
      congr 2
      have hf : (as.map ((· * 2) ∘ (· * 2))).filter (· ≠ 0) =
          (as.filter (· ≠ 0)).map (· * 2 * 2) := by
        rw [List.filter_map]
        congr 1
        exact List.filter_congr fun a _ => by simp [Function.comp_def]
      rw [hf]
      change _ = ((((as.filter (· ≠ 0)).map (· * 2 * 2) ++ [1, 1]).map encodeNat).map
        delimit).flatten
      simp only [List.map_append, List.flatten_append, List.flatMap_def, List.map_map]
      rfl
    have hwf : WellFormed ((as.filter (· ≠ 0)).map (· * 2 * 2) ++ [1, 1], 2, 2 * as.sum + 1) := by
      refine ⟨fun l hl => ?_, by norm_num, Nat.succ_pos _⟩
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      rcases hl with ⟨a, ⟨-, ha⟩, rfl⟩ | rfl | rfl
      · simp at ha
        omega
      all_goals norm_num
    rw [Partition.partitionDec, hd, hout]
    delta multiprocessorSchedulingDec
    rw [bitDecode_bitEncode]
    dsimp only
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, and_iff_right hwf,
      feasible_iff_binPackingFeasible _ _ (by norm_num), binPackingFeasible_iff]

/-- **PARTITION reduces to MULTIPROCESSOR SCHEDULING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS8]; Garey and Johnson (1978);
Lenstra, Rinnooy Kan, and Brucker (1977), Theorem 3(a). -/
public theorem partitionDec_polyManyOneRed_multiprocessorScheduling :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec multiprocessorSchedulingDec :=
  ⟨reduce, isPolyTime_reduce, partitionDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling
