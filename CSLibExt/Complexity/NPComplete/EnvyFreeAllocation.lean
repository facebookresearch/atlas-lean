/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnvyFreeAllocationDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS

This module proves `satDec_polyManyOneRed_envyFreeAllocation`: SAT reduces in polynomial time to
`envyFreeAllocationDec`, the problem of deciding whether some allocation of all goods to the
players is envy-free.

The reduction goes through PARTITION. SAT is in NP (`satDec_mem_NP`), so it reduces to PARTITION
by the hardness half of `partition_npComplete`, which composes reductions proved in
`CSLibExt.Computability.Complexity.Karp`. PARTITION reduces to the problem with two players who
have the same additive utilities: the numbers `a₀, …, a_{m-1}` become the instance with `m` goods
and two utility rows both equal to `(a₀, …, a_{m-1})`. For two such players an allocation is
envy-free exactly when the two bundles have the same value, so an envy-free allocation exists
exactly when the numbers split into two parts of equal sum.

On bit strings, the map writes the number of frames of its input, then the input framed twice.
The count comes from the PARTITION-to-SUBSET-SUM map `reduceToSubsetSum`, applied to one frame
holding `1` per input frame: the target it writes first is the number of frames. On an input
that the canonical list decoder reads as `a₀, …, a_{m-1}` (noncanonical number payloads
included), the output decodes to the instance above. On any other input the utility rows do not
decode, so the output is rejected, as PARTITION rejects the input.

Source: derived here, for Section 3.1.1 of R. J. Lipton, E. Markakis, E. Mossel and A. Saberi,
"On approximately fair allocations of indivisible goods", Proceedings of the 5th ACM Conference
on Electronic Commerce (EC 2004), 125-131, doi:10.1145/988772.988792, as posted by E. Markakis
(the version read), which states that for two players with the same utility functions, deciding
whether an envy-free allocation exists is equivalent to PARTITION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.NPComplete.Partition

/-! ### Two players with the same utilities -/

-- A property of the sum of some sublist is a property of the sum over some set of positions.
private theorem exists_sublist_iff_exists_finset (as : List ℕ) (P : ℕ → Prop) :
    (∃ s : List ℕ, s.Sublist as ∧ P s.sum) ↔
      ∃ S : Finset (Fin as.length), P (∑ g ∈ S, as.get g) := by
  constructor
  · rintro ⟨s, hs, hP⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    refine ⟨Finset.univ.map f.toEmbedding, ?_⟩
    rw [Finset.sum_map]
    convert hP using 1
    simp only [RelEmbedding.coe_toEmbedding, ← hf]
    exact Fin.sum_univ_getElem s
  · rintro ⟨S, hP⟩
    refine ⟨((List.finRange as.length).filter (· ∈ S)).map as.get, ?_, ?_⟩
    · simpa only [List.map_get_finRange] using
        ((List.finRange as.length).filter_sublist (p := (· ∈ S))).map as.get
    · convert hP using 1
      have hl (l : List (Fin as.length)) : ((l.filter (· ∈ S)).map as.get).sum =
          (l.map fun g => if g ∈ S then as.get g else 0).sum := by
        induction l with
        | nil => rfl
        | cons g l ih => by_cases hg : g ∈ S <;> simp [hg, ih]
      rw [hl, ← Fin.sum_univ_def, ← Finset.sum_filter, Finset.filter_univ_mem]

-- Both utility rows are the list of numbers: each player values good `g` at its `g`-th entry.
private theorem utility_eq (as : List ℕ) (p : Fin [as, as].length) (g : Fin as.length) :
    utility ((as.length, [as, as]) : EnvyFreeAllocationInstance) p g = as.get g := by
  obtain ⟨p, hp⟩ := p
  have hrow : [as, as].get ⟨p, hp⟩ = as := by
    match p, hp with
    | 0, _ => rfl
    | 1, _ => rfl
    | p + 2, hp => simp at hp
  change ([as, as].get ⟨p, hp⟩).getD g 0 = as.get g
  rw [hrow, List.getD_eq_getElem _ _ g.2]
  rfl

-- With two players of the same utilities, a bundle's value does not depend on the player.
private theorem bundleUtility_eq (as : List ℕ)
    (A : Fin as.length → Fin [as, as].length) (p q : Fin [as, as].length) :
    bundleUtility ((as.length, [as, as]) : EnvyFreeAllocationInstance) A p q =
      ∑ g ∈ Finset.univ.filter (fun g => A g = q), as.get g := by
  unfold bundleUtility
  exact Finset.sum_congr rfl fun g _ => utility_eq as p g

-- For the numbers `a₀, …, a_{m-1}`, the instance with `m` goods and two utility rows equal to
-- `(a₀, …, a_{m-1})` has an envy-free allocation exactly when the numbers form a yes-instance of
-- PARTITION.
private theorem feasible_iff_partitionFeasible (as : List ℕ) :
    EnvyFreeAllocationFeasible ((as.length, [as, as]) : EnvyFreeAllocationInstance) ↔
      PartitionFeasible as := by
  classical
  -- `v q` is the common value of the bundle of player `q`.
  let v (A : Fin as.length → Fin [as, as].length) (q : Fin [as, as].length) : ℕ :=
    ∑ g ∈ Finset.univ.filter (fun g => A g = q), as.get g
  have htotal (A : Fin as.length → Fin [as, as].length) :
      v A ⟨0, by simp⟩ + v A ⟨1, by simp⟩ = as.sum := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g => A g = ⟨0, by simp⟩) as.get
    have hfilter : Finset.univ.filter (fun g => ¬ A g = ⟨0, by simp⟩) =
        Finset.univ.filter (fun g => A g = ⟨1, by simp⟩) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨a, ha⟩ := A g
      simp only [List.length_cons, List.length_nil] at ha
      constructor
      · intro h
        apply Fin.ext
        simp only [Fin.ext_iff] at h ⊢
        omega
      · intro h h'
        rw [h] at h'
        simp at h'
    rw [hfilter] at hsplit
    rw [hsplit, Fin.sum_univ_def, List.map_get_finRange]
  have hcases (q : Fin [as, as].length) : q = ⟨0, by simp⟩ ∨ q = ⟨1, by simp⟩ := by
    obtain ⟨q, hq⟩ := q
    match q, hq with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
    | q + 2, hq => simp at hq
  -- An allocation is envy-free exactly when player `0`'s bundle carries half the total.
  have hef (A : Fin as.length → Fin [as, as].length) :
      (∀ p q, bundleUtility ((as.length, [as, as]) : EnvyFreeAllocationInstance) A p q ≤
        bundleUtility ((as.length, [as, as]) : EnvyFreeAllocationInstance) A p p) ↔
        v A ⟨0, by simp⟩ * 2 = as.sum := by
    simp only [bundleUtility_eq]
    have ht := htotal A
    constructor
    · intro h
      have h01 := h ⟨0, by simp⟩ ⟨1, by simp⟩
      have h10 := h ⟨1, by simp⟩ ⟨0, by simp⟩
      change v A ⟨1, by simp⟩ ≤ v A ⟨0, by simp⟩ at h01
      change v A ⟨0, by simp⟩ ≤ v A ⟨1, by simp⟩ at h10
      omega
    · intro h p q
      change v A q ≤ v A p
      rcases hcases p with rfl | rfl <;> rcases hcases q with rfl | rfl <;> omega
  constructor
  · rintro ⟨A, hA⟩
    exact (exists_sublist_iff_exists_finset as fun t => t * 2 = as.sum).mpr
      ⟨Finset.univ.filter fun g => A g = ⟨0, by simp⟩, (hef A).mp hA⟩
  · intro hp
    obtain ⟨S, hS⟩ := (exists_sublist_iff_exists_finset as fun t => t * 2 = as.sum).mp hp
    let A : Fin as.length → Fin [as, as].length := fun g =>
      if g ∈ S then ⟨0, by simp⟩ else ⟨1, by simp⟩
    have hA : Finset.univ.filter (fun g => A g = ⟨0, by simp⟩) = S := by
      ext g
      by_cases hg : g ∈ S <;> simp [A, hg]
    refine ⟨A, (hef A).mpr ?_⟩
    change (∑ g ∈ Finset.univ.filter (fun g => A g = ⟨0, by simp⟩), as.get g) * 2 = as.sum
    rw [hA]
    exact hS

/-! ### The bit-level map -/

-- The pair decoder: one frame for the first component, the rest for the second.
private theorem bitDecode_prod_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (s : List Bool) :
    bitDecode (α := α × β) s = (undelimit s).bind fun pr =>
      (bitDecode (α := α) pr.1).bind fun a => (bitDecode (α := β) pr.2).map fun b => (a, b) := by
  change (match undelimit s with
    | none => none
    | some (block, rest) =>
      match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rcases undelimit s with _ | ⟨block, rest⟩
  · rfl
  · simp only [Option.bind_some]
    rcases bitDecode (α := α) block with _ | a <;> rcases bitDecode (α := β) rest with _ | b <;> rfl

-- Every numeral decodes to its number.
private theorem bitDecode_nat_encodeNat (n : ℕ) : bitDecode (α := ℕ) (encodeNat n) = some n :=
  bitDecode_bitEncode n

-- A complete frame followed by the rest of the input.
private theorem eq_of_undelimit {x p r : List Bool} (h : undelimit x = some (p, r)) :
    x = delimit p ++ r := by
  induction x using undelimit.induct generalizing p r with
  | case1 rest =>
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | case2 b input ih =>
    simp only [undelimit, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨q, r', hq, rfl, rfl⟩ := h
    rw [ih hq]
    rfl
  | case3 x hx1 hx2 =>
    rw [undelimit.eq_def] at h
    split at h <;> simp_all

-- A bit string that the canonical list decoder reads as `a₀, …, a_{m-1}` consists of `m`
-- complete frames.
private theorem frames_of_bitDecode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) :
    ∃ ps : List (List Bool), x = (ps.map delimit).flatten ∧ ps.length = as.length := by
  have hblocks (fuel : ℕ) (y : List Bool) (qs : List (List Bool))
      (hy : undelimitBlocksAux fuel y = some qs) : y = (qs.map delimit).flatten := by
    induction fuel generalizing y qs with
    | zero =>
      cases y with
      | nil =>
        simp only [undelimitBlocksAux, Option.some.injEq] at hy
        subst hy
        rfl
      | cons b y => simp [undelimitBlocksAux] at hy
    | succ fuel ih =>
      cases y with
      | nil =>
        simp only [undelimitBlocksAux, Option.some.injEq] at hy
        subst hy
        rfl
      | cons b y =>
        simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
        obtain ⟨⟨p, r⟩, hp, qs', hqs', rfl⟩ := hy
        rw [eq_of_undelimit hp, ih r qs' hqs']
        simp
  change (undelimitBlocks x).bind (·.mapM (bitDecode (α := ℕ))) = some as at h
  obtain ⟨ps, hps, has⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, hblocks _ x ps hps, (List.mapM_eq_some_iff_forall₂.mp has).length_eq⟩

-- The number of complete frames of `x`, framed: the target that `reduceToSubsetSum` writes
-- for one number `1` per frame of `x`.
private def countFrame (x : List Bool) : List Bool :=
  delimit (field true false (reduceToSubsetSum (marks (delimit (encodeNat 1)) x)))

-- The bit-level map from PARTITION to two players with the same utilities.
private def efMap (x : List Bool) : List Bool :=
  countFrame x ++ (delimit x ++ delimit x)

private theorem isPolyTime_efMap : IsPolyTime efMap :=
  polyAppend ((((polyBlocks _ _ _).comp MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    (polyField true false)).comp polyDelimit) (polyAppend polyDelimit polyDelimit)

private theorem countFrame_of_bitDecode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) :
    countFrame x = delimit (encodeNat as.length) := by
  obtain ⟨ps, rfl, hlen⟩ := frames_of_bitDecode h
  have hones : (List.replicate ps.length (delimit (encodeNat 1))).flatten =
      bitEncode (List.replicate ps.length (1 : ℕ)) := by
    change _ = (((List.replicate ps.length (1 : ℕ)).map bitEncode).map delimit).flatten
    simp only [List.map_replicate, BinaryNatEncoding.bitEncode_nat]
  rw [countFrame, marks_frames, hones]
  simp only [reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS]
  rw [field_delimit]
  simp [hlen]

private theorem bitDecode_efMap_of_some {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) :
    bitDecode (α := EnvyFreeAllocationInstance) (efMap x) = some (as.length, [as, as]) := by
  have hrows : bitDecode (α := List (List ℕ)) (delimit x ++ delimit x) = some [as, as] := by
    change (undelimitBlocks (delimit x ++ delimit x)).bind
      (·.mapM (bitDecode (α := List ℕ))) = _
    have hx : delimit x ++ delimit x = ([x, x].map delimit).flatten := by simp
    rw [hx, undelimitBlocks_flatten_delimit]
    simp [h]
  rw [efMap, countFrame_of_bitDecode h, bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, hrows, Option.map_some]
  rw [bitDecode_nat_encodeNat]
  rfl

private theorem bitDecode_efMap_of_none {x : List Bool}
    (h : bitDecode (α := List ℕ) x = none) :
    bitDecode (α := EnvyFreeAllocationInstance) (efMap x) = none := by
  have hrows : bitDecode (α := List (List ℕ)) (delimit x ++ delimit x) = none := by
    change (undelimitBlocks (delimit x ++ delimit x)).bind
      (·.mapM (bitDecode (α := List ℕ))) = _
    have hx : delimit x ++ delimit x = ([x, x].map delimit).flatten := by simp
    rw [hx, undelimitBlocks_flatten_delimit]
    simp [h]
  rw [efMap, countFrame, bitDecode_prod_eq, undelimit_delimit]
  simp [hrows]

-- PARTITION reduces to ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS with two players.
private theorem partitionDec_polyManyOneRed_envyFreeAllocation :
    Cslib.Complexity.PolyManyOneRed partitionDec envyFreeAllocationDec := by
  classical
  refine ⟨efMap, isPolyTime_efMap, fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    delta envyFreeAllocationDec
    simp only [partitionDec, h, bitDecode_efMap_of_none h]
  | some as =>
    delta envyFreeAllocationDec
    simp only [partitionDec, h, bitDecode_efMap_of_some h]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      feasible_iff_partitionFeasible]
    have hw : WellFormed ((as.length, [as, as]) : EnvyFreeAllocationInstance) := by
      intro row hrow
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hrow
      rw [hrow]
    exact (and_iff_right hw).symm

/-- **SAT reduces to ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Lipton, Markakis, Mossel, and Saberi (2004), Section 3.1.1.
-/
public theorem satDec_polyManyOneRed_envyFreeAllocation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec envyFreeAllocationDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partitionDec_polyManyOneRed_envyFreeAllocation

end MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation
