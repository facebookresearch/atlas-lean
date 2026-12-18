/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Cleanup

/-!
# TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING (`PMPM2||Σw_iC_i`) belongs to NP

This module proves `multipurposeParallelTwoMachinesWeightedCompletion_mem_NP`.

A feasible well-formed instance has a left-shifted schedule in which zero-length jobs start at `0`
and positive-length jobs on each machine are packed without idle time, so every start time is at
most the total processing time `∑ p_j` and every pair of jobs on the same machine satisfies the
strong non-overlap inequality `σ_j + p_j ≤ σ_k ∨ σ_k + p_k ≤ σ_j`. A certificate encodes the
machine-choice bits `A` (`false` for machine `1`, `true` for machine `2`), the start times `σ`,
and the slack `K - ∑ w_j (σ_j + p_j)`.

The polynomial-time verifier combines:
* finite-state `StreamScan` passes checking instance framing, `m = 2`, single-operation jobs,
  nonempty machine sets in `{1, 2}`, and extracting normalized processing times and eligibility
  flags;
* two-stack verifiers checking length alignment and machine eligibility;
* two calls to the existing `FlowShopScheduling.Verification.check` verifier (with `m = 1` and
  deadline `2 ^ |s|`) to verify non-overlap on each machine;
* a six-stack shift-and-expand machine reducing `slack + ∑ w_j p_j + ∑ w_j σ_j = K` to a single
  call to the existing SUBSET-SUM verifier `SSVerify.ssCheck`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.TM2Program Turing Function Computability
open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible
  IsMPMJobShopSchedule MPMWellFormed)
open Cslib.Complexity Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.Karp

/-! ### Section 1: Left-shift packing and certificate bounds -/

section Packing

private abbrev singleOp (i : MPMJobShopInstance)
    (h1 : ∀ job ∈ i.2.1, job.length = 1) (j : Fin i.2.1.length) : Operation i :=
  ⟨j, ⟨0, by rw [h1 _ (List.get_mem _ _)]; omega⟩⟩

private theorem op_eq_singleOp (i : MPMJobShopInstance)
    (h1 : ∀ job ∈ i.2.1, job.length = 1) (t : Operation i) :
    t = singleOp i h1 t.1 := by
  rcases t with ⟨j, ⟨k, hk⟩⟩
  have hlen : (i.2.1.get j).length = 1 := h1 _ (List.get_mem _ _)
  have hk0 : k = 0 := by omega
  subst hk0
  rfl

private theorem sum_ops_eq_sum_jobs (i : MultipurposeParallelTwoMachinesWeightedCompletionInstance)
    (h1 : ∀ job ∈ i.1.2.1, job.length = 1) (f : Operation i.1 → ℕ) :
    (∑ t : Operation i.1, f t) = ∑ j : Fin i.1.2.1.length, f (singleOp i.1 h1 j) := by
  refine Fintype.sum_equiv
    { toFun := fun t => t.1
      invFun := fun j => singleOp i.1 h1 j
      left_inv := fun t => (op_eq_singleOp i.1 h1 t).symm
      right_inv := fun _ => rfl }
    f (fun j => f (singleOp i.1 h1 j)) fun t => ?_
  dsimp only [Equiv.coe_fn_mk]
  congr 1
  exact op_eq_singleOp i.1 h1 t

/-- Positive-length jobs on the same machine have strictly distinct start times, so shifting each
positive-length job to the sum of the lengths of earlier positive-length jobs on its machine
preserves feasibility, does not increase any start time, and enforces non-overlap for all jobs
including zero-length ones. -/
private theorem exists_packed_schedule
    (i : MultipurposeParallelTwoMachinesWeightedCompletionInstance)
    (h1 : ∀ job ∈ i.1.2.1, job.length = 1)
    (hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible i) :
    ∃ a σ : Fin i.1.2.1.length → ℕ,
      (∀ j, a j ∈ eligible i.1 (singleOp i.1 h1 j)) ∧
      (∀ j k, j ≠ k → a j = a k →
        σ j + opLength i.1 (singleOp i.1 h1 j) ≤ σ k ∨
        σ k + opLength i.1 (singleOp i.1 h1 k) ≤ σ j) ∧
      (∑ j : Fin i.1.2.1.length,
        weight i j * (σ j + opLength i.1 (singleOp i.1 h1 j))) ≤ i.1.2.2 ∧
      ∀ j, σ j ≤ ∑ k : Fin i.1.2.1.length, opLength i.1 (singleOp i.1 h1 k) := by
  classical
  obtain ⟨a₀, σ₀, hsched, hcost⟩ := hf
  let p : Fin i.1.2.1.length → ℕ := fun j => opLength i.1 (singleOp i.1 h1 j)
  let a : Fin i.1.2.1.length → ℕ := fun j => a₀ (singleOp i.1 h1 j)
  let s : Fin i.1.2.1.length → ℕ := fun j => σ₀ (singleOp i.1 h1 j)
  have hsep : ∀ j k, j ≠ k → a j = a k → 0 < p j → 0 < p k →
      s j + p j ≤ s k ∨ s k + p k ≤ s j := by
    intro j k hne ha hpj hpk
    have hop : singleOp i.1 h1 j ≠ singleOp i.1 h1 k := by
      intro he; exact hne (congrArg Sigma.fst he)
    exact hsched.2.1 _ _ hop ha hpj hpk
  let prev (j : Fin i.1.2.1.length) : Finset (Fin i.1.2.1.length) :=
    Finset.univ.filter fun k => a k = a j ∧ 0 < p k ∧ s k < s j
  let σ : Fin i.1.2.1.length → ℕ := fun j => if p j = 0 then 0 else ∑ k ∈ prev j, p k
  have hle : ∀ n (j : Fin i.1.2.1.length), (prev j).card = n → 0 < p j →
      (∑ k ∈ prev j, p k) ≤ s j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hcard hpj
      by_cases hne : (prev j).Nonempty
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (prev j) s hne
        have hm' := Finset.mem_filter.mp hm
        have hmj : m ≠ j := by rintro rfl; omega
        have hsub : prev j \ {m} ⊆ prev m := by
          intro r hr
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
          have hr' := Finset.mem_filter.mp hr.1
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hr'.2.1.trans hm'.2.1.symm, hr'.2.2.1, ?_⟩
          have hle_m := hmax r hr.1
          rcases hsep r m hr.2 (hr'.2.1.trans hm'.2.1.symm) hr'.2.2.1 hm'.2.2.1 with h | h <;> omega
        have hsub' : prev m ⊆ prev j \ {m} := by
          intro r hr
          have hr' := Finset.mem_filter.mp hr
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'.2.1.trans hm'.2.1, hr'.2.2.1,
            lt_trans hr'.2.2.2 hm'.2.2.2⟩, fun h => by subst h; omega⟩
        have heq : prev m = prev j \ {m} := Finset.Subset.antisymm hsub' hsub
        have hcm : (prev m).card < n := by
          rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm),
            Finset.card_singleton, hcard]
          have := Finset.card_pos.mpr hne
          omega
        have ihm := ih (prev m).card hcm m rfl hm'.2.2.1
        have hms : s m + p m ≤ s j := by
          rcases hsep m j hmj hm'.2.1 hm'.2.2.1 hpj with h | h
          · exact h
          · omega
        have hsum : (∑ k ∈ prev j, p k) = p m + ∑ k ∈ prev j \ {m}, p k := by
          rw [← Finset.add_sum_erase _ _ hm, Finset.sdiff_singleton_eq_erase]
        rw [hsum, ← heq]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact Nat.zero_le _
  have hσ_le : ∀ j, σ j ≤ s j := by
    intro j
    dsimp only [σ]
    split_ifs with hz
    · exact Nat.zero_le _
    · exact hle (prev j).card j rfl (Nat.pos_of_ne_zero hz)
  refine ⟨a, σ, fun j => hsched.1 _, ?_, ?_, ?_⟩
  · intro j k hne ha
    change σ j + p j ≤ σ k ∨ σ k + p k ≤ σ j
    by_cases hpj : p j = 0
    · left; simp [σ, hpj]
    by_cases hpk : p k = 0
    · right; simp [σ, hpk]
    have hpj' : 0 < p j := Nat.pos_of_ne_zero hpj
    have hpk' : 0 < p k := Nat.pos_of_ne_zero hpk
    rcases hsep j k hne ha hpj' hpk' with h | h
    · left
      have hsub : insert j (prev j) ⊆ prev k := by
        intro r hr
        rw [Finset.mem_insert] at hr
        rcases hr with rfl | hr
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hpj', by omega⟩
        · have hr' := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'.2.1.trans ha, hr'.2.2.1, by omega⟩
      have hnot : j ∉ prev j := by simp [prev]
      have hsum := Finset.sum_le_sum_of_subset (f := p) hsub
      rw [Finset.sum_insert hnot] at hsum
      simp only [σ, hpj, hpk, ↓reduceIte]
      omega
    · right
      have hsub : insert k (prev k) ⊆ prev j := by
        intro r hr
        rw [Finset.mem_insert] at hr
        rcases hr with rfl | hr
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm, hpk', by omega⟩
        · have hr' := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hr'.2.1.trans ha.symm, hr'.2.2.1, by omega⟩
      have hnot : k ∉ prev k := by simp [prev]
      have hsum := Finset.sum_le_sum_of_subset (f := p) hsub
      rw [Finset.sum_insert hnot] at hsum
      simp only [σ, hpj, hpk, ↓reduceIte]
      omega
  · rw [sum_ops_eq_sum_jobs i h1] at hcost
    refine le_trans ?_ hcost
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (hσ_le j) _)
  · intro j
    dsimp only [σ]
    split_ifs
    · exact Nat.zero_le _
    · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem lt_two_pow_size (n : ℕ) : n < 2 ^ n.size :=
  Nat.size_le.mp le_rfl

private theorem decodeNat_size_le (bits : List Bool) :
    (decodeNat bits).size ≤ bits.length + 1 := by
  have h := length_normalizeNat_le bits
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h
  exact h

private theorem nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem list_nat_mem_size_le {x : List Bool} {ns : List ℕ}
    (h : bitDecode x = some ns) {a : ℕ} (ha : a ∈ ns) : a.size ≤ x.length := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have hlen : (delimit p).length ≤ (bs.map delimit).flatten.length := by
    clear h hb ha
    induction bs with
    | nil => cases hp
    | cons b bs ih =>
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · simp only [List.map_cons, List.flatten_cons, List.length_append]
        have := ih hp
        omega
  have hs := decodeNat_size_le p
  rw [length_delimit] at hlen
  omega

private theorem mapM_op_size_le :
    ∀ (obs : List (List Bool)) (job : List (ℕ × List ℕ)),
      obs.mapM (bitDecode (α := ℕ × List ℕ)) = some job →
      ∀ o ∈ job, o.1.size ≤ (obs.map delimit).flatten.length
  | [], job, h, o, ho => by
      have : job = [] := by simpa using h.symm
      subst this; cases ho
  | ob :: obs, job, h, o, ho => by
      rw [List.mapM_cons] at h
      cases hob : bitDecode (α := ℕ × List ℕ) ob with
      | none => simp [hob] at h
      | some o' =>
        cases hrest : obs.mapM (bitDecode (α := ℕ × List ℕ)) with
        | none => simp [hob, hrest] at h
        | some os =>
          have he : o' :: os = job := by simpa [hob, hrest] using h
          subst he
          rcases List.mem_cons.mp ho with rfl | ho
          · obtain ⟨p, r, rfl, hp, _⟩ := decoded_pair_parts hob
            change some (decodeNat p) = some o.1 at hp
            have h1 := Option.some.inj hp
            have hs := decodeNat_size_le p
            rw [h1] at hs
            simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
            omega
          · have := mapM_op_size_le obs os hrest o ho
            simp only [List.map_cons, List.flatten_cons, List.length_append]
            omega

private theorem mapM_jobs_size_le :
    ∀ (jbs : List (List Bool)) (jobs : List (List (ℕ × List ℕ))),
      jbs.mapM (bitDecode (α := List (ℕ × List ℕ))) = some jobs →
      ∀ job ∈ jobs, ∀ o ∈ job, o.1.size ≤ (jbs.map delimit).flatten.length
  | [], jobs, h, job, hjob, _, _ => by
      have : jobs = [] := by simpa using h.symm
      subst this; cases hjob
  | jb :: jbs, jobs, h, job, hjob, o, ho => by
      rw [List.mapM_cons] at h
      cases hjb : bitDecode (α := List (ℕ × List ℕ)) jb with
      | none => simp [hjb] at h
      | some job' =>
        cases hrest : jbs.mapM (bitDecode (α := List (ℕ × List ℕ))) with
        | none => simp [hjb, hrest] at h
        | some jobs' =>
          have he : job' :: jobs' = jobs := by simpa [hjb, hrest] using h
          subst he
          rcases List.mem_cons.mp hjob with rfl | hjob
          · change (undelimitBlocks jb).bind (List.mapM bitDecode) = some job at hjb
            obtain ⟨obs, hobs, hom⟩ := Option.bind_eq_some_iff.mp hjb
            rw [blocks_decode_sound hobs]
            have hsub := mapM_op_size_le obs job hom o ho
            simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
            omega
          · have := mapM_jobs_size_le jbs jobs' hrest job hjob o ho
            simp only [List.map_cons, List.flatten_cons, List.length_append]
            omega

private theorem jobs_opLength_size_le {J : List Bool} {jobs : List (List (ℕ × List ℕ))}
    (h : bitDecode J = some jobs) {job : List (ℕ × List ℕ)} (hjob : job ∈ jobs)
    {o : ℕ × List ℕ} (ho : o ∈ job) : o.1.size ≤ J.length := by
  change (undelimitBlocks J).bind (List.mapM bitDecode) = some jobs at h
  obtain ⟨jbs, hjbs, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hjbs]
  exact mapM_jobs_size_le jbs jobs hm job hjob o ho

end Packing

/-! ### Section 2: Finite-state job parser, normalizer, and helper streams -/

section Streams

private theorem dec_eq_nil {α : Type} [BitstringEncoding α] {x : List Bool}
    (h : bitDecode (α := List α) x = some []) : x = [] := by
  by_contra hx
  cases hu : undelimit x with
  | none =>
    rw [decode_list_none_of_undelimit_none hx hu] at h
    cases h
  | some pr =>
    obtain ⟨p, r⟩ := pr
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu, decode_list_delimit] at h
    cases hp : bitDecode (α := α) p <;> cases hr : bitDecode (α := List α) r <;>
      simp [hp, hr] at h

private theorem dec_eq_cons {α : Type} [BitstringEncoding α] {x : List Bool} {a : α}
    {l : List α} (h : bitDecode (α := List α) x = some (a :: l)) :
    ∃ p r, x = delimit p ++ r ∧ bitDecode (α := α) p = some a ∧
      bitDecode (α := List α) r = some l := by
  have hx : x ≠ [] := by rintro rfl; cases h
  cases hu : undelimit x with
  | none =>
    rw [decode_list_none_of_undelimit_none hx hu] at h
    cases h
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [he, decode_list_delimit] at h
    cases hp : bitDecode (α := α) p <;> cases hr : bitDecode (α := List α) r <;>
      simp only [hp, hr, Option.bind_some, Option.map_some, Option.bind_none,
        Option.map_none, reduceCtorEq, Option.some.injEq, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨p, r, he, hp, hr⟩

private theorem decodeNat_eq_one_iff (p : List Bool) :
    decodeNat p = 1 ↔ p = [true] := by
  constructor
  · intro h
    have hn : normalizeNat p = [true] := by
      rw [normalizeNat_eq_encode_decode, h]; rfl
    unfold normalizeNat at hn
    split_ifs at hn with hl
    · rcases p with _ | ⟨b, _ | ⟨c, r⟩⟩
      · simp at hl
      · cases b <;> simp at hl hn
      · simp at hn
    · exact hn
  · rintro rfl; rfl

private theorem decodeNat_eq_two_iff (p : List Bool) :
    decodeNat p = 2 ↔ p = [false] ∨ p = [false, true] := by
  constructor
  · intro h
    have hn : normalizeNat p = [false, true] := by
      rw [normalizeNat_eq_encode_decode, h]; rfl
    unfold normalizeNat at hn
    split_ifs at hn with hl
    · rcases p with _ | ⟨b, _ | ⟨c, r⟩⟩
      · simp at hl
      · cases b <;> simp_all
      · simp at hn
    · exact Or.inr hn
  · rintro (rfl | rfl) <;> rfl

/-- Check `decodeNat x = 2` via a 4-state scan. -/
private def isTwoStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, false => (1, [])
  | 1, true => (2, [])
  | _, _ => (3, [])

private def isTwoBits : List Bool → List Bool :=
  scan isTwoStep (fun q => [decide (q = 1 ∨ q = 2)]) 0

private def isTwo (x : List Bool) : Bool := (isTwoBits x).headD false

private theorem isTwoBits_eq (x : List Bool) :
    isTwoBits x = [decide (x = [false] ∨ x = [false, true])] := by
  have dead (xs : List Bool) :
      scan isTwoStep (fun q => [decide (q = 1) || decide (q = 2)]) 3 xs = [false] := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simpa [scan, isTwoStep] using ih
  rcases x with _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> cases c <;> rfl
  · cases b <;> cases c <;> simp [isTwoBits, scan, isTwoStep, dead]

private theorem isTwo_iff (x : List Bool) : isTwo x = true ↔ decodeNat x = 2 := by
  simp [isTwo, isTwoBits_eq, decodeNat_eq_two_iff]

private theorem polyHead : IsPolyTime (fun x : List Bool => x.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)

private theorem polyIsTwo : IsPolyTime isTwo :=
  (polyScan isTwoStep (fun q => [decide (q = 1 ∨ q = 2)]) 0).comp polyHead

/-- Normalize every delimited binary natural payload in a list of blocks. -/
private def normalizeList : List Bool → List Bool :=
  blocks [] (fun b => [true, b])
    (fun last => if last = some false then [true, true, false] else [false])

private theorem polyNormalizeList : IsPolyTime normalizeList :=
  polyBlocks _ _ _

private theorem delimit_eq_flatMap (p : List Bool) :
    delimit p = p.flatMap (fun b => [true, b]) ++ [false] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, ih]

private theorem normalizeList_frame (p r : List Bool) :
    normalizeList (delimit p ++ r) = delimit (normalizeNat p) ++ normalizeList r := by
  unfold normalizeList
  rw [blocks_frame]
  simp only [List.nil_append, normalizeNat]
  split_ifs with h
  · rw [delimit_eq_flatMap]
    simp [List.flatMap_append, List.append_assoc]
  · rw [delimit_eq_flatMap, List.append_assoc]

private theorem normalizeList_blocks (bs : List (List Bool)) :
    normalizeList (bs.map delimit).flatten =
      (bs.map fun p => delimit (normalizeNat p)).flatten := by
  induction bs with
  | nil => simp [normalizeList]
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [normalizeList_frame, ih]

private theorem normalizeList_decoded {x : List Bool} {ns : List ℕ}
    (h : bitDecode (α := List ℕ) x = some ns) :
    normalizeList x = ns.flatMap fun a => delimit (encodeNat a) := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, normalizeList_blocks]
  clear h hb
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.flatten_cons, List.map_cons, List.flatMap_cons, ih,
      normalizeNat_eq_encode_decode]

/-- Emit `encodeNat (2 ^ s.length)`. -/
private def powTwoBits : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => [true]) ()

private theorem polyPowTwoBits : IsPolyTime powTwoBits :=
  polyScan _ _ ()

private theorem encodeNat_two_pow (n : ℕ) :
    encodeNat (2 ^ n) = List.replicate n false ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, TM2Recursive.encodeNat_eq_cons (by positivity)]
    simp [ih, List.replicate_succ]

private theorem powTwoBits_eq (s : List Bool) :
    powTwoBits s = encodeNat (2 ^ s.length) := by
  rw [encodeNat_two_pow]
  induction s with
  | nil => rfl
  | cons b s ih =>
    simpa [powTwoBits, scan, List.replicate_succ] using congrArg (false :: ·) ih

/-! #### Finite-state parser for the job list `J` -/

private inductive MuState
  | start | bit0 | afterT | afterF | bit1 | afterFT | dead
  deriving DecidableEq

private instance instFiniteMuState : Finite MuState := by
  refine Finite.of_injective (fun s : MuState => match s with
    | .start => (0 : Fin 7) | .bit0 => 1 | .afterT => 2 | .afterF => 3
    | .bit1 => 4 | .afterFT => 5 | .dead => 6) ?_
  intro a b h; cases a <;> cases b <;> simp at h <;> rfl

private def muStep : MuState × Bool × Bool → Bool → MuState × Bool × Bool
  | (.start, h1, h2), true => (.bit0, h1, h2)
  | (.start, _, _), false => (.dead, false, false)
  | (.bit0, h1, h2), true => (.afterT, h1, h2)
  | (.bit0, h1, h2), false => (.afterF, h1, h2)
  | (.afterT, _, h2), false => (.start, true, h2)
  | (.afterT, _, _), true => (.dead, false, false)
  | (.afterF, h1, _), false => (.start, h1, true)
  | (.afterF, h1, h2), true => (.bit1, h1, h2)
  | (.bit1, h1, h2), true => (.afterFT, h1, h2)
  | (.bit1, _, _), false => (.dead, false, false)
  | (.afterFT, h1, _), false => (.start, h1, true)
  | (.afterFT, _, _), true => (.dead, false, false)
  | (.dead, _, _), _ => (.dead, false, false)

private theorem muFold_dead (xs : List Bool) (a b : Bool) :
    xs.foldl muStep (.dead, a, b) = (.dead, false, false) ∨
      (xs = [] ∧ xs.foldl muStep (.dead, a, b) = (.dead, a, b)) := by
  cases xs with
  | nil => exact Or.inr ⟨rfl, rfl⟩
  | cons c xs =>
    left
    change xs.foldl muStep (.dead, false, false) = (.dead, false, false)
    induction xs with
    | nil => rfl
    | cons d xs ih => exact ih

private theorem muFold_dead_fst (xs : List Bool) (a b : Bool) :
    (xs.foldl muStep (.dead, a, b)).1 = .dead := by
  rcases muFold_dead xs a b with h | ⟨_, h⟩ <;> rw [h]

private theorem muFold_spec (xs : List Bool) (h1 h2 h1' h2' : Bool) :
    xs.foldl muStep (.start, h1, h2) = (.start, h1', h2') ↔
      ∃ ms : List ℕ, bitDecode (α := List ℕ) xs = some ms ∧
        (∀ M ∈ ms, M = 1 ∨ M = 2) ∧
        h1' = (h1 || ms.any (· == 1)) ∧ h2' = (h2 || ms.any (· == 2)) := by
  constructor
  · intro h
    induction hlen : xs.length using Nat.strong_induction_on generalizing xs h1 h2 with
    | _ n ih =>
      subst hlen
      rcases xs with _ | ⟨b0, xs1⟩
      · simp only [List.foldl_nil, Prod.mk.injEq, true_and] at h
        exact ⟨[], rfl, by simp, by simp [h.1], by simp [h.2]⟩
      · cases b0 with
        | false =>
          have hd := muFold_dead_fst xs1 false false
          simp only [List.foldl_cons, muStep] at h
          rw [h] at hd
          cases hd
        | true =>
          rcases xs1 with _ | ⟨b1, xs2⟩
          · simp [muStep] at h
          · cases b1 with
            | true =>
              rcases xs2 with _ | ⟨b2, r⟩
              · simp [muStep] at h
              · cases b2 with
                | true =>
                  have hd := muFold_dead_fst r false false
                  simp only [List.foldl_cons, muStep] at h
                  rw [h] at hd
                  cases hd
                | false =>
                  simp only [List.foldl_cons, muStep] at h
                  obtain ⟨ms, hdec, hm, hh1, hh2⟩ :=
                    ih r.length (by simp; omega) r true h2 h rfl
                  refine ⟨1 :: ms, ?_, ?_, ?_, ?_⟩
                  · have he : true :: true :: false :: r = delimit [true] ++ r := rfl
                    rw [he, decode_list_delimit]
                    change (some (decodeNat [true])).bind _ = _
                    simp [hdec]; rfl
                  · intro M hM
                    rcases List.mem_cons.mp hM with rfl | hM
                    · exact Or.inl rfl
                    · exact hm M hM
                  · simp [hh1]
                  · simp [hh2]
            | false =>
              rcases xs2 with _ | ⟨b2, xs3⟩
              · simp [muStep] at h
              · cases b2 with
                | false =>
                  simp only [List.foldl_cons, muStep] at h
                  obtain ⟨ms, hdec, hm, hh1, hh2⟩ :=
                    ih xs3.length (by simp; omega) xs3 h1 true h rfl
                  refine ⟨2 :: ms, ?_, ?_, ?_, ?_⟩
                  · have he : true :: false :: false :: xs3 = delimit [false] ++ xs3 := rfl
                    rw [he, decode_list_delimit]
                    change (some (decodeNat [false])).bind _ = _
                    simp [hdec]; rfl
                  · intro M hM
                    rcases List.mem_cons.mp hM with rfl | hM
                    · exact Or.inr rfl
                    · exact hm M hM
                  · simp [hh1]
                  · simp [hh2]
                | true =>
                  rcases xs3 with _ | ⟨b3, xs4⟩
                  · simp [muStep] at h
                  · cases b3 with
                    | false =>
                      have hd := muFold_dead_fst xs4 false false
                      simp only [List.foldl_cons, muStep] at h
                      rw [h] at hd
                      cases hd
                    | true =>
                      rcases xs4 with _ | ⟨b4, r⟩
                      · simp [muStep] at h
                      · cases b4 with
                        | true =>
                          have hd := muFold_dead_fst r false false
                          simp only [List.foldl_cons, muStep] at h
                          rw [h] at hd
                          cases hd
                        | false =>
                          simp only [List.foldl_cons, muStep] at h
                          obtain ⟨ms, hdec, hm, hh1, hh2⟩ :=
                            ih r.length (by simp; omega) r h1 true h rfl
                          refine ⟨2 :: ms, ?_, ?_, ?_, ?_⟩
                          · have he : true :: false :: true :: true :: false :: r =
                                delimit [false, true] ++ r := rfl
                            rw [he, decode_list_delimit]
                            change (some (decodeNat [false, true])).bind _ = _
                            simp [hdec]; rfl
                          · intro M hM
                            rcases List.mem_cons.mp hM with rfl | hM
                            · exact Or.inr rfl
                            · exact hm M hM
                          · simp [hh1]
                          · simp [hh2]
  · rintro ⟨ms, hdec, hm, rfl, rfl⟩
    induction ms generalizing xs h1 h2 with
    | nil =>
      rw [dec_eq_nil hdec]
      simp
    | cons M ms ih =>
      obtain ⟨e, r, rfl, he, hr⟩ := dec_eq_cons hdec
      change some (decodeNat e) = some M at he
      have hM := Option.some.inj he
      rcases hm M (by simp) with rfl | rfl
      · have he1 : e = [true] := (decodeNat_eq_one_iff e).mp hM
        subst he1
        have hi := ih r true h2 hr (fun m hm' => hm m (by simp [hm']))
        simpa [delimit, muStep, Bool.or_assoc] using hi
      · rcases (decodeNat_eq_two_iff e).mp hM with rfl | rfl
        · have hi := ih r h1 true hr (fun m hm' => hm m (by simp [hm']))
          simpa [delimit, muStep, Bool.or_assoc] using hi
        · have hi := ih r h1 true hr (fun m hm' => hm m (by simp [hm']))
          simpa [delimit, muStep, Bool.or_assoc] using hi

private inductive OpState
  | pMarker (lastF : Bool)
  | pBit
  | mu (s : MuState) (h1 h2 : Bool)
  deriving DecidableEq

private instance instFiniteOpState : Finite OpState := by
  refine Finite.of_injective (fun o : OpState =>
    match o with
    | .pMarker b => Sum.inl (Sum.inl b)
    | .pBit => Sum.inl (Sum.inr ())
    | .mu s h1 h2 => Sum.inr (s, h1, h2)) ?_
  intro a b h; cases a <;> cases b <;> simp at h <;> simp [h]

private def opStep (emitP : Bool) : OpState → Bool → OpState × List Bool
  | .pMarker _, true => (.pBit, [])
  | .pMarker lf, false =>
      (.mu .start false false, if emitP then (if lf then [true, true, false] else [false]) else [])
  | .pBit, b => (.pMarker (!b), if emitP then [true, b] else [])
  | .mu s h1 h2, b =>
      let r := muStep (s, h1, h2) b
      (.mu r.1 r.2.1 r.2.2, [])

private def opRun (emitP : Bool) : OpState → List Bool → OpState × List Bool
  | q, [] => (q, [])
  | q, b :: xs =>
      let r := opStep emitP q b
      let t := opRun emitP r.1 xs
      (t.1, r.2 ++ t.2)

private theorem opRun_mu (emitP : Bool) (s : MuState) (h1 h2 : Bool) (xs : List Bool) :
    opRun emitP (.mu s h1 h2) xs =
      let r := xs.foldl muStep (s, h1, h2)
      (.mu r.1 r.2.1 r.2.2, []) := by
  induction xs generalizing s h1 h2 with
  | nil => rfl
  | cons b xs ih =>
    simp only [opRun, opStep, List.foldl_cons, List.nil_append]
    exact ih _ _ _

private theorem opRun_pPrefix (emitP : Bool) (p r : List Bool) (lf : Bool) :
    opRun emitP (.pMarker lf) (delimit p ++ r) =
      let muR := r.foldl muStep (.start, false, false)
      let pOut := if emitP then
        p.flatMap (fun b => [true, b]) ++
          (if (p.getLast?.getD (!lf)) = false then [true, true, false] else [false])
        else []
      (.mu muR.1 muR.2.1 muR.2.2, pOut) := by
  induction p generalizing lf with
  | nil =>
    simp only [delimit, List.cons_append, List.nil_append, opRun, opStep, opRun_mu,
      List.flatMap_nil, List.getLast?_nil, Option.getD_none, Bool.not_eq_false']
    cases emitP <;> cases lf <;> simp
  | cons b p ih =>
    simp only [delimit, List.cons_append, opRun, opStep]
    rw [ih (!b)]
    have hlast : ((b :: p).getLast?.getD (!lf)) = (p.getLast?.getD (!(!b))) := by
      cases p with
      | nil => simp
      | cons c p =>
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (show (c :: p).getLast?.isSome by simp)
        simp [List.getLast?_cons_cons, hd]
    rw [hlast]
    cases emitP <;> simp

private theorem opRun_delimit (emitP : Bool) (p r : List Bool) :
    opRun emitP (.pMarker false) (delimit p ++ r) =
      let muR := r.foldl muStep (.start, false, false)
      (.mu muR.1 muR.2.1 muR.2.2, if emitP then delimit (normalizeNat p) else []) := by
  rw [opRun_pPrefix]
  cases emitP with
  | false => rfl
  | true =>
    dsimp only
    congr 1
    unfold normalizeNat
    cases hl : p.getLast? with
    | none => simp [delimit_eq_flatMap]
    | some b =>
      cases b <;> simp [delimit_eq_flatMap, List.flatMap_append, List.append_assoc]

private theorem opRun_undelimit_none (emitP : Bool) (xs : List Bool)
    (hu : undelimit xs = none) (lf : Bool) :
    ∀ s h1 h2, (opRun emitP (.pMarker lf) xs).1 ≠ .mu s h1 h2 := by
  induction xs using undelimit.induct generalizing lf with
  | case1 r => simp [undelimit] at hu
  | case2 b r ih =>
    have hr : undelimit r = none := by simpa [undelimit] using hu
    intro s h1 h2
    simp only [opRun, opStep]
    exact ih hr (!b) s h1 h2
  | case3 xs h1' h2' =>
    have hxs : xs = [] ∨ xs = [true] := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons b xs =>
        cases b
        · exact (h1' xs rfl).elim
        · cases xs with
          | nil => exact Or.inr rfl
          | cons c xs => exact (h2' c xs rfl).elim
    rcases hxs with rfl | rfl <;> intro s h1 h2 <;> simp [opRun, opStep]

private theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p r : List Bool) :
    bitDecode (α := α × β) (delimit p ++ r) =
      match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p', r') => match bitDecode (α := α) p', bitDecode (α := β) r' with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]

private theorem opRun_spec (emitP : Bool) (xs : List Bool) (h1 h2 : Bool) :
    (opRun emitP (.pMarker false) xs).1 = .mu .start h1 h2 ↔
      ∃ p ms, bitDecode (α := ℕ × List ℕ) xs = some (p, ms) ∧
        (∀ M ∈ ms, M = 1 ∨ M = 2) ∧
        h1 = ms.any (· == 1) ∧ h2 = ms.any (· == 2) := by
  cases hu : undelimit xs with
  | none =>
    constructor
    · intro h; exact (opRun_undelimit_none emitP xs hu false .start h1 h2 h).elim
    · rintro ⟨p, ms, hd, -⟩
      obtain ⟨p', r', rfl, -⟩ := decoded_pair_parts hd
      simp at hu
  | some pr =>
    obtain ⟨p_raw, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    subst xs
    rw [opRun_delimit]
    simp only [OpState.mu.injEq]
    constructor
    · rintro ⟨hs, hh1, hh2⟩
      have hm : r.foldl muStep (.start, false, false) = (.start, h1, h2) := by
        cases h : r.foldl muStep (.start, false, false)
        rename_i s' ab
        rcases ab with ⟨a, b⟩
        simp only [h] at hs hh1 hh2
        subst hs hh1 hh2
        rfl
      obtain ⟨ms, hms, hmem, e1, e2⟩ := (muFold_spec r false false h1 h2).mp hm
      refine ⟨decodeNat p_raw, ms, ?_, hmem, by simpa using e1, by simpa using e2⟩
      rw [decode_pair_delimit]
      have hp : bitDecode (α := ℕ) p_raw = some (decodeNat p_raw) := rfl
      rw [hp, hms]
    · rintro ⟨p, ms, hd, hmem, rfl, rfl⟩
      obtain ⟨p', r', hpe, hp, hr⟩ := decoded_pair_parts hd
      have hpr : p' = p_raw ∧ r' = r := by
        have := congrArg undelimit hpe
        simp only [undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at this
        exact ⟨this.1.symm, this.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hpr
      have hm := (muFold_spec r' false false (ms.any (· == 1)) (ms.any (· == 2))).mpr
        ⟨ms, hr, hmem, by simp, by simp⟩
      rw [hm]
      exact ⟨rfl, rfl, rfl⟩

private inductive JobState
  | jStart
  | jMarker (o : OpState)
  | jBit (o : OpState)
  | jDone (h1 h2 : Bool)
  | jDead
  deriving DecidableEq

private instance instFiniteJobState : Finite JobState := by
  refine Finite.of_injective (fun j : JobState =>
    match j with
    | .jStart => Sum.inl (Sum.inl ())
    | .jMarker o => Sum.inl (Sum.inr (Sum.inl o))
    | .jBit o => Sum.inl (Sum.inr (Sum.inr o))
    | .jDone a b => Sum.inr (Sum.inl (a, b))
    | .jDead => Sum.inr (Sum.inr ())) ?_
  intro a b h; cases a <;> cases b <;> simp at h <;> simp [h]

private def jobStep (emitP : Bool) : JobState → Bool → JobState × List Bool
  | .jStart, true => (.jBit (.pMarker false), [])
  | .jStart, false => (.jDead, [])
  | .jBit o, b =>
      let r := opStep emitP o b
      (.jMarker r.1, r.2)
  | .jMarker o, true => (.jBit o, [])
  | .jMarker (.mu .start h1 h2), false =>
      if h1 || h2 then (.jDone h1 h2, []) else (.jDead, [])
  | .jMarker _, false => (.jDead, [])
  | .jDone _ _, _ => (.jDead, [])
  | .jDead, _ => (.jDead, [])

private def jobRun (emitP : Bool) : JobState → List Bool → JobState × List Bool
  | q, [] => (q, [])
  | q, b :: xs =>
      let r := jobStep emitP q b
      let t := jobRun emitP r.1 xs
      (t.1, r.2 ++ t.2)

private theorem jobStep_snd_false (q : JobState) (c : Bool) : (jobStep false q c).2 = [] := by
  cases q with
  | jStart | jDone _ _ | jDead => cases c <;> rfl
  | jBit o =>
    cases o with
    | pMarker lf => cases c <;> rfl
    | pBit => rfl
    | mu s h1 h2 => rfl
  | jMarker o =>
    cases c with
    | true => rfl
    | false =>
      cases o with
      | pMarker _ | pBit => rfl
      | mu s h1 h2 => cases s <;> simp [jobStep]; split_ifs <;> rfl

private theorem jobRun_snd_false (q : JobState) (s : List Bool) : (jobRun false q s).2 = [] := by
  induction s generalizing q with
  | nil => rfl
  | cons c s ih => simp [jobRun, jobStep_snd_false, ih]

private theorem jobRun_dead (emitP : Bool) (xs : List Bool) :
    (jobRun emitP .jDead xs).1 = .jDead := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa [jobRun, jobStep] using ih

private theorem jobRun_marker_delimit (emitP : Bool) (o : OpState) (op : List Bool) :
    jobRun emitP (.jMarker o) (delimit op) =
      let r := opRun emitP o op
      (match r.1 with
       | .mu .start h1 h2 => if h1 || h2 then .jDone h1 h2 else .jDead
       | _ => .jDead, r.2) := by
  induction op generalizing o with
  | nil =>
    simp only [delimit, jobRun, opRun, List.append_nil]
    cases o with
    | pMarker _ | pBit => rfl
    | mu s h1 h2 => cases s <;> simp [jobStep]; split_ifs <;> rfl
  | cons b op ih =>
    simp only [delimit, jobRun, jobStep, opRun, List.nil_append]
    rw [ih (opStep emitP o b).1]

private theorem jobRun_delimit (emitP : Bool) (op : List Bool) :
    jobRun emitP .jStart (delimit op) =
      let r := opRun emitP (.pMarker false) op
      (match r.1 with
       | .mu .start h1 h2 => if h1 || h2 then .jDone h1 h2 else .jDead
       | _ => .jDead, r.2) := by
  cases op with
  | nil => rfl
  | cons b op =>
    simp only [delimit, jobRun, jobStep, List.nil_append]
    rw [jobRun_marker_delimit]
    simp [opRun]

private theorem jobRun_done_extra (emitP : Bool) (h1 h2 : Bool) (b : Bool) (xs : List Bool) :
    (jobRun emitP (.jDone h1 h2) (b :: xs)).1 = .jDead := by
  simpa [jobRun, jobStep] using jobRun_dead emitP xs

private theorem jobRun_append (emitP : Bool) (q : JobState) (xs ys : List Bool) :
    jobRun emitP q (xs ++ ys) =
      let r := jobRun emitP q xs
      let t := jobRun emitP r.1 ys
      (t.1, r.2 ++ t.2) := by
  induction xs generalizing q with
  | nil => simp [jobRun]
  | cons b xs ih =>
    simp only [List.cons_append, jobRun, ih, List.append_assoc]

private theorem jobRun_undelimit_none (emitP : Bool) (xs : List Bool)
    (hu : undelimit xs = none) (o : OpState) :
    ∀ h1 h2, (jobRun emitP (.jMarker o) xs).1 ≠ .jDone h1 h2 := by
  induction xs using undelimit.induct generalizing o with
  | case1 r => simp [undelimit] at hu
  | case2 b r ih =>
    have hr : undelimit r = none := by simpa [undelimit] using hu
    intro h1 h2
    simp only [jobRun, jobStep]
    exact ih hr (opStep emitP o b).1 h1 h2
  | case3 xs h1' h2' =>
    have hxs : xs = [] ∨ xs = [true] := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons b xs =>
        cases b
        · exact (h1' xs rfl).elim
        · cases xs with
          | nil => exact Or.inr rfl
          | cons c xs => exact (h2' c xs rfl).elim
    rcases hxs with rfl | rfl <;> intro h1 h2 <;> simp [jobRun, jobStep]

private theorem jobRun_spec (emitP : Bool) (xs : List Bool) (h1 h2 : Bool) :
    (jobRun emitP .jStart xs).1 = .jDone h1 h2 ↔
      ∃ p ms, bitDecode (α := List (ℕ × List ℕ)) xs = some [(p, ms)] ∧
        ms ≠ [] ∧ (∀ M ∈ ms, M = 1 ∨ M = 2) ∧
        h1 = ms.any (· == 1) ∧ h2 = ms.any (· == 2) := by
  constructor
  · intro h
    cases hu : undelimit xs with
    | none =>
      rcases xs with _ | ⟨b, _ | ⟨c, r⟩⟩
      · simp [jobRun] at h
      · cases b <;> simp [jobRun, jobStep] at h
      · cases b with
        | false => simp [undelimit] at hu
        | true =>
          have hr : undelimit r = none := by simpa [undelimit] using hu
          simp only [jobRun, jobStep] at h
          exact (jobRun_undelimit_none emitP r hr _ h1 h2 h).elim
    | some pr =>
      obtain ⟨op, rest⟩ := pr
      have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      subst xs
      rw [jobRun_append, jobRun_delimit] at h
      cases rest with
      | cons b rest =>
        cases ho : (opRun emitP (.pMarker false) op).1 with
        | pMarker _ | pBit =>
          simp only [ho] at h
          have := jobRun_dead emitP (b :: rest)
          rw [h] at this; cases this
        | mu s a1 a2 =>
          cases s with
          | start =>
            simp only [ho] at h
            split_ifs at h
            · have := jobRun_done_extra emitP a1 a2 b rest
              rw [h] at this; cases this
            · have := jobRun_dead emitP (b :: rest)
              rw [h] at this; cases this
          | bit0 | afterT | afterF | bit1 | afterFT | dead =>
            simp only [ho] at h
            have := jobRun_dead emitP (b :: rest)
            rw [h] at this; cases this
      | nil =>
        simp only [jobRun] at h
        cases ho : (opRun emitP (.pMarker false) op).1 with
        | pMarker _ | pBit => simp [ho] at h
        | mu s a1 a2 =>
          cases s with
          | start =>
            simp only [ho] at h
            split_ifs at h with hor
            · cases h
              obtain ⟨p, ms, hd, hmem, e1, e2⟩ := (opRun_spec emitP op h1 h2).mp ho
              have hne : ms ≠ [] := by
                rintro rfl; simp [e1, e2] at hor
              refine ⟨p, ms, ?_, hne, hmem, e1, e2⟩
              rw [List.append_nil, ← List.append_nil (delimit op), decode_list_delimit, hd]
              rfl
          | bit0 | afterT | afterF | bit1 | afterFT | dead => simp [ho] at h
  · rintro ⟨p, ms, hd, hne, hmem, rfl, rfl⟩
    obtain ⟨op, rest, rfl, hop, hrest⟩ := dec_eq_cons hd
    rw [dec_eq_nil hrest, List.append_nil, jobRun_delimit]
    have ho := (opRun_spec emitP op (ms.any (· == 1)) (ms.any (· == 2))).mpr
      ⟨p, ms, hop, hmem, rfl, rfl⟩
    have hor : (ms.any (· == 1) || ms.any (· == 2)) = true := by
      cases ms with
      | nil => exact (hne rfl).elim
      | cons M ms =>
        rcases hmem M (by simp) with rfl | rfl <;> simp
    simp [ho, hor]

private theorem jobRun_emitP_of_valid {xs : List Bool} {p : ℕ} {ms : List ℕ}
    (hd : bitDecode (α := List (ℕ × List ℕ)) xs = some [(p, ms)]) :
    (jobRun true .jStart xs).2 = delimit (encodeNat p) := by
  obtain ⟨op, rest, rfl, hop, hrest⟩ := dec_eq_cons hd
  rw [dec_eq_nil hrest, List.append_nil, jobRun_delimit]
  obtain ⟨p_raw, r, rfl, hp, _⟩ := decoded_pair_parts hop
  change some (decodeNat p_raw) = some p at hp
  have hpe : decodeNat p_raw = p := Option.some.inj hp
  simp [opRun_delimit, normalizeNat_eq_encode_decode, hpe]

private inductive JState
  | boundary
  | marker (j : JobState)
  | payload (j : JobState)
  | dead
  deriving DecidableEq

private instance instFiniteJState : Finite JState := by
  refine Finite.of_injective (fun s : JState =>
    match s with
    | .boundary => Sum.inl (Sum.inl ())
    | .marker j => Sum.inl (Sum.inr j)
    | .payload j => Sum.inr (Sum.inl j)
    | .dead => Sum.inr (Sum.inr ())) ?_
  intro a b h; cases a <;> cases b <;> simp at h <;> simp [h]

private inductive JMode | valid | emitP | emitElig
  deriving DecidableEq

private def JMode.isEmitP : JMode → Bool
  | .emitP => true
  | _ => false

private def JMode.isEmitElig : JMode → Bool
  | .emitElig => true
  | _ => false

private def jStep (mode : JMode) : JState → Bool → JState × List Bool
  | .boundary, true => (.payload .jStart, [])
  | .boundary, false => (.dead, [])
  | .payload j, b =>
      let r := jobStep mode.isEmitP j b
      (.marker r.1, r.2)
  | .marker j, true => (.payload j, [])
  | .marker (.jDone h1 h2), false =>
      (.boundary, if mode.isEmitElig then [h1, h2] else [])
  | .marker _, false => (.dead, [])
  | .dead, _ => (.dead, [])

private def jFinish (mode : JMode) (q : JState) : List Bool :=
  match mode with
  | .valid => [decide (q = .boundary)]
  | _ => []

private def jScan (mode : JMode) : List Bool → List Bool :=
  scan (jStep mode) (jFinish mode) .boundary

private theorem polyJScan (mode : JMode) : IsPolyTime (jScan mode) :=
  polyScan (jStep mode) (jFinish mode) JState.boundary

private def checkJobs (x : List Bool) : Bool := (jScan .valid x).headD false
private def extractP (x : List Bool) : List Bool := jScan .emitP x
private def extractElig (x : List Bool) : List Bool := jScan .emitElig x

private theorem polyCheckJobs : IsPolyTime checkJobs :=
  (polyJScan .valid).comp polyHead

private theorem polyExtractP : IsPolyTime extractP := polyJScan .emitP
private theorem polyExtractElig : IsPolyTime extractElig := polyJScan .emitElig

private theorem jScan_dead (mode : JMode) (xs : List Bool) :
    scan (jStep mode) (jFinish mode) .dead xs = jFinish mode .dead := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa [scan, jStep] using ih

private theorem jScan_marker_delimit (mode : JMode) (j : JobState) (job r : List Bool) :
    scan (jStep mode) (jFinish mode) (.marker j) (delimit job ++ r) =
      let jr := jobRun mode.isEmitP j job
      jr.2 ++ match jr.1 with
        | .jDone h1 h2 =>
          (if mode.isEmitElig then [h1, h2] else []) ++
            scan (jStep mode) (jFinish mode) .boundary r
        | _ => jFinish mode .dead := by
  induction job generalizing j with
  | nil =>
    simp only [delimit, List.cons_append, List.nil_append, scan, jobRun, List.nil_append]
    cases j with
    | jDone h1 h2 => simp [jStep]
    | jStart | jMarker _ | jBit _ | jDead => simp [jStep, jScan_dead]
  | cons b job ih =>
    simp only [delimit, List.cons_append, scan, jStep, jobRun, List.nil_append, List.append_assoc]
    rw [ih (jobStep mode.isEmitP j b).1]

private theorem jScan_delimit (mode : JMode) (job r : List Bool) :
    scan (jStep mode) (jFinish mode) .boundary (delimit job ++ r) =
      let jr := jobRun mode.isEmitP .jStart job
      jr.2 ++ match jr.1 with
        | .jDone h1 h2 =>
          (if mode.isEmitElig then [h1, h2] else []) ++
            scan (jStep mode) (jFinish mode) .boundary r
        | _ => jFinish mode .dead := by
  cases job with
  | nil => simp [delimit, scan, jStep, jobRun, jScan_dead]
  | cons b job =>
    simp only [delimit, List.cons_append, scan, jStep, List.nil_append]
    rw [jScan_marker_delimit]
    simp [jobRun]

private theorem jScan_valid_undelimit_none (xs : List Bool) (hu : undelimit xs = none)
    (j : JobState) :
    scan (jStep .valid) (jFinish .valid) (.marker j) xs = [false] := by
  induction xs using undelimit.induct generalizing j with
  | case1 r => simp [undelimit] at hu
  | case2 b r ih =>
    have hr : undelimit r = none := by simpa [undelimit] using hu
    simpa [scan, jStep, JMode.isEmitP, jobStep_snd_false] using ih hr (jobStep false j b).1
  | case3 xs h1' h2' =>
    have hxs : xs = [] ∨ xs = [true] := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons b xs =>
        cases b
        · exact (h1' xs rfl).elim
        · cases xs with
          | nil => exact Or.inr rfl
          | cons c xs => exact (h2' c xs rfl).elim
    rcases hxs with rfl | rfl <;> rfl

private theorem checkJobs_iff (x : List Bool) :
    checkJobs x = true ↔
      ∃ jobs : List (List (ℕ × List ℕ)),
        bitDecode x = some jobs ∧
        (∀ job ∈ jobs, job.length = 1) ∧
        (∀ job ∈ jobs, ∀ o ∈ job, o.2 ≠ [] ∧ ∀ M ∈ o.2, 1 ≤ M ∧ M ≤ 2) := by
  have hvalid : ∀ xs, (jScan .valid xs = [true]) ↔
      ∃ jobs : List (List (ℕ × List ℕ)),
        bitDecode xs = some jobs ∧
        (∀ job ∈ jobs, job.length = 1) ∧
        (∀ job ∈ jobs, ∀ o ∈ job, o.2 ≠ [] ∧ ∀ M ∈ o.2, 1 ≤ M ∧ M ≤ 2) := by
    intro xs
    constructor
    · intro h
      induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
      | _ n ih =>
        subst hlen
        cases xs with
        | nil => exact ⟨[], rfl, by simp, by simp⟩
        | cons b xs' =>
          cases hu : undelimit (b :: xs') with
          | none =>
            cases b with
            | false => simp [undelimit] at hu
            | true =>
              cases xs' with
              | nil => simp [jScan, scan, jStep, jFinish] at h
              | cons c r =>
                have hr : undelimit r = none := by simpa [undelimit] using hu
                have hf := jScan_valid_undelimit_none r hr (jobStep false .jStart c).1
                simp only [jScan, scan, jStep, JMode.isEmitP, jobStep_snd_false,
                  List.nil_append] at h
                rw [hf] at h; cases h
          | some pr =>
            obtain ⟨job_raw, rest⟩ := pr
            have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
            have hlt : rest.length < (b :: xs').length := by
              rw [he, List.length_append, length_delimit]; omega
            rw [he] at h ⊢
            unfold jScan at h
            rw [jScan_delimit] at h
            simp only [JMode.isEmitP, JMode.isEmitElig, jobRun_snd_false, List.nil_append,
              Bool.false_eq_true, ↓reduceIte] at h
            cases hjs : (jobRun false .jStart job_raw).1 with
            | jStart | jMarker _ | jBit _ | jDead =>
              simp [hjs, jFinish] at h
            | jDone h1 h2 =>
              simp only [hjs] at h
              obtain ⟨p, ms, hjob, hne, hmem, -, -⟩ := (jobRun_spec false job_raw h1 h2).mp hjs
              obtain ⟨jobs, hrest, hlen1, hms⟩ := ih rest.length hlt rest h rfl
              refine ⟨[(p, ms)] :: jobs, ?_, ?_, ?_⟩
              · rw [decode_list_delimit, hjob, hrest]; rfl
              · intro job hjm
                rcases List.mem_cons.mp hjm with rfl | hjm
                · rfl
                · exact hlen1 job hjm
              · intro job hjm o ho
                rcases List.mem_cons.mp hjm with rfl | hjm
                · rw [List.mem_singleton.mp ho]
                  exact ⟨hne, fun M hM => by rcases hmem M hM with rfl | rfl <;> omega⟩
                · exact hms job hjm o ho
    · rintro ⟨jobs, hdec, hlen1, hms⟩
      induction jobs generalizing xs with
      | nil => rw [dec_eq_nil hdec]; rfl
      | cons job jobs ih =>
        obtain ⟨job_raw, rest, rfl, hjob, hrest⟩ := dec_eq_cons hdec
        have hlen := hlen1 job (by simp)
        rcases job with _ | ⟨⟨p, ms⟩, _ | _⟩
        · simp at hlen
        · obtain ⟨hne, hbound⟩ := hms [(p, ms)] (by simp) (p, ms) (by simp)
          have hmem : ∀ M ∈ ms, M = 1 ∨ M = 2 := fun M hM => by
            have := hbound M hM; omega
          have hjs := (jobRun_spec false job_raw (ms.any (· == 1)) (ms.any (· == 2))).mpr
            ⟨p, ms, hjob, hne, hmem, rfl, rfl⟩
          unfold jScan
          rw [jScan_delimit]
          simp only [JMode.isEmitP, JMode.isEmitElig, jobRun_snd_false, hjs, Bool.false_eq_true,
            ↓reduceIte, List.nil_append]
          exact ih rest hrest (fun j hj => hlen1 j (by simp [hj]))
            (fun j hj => hms j (by simp [hj]))
        · simp at hlen
  have hsingle : ∀ xs, jScan .valid xs = [true] ∨ jScan .valid xs = [false] := by
    intro xs
    have aux : ∀ q s, scan (jStep .valid) (jFinish .valid) q s = [true] ∨
        scan (jStep .valid) (jFinish .valid) q s = [false] := by
      intro q s
      induction s generalizing q with
      | nil => cases q <;> simp [scan, jFinish]
      | cons b s ih =>
        have hst : (jStep .valid q b).2 = [] := by
          cases q with
          | boundary | dead => cases b <;> rfl
          | payload j => exact jobStep_snd_false j b
          | marker j => cases j <;> cases b <;> rfl
        simp only [scan, hst, List.nil_append]
        exact ih _
    exact aux .boundary xs
  rw [← hvalid x]
  rcases hsingle x with h | h <;> simp [checkJobs, h]

private theorem extractP_of_valid {x : List Bool} {jobs : List (List (ℕ × List ℕ))}
    (hdec : bitDecode x = some jobs)
    (hlen1 : ∀ job ∈ jobs, job.length = 1)
    (hms : ∀ job ∈ jobs, ∀ o ∈ job, o.2 ≠ [] ∧ ∀ M ∈ o.2, 1 ≤ M ∧ M ≤ 2) :
    extractP x = (jobs.map fun job => delimit (encodeNat (job.headD (0, [])).1)).flatten := by
  induction jobs generalizing x with
  | nil => rw [dec_eq_nil hdec]; rfl
  | cons job jobs ih =>
    obtain ⟨job_raw, rest, rfl, hjob, hrest⟩ := dec_eq_cons hdec
    have hlen := hlen1 job (by simp)
    rcases job with _ | ⟨⟨p, ms⟩, _ | _⟩
    · simp at hlen
    · obtain ⟨hne, hbound⟩ := hms [(p, ms)] (by simp) (p, ms) (by simp)
      have hmem : ∀ M ∈ ms, M = 1 ∨ M = 2 := fun M hM => by have := hbound M hM; omega
      have hjs := (jobRun_spec true job_raw (ms.any (· == 1)) (ms.any (· == 2))).mpr
        ⟨p, ms, hjob, hne, hmem, rfl, rfl⟩
      have hep := jobRun_emitP_of_valid hjob
      unfold extractP jScan
      rw [jScan_delimit]
      simp only [JMode.isEmitP, JMode.isEmitElig, hjs, hep, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, List.map_cons, List.flatten_cons, List.headD_cons]
      exact congrArg (delimit (encodeNat p) ++ ·)
        (ih hrest (fun j hj => hlen1 j (by simp [hj])) (fun j hj => hms j (by simp [hj])))
    · simp at hlen

private theorem extractElig_of_valid {x : List Bool} {jobs : List (List (ℕ × List ℕ))}
    (hdec : bitDecode x = some jobs)
    (hlen1 : ∀ job ∈ jobs, job.length = 1)
    (hms : ∀ job ∈ jobs, ∀ o ∈ job, o.2 ≠ [] ∧ ∀ M ∈ o.2, 1 ≤ M ∧ M ≤ 2) :
    extractElig x = (jobs.map fun job =>
      [(job.headD (0, [])).2.any (· == 1), (job.headD (0, [])).2.any (· == 2)]).flatten := by
  induction jobs generalizing x with
  | nil => rw [dec_eq_nil hdec]; rfl
  | cons job jobs ih =>
    obtain ⟨job_raw, rest, rfl, hjob, hrest⟩ := dec_eq_cons hdec
    have hlen := hlen1 job (by simp)
    rcases job with _ | ⟨⟨p, ms⟩, _ | _⟩
    · simp at hlen
    · obtain ⟨hne, hbound⟩ := hms [(p, ms)] (by simp) (p, ms) (by simp)
      have hmem : ∀ M ∈ ms, M = 1 ∨ M = 2 := fun M hM => by have := hbound M hM; omega
      have hjs := (jobRun_spec false job_raw (ms.any (· == 1)) (ms.any (· == 2))).mpr
        ⟨p, ms, hjob, hne, hmem, rfl, rfl⟩
      unfold extractElig jScan
      rw [jScan_delimit]
      simp only [JMode.isEmitP, JMode.isEmitElig, jobRun_snd_false, hjs, ↓reduceIte,
        List.nil_append, List.map_cons, List.flatten_cons, List.headD_cons]
      exact congrArg ([ms.any (· == 1), ms.any (· == 2)] ++ ·)
        (ih hrest (fun j hj => hlen1 j (by simp [hj])) (fun j hj => hms j (by simp [hj])))
    · simp at hlen

end Streams

/-! ### Section 3: Two-stack length and eligibility verifiers -/

section TwoStack

private def sameLenProg : Fin 3 → TM2.Stmt (fun _ : Bool => Bool) (Fin 3) Bool
  | 0 => .peek false (fun _ o => o.isSome) <| .branch id
      (.peek true (fun _ o => o.isSome) <| .branch id
        (.pop false (fun s _ => s) <| .pop true (fun s _ => s) <| .goto fun _ => 0)
        (.goto fun _ => 2))
      (.peek true (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => 1) (.goto fun _ => 2))
  | _ => .halt

private def st2 (x w : List Bool) : Bool → List Bool
  | false => x
  | true => w

private theorem up2F (x w z : List Bool) : update (st2 x w) false z = st2 z w := by
  funext k; cases k <;> rfl

private theorem up2T (x w z : List Bool) : update (st2 x w) true z = st2 x z := by
  funext k; cases k <;> rfl

private theorem sameLen_run : ∀ (x w : List Bool) (v : Bool),
    ∃ v' S, RunLe sameLenProg (x.length + w.length + 1)
      ⟨some 0, v, st2 x w⟩ ⟨some (if decide (x.length = w.length) then 1 else 2), v', S⟩
  | [], [], v =>
      ⟨true, st2 [] [], (Run.single (by simp [sameLenProg, TM2.stepAux, st2])).le (by simp)⟩
  | [], b :: w, v =>
      ⟨false, st2 [] (b :: w), (Run.single (by simp [sameLenProg, TM2.stepAux, st2])).le (by simp)⟩
  | a :: x, [], v =>
      ⟨false, st2 (a :: x) [], (Run.single (by simp [sameLenProg, TM2.stepAux, st2])).le (by simp)⟩
  | a :: x, b :: w, v => by
      obtain ⟨v', S, hr⟩ := sameLen_run x w true
      have hs : Run sameLenProg 1 ⟨some 0, v, st2 (a :: x) (b :: w)⟩ ⟨some 0, true, st2 x w⟩ := by
        apply Run.single
        simp [sameLenProg, TM2.stepAux, st2, up2F, up2T]
      refine ⟨v', S, ?_⟩
      simpa only [List.length_cons, Nat.succ.injEq] using
        ((hs.le le_rfl).trans hr).mono (by omega)

private abbrev sameLenComp : Host.Comp where
  K := Bool
  Γ := fun _ => Bool
  L := Fin 3
  prog := sameLenProg
  ks := [false, true]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem polySameLen :
    IsPolyTime (fun q : List Bool × List Bool => decide (q.1.length = q.2.length)) := by
  apply Host.isPolyTime_verifier (c := sameLenComp) (cX := false) (cW := true)
    (gX := id) (gW := id) (start := 0) (yes := 1) (no := 2)
    (fun x w => decide (x.length = w.length)) (Polynomial.X + 1)
    (by decide) (by decide) rfl rfl
  intro x w
  have he : update (update (fun _ : Bool => ([] : List Bool)) false (x.map id)) true (w.map id) =
      st2 x w := by
    funext k; cases k <;> simp [st2]
  rw [he]
  obtain ⟨v', S, hr⟩ := sameLen_run x w false
  exact ⟨v', S, hr.mono (by simp)⟩

private def eligOk : List Bool → List Bool → Bool
  | [], [] => true
  | h1 :: h2 :: es, b :: bs => (if b then h2 else h1) && eligOk es bs
  | _, _ => false

private def eligProg : Fin 3 → TM2.Stmt (fun _ : Bool => Bool) (Fin 3) Bool
  | 0 => .peek false (fun _ o => o.isNone) <| .branch id
      (.peek true (fun _ o => o.isNone) <| .branch id (.goto fun _ => 1) (.goto fun _ => 2))
      (.peek true (fun _ o => o.isNone) <| .branch id (.goto fun _ => 2)
        (.pop true (fun _ o => o.getD false) <| .branch id
          (.pop false (fun s _ => s) <| .peek false (fun _ o => o.isNone) <| .branch id
            (.goto fun _ => 2)
            (.pop false (fun _ o => o.getD false) <| .branch id
              (.goto fun _ => 0) (.goto fun _ => 2)))
          (.pop false (fun _ o => o.getD false) <| .branch id
            (.peek false (fun _ o => o.isNone) <| .branch id
              (.goto fun _ => 2)
              (.pop false (fun s _ => s) <| .goto fun _ => 0))
            (.goto fun _ => 2))))
  | _ => .halt

private theorem elig_run : ∀ (e a : List Bool) (v : Bool),
    ∃ v' S, RunLe eligProg (e.length + a.length + 1)
      ⟨some 0, v, st2 e a⟩ ⟨some (if eligOk e a then 1 else 2), v', S⟩
  | [], [], v =>
      ⟨true, st2 [] [], (Run.single (by simp [eligProg, TM2.stepAux, st2, eligOk])).le (by simp)⟩
  | [], b :: a, v =>
      ⟨false, st2 [] (b :: a),
        (Run.single (by simp [eligProg, TM2.stepAux, st2, eligOk])).le (by simp)⟩
  | c :: e, [], v =>
      ⟨true, st2 (c :: e) [],
        (Run.single (by simp [eligProg, TM2.stepAux, st2, eligOk])).le (by simp)⟩
  | [h1], b :: a, v => by
      cases b with
      | true =>
        refine ⟨true, st2 [] a, (Run.single ?_).le (by simp)⟩
        simp [eligProg, TM2.stepAux, st2, up2F, up2T, eligOk]
      | false =>
        cases h1 with
        | true =>
          refine ⟨true, st2 [] a, (Run.single ?_).le (by simp)⟩
          simp [eligProg, TM2.stepAux, st2, up2F, up2T, eligOk]
        | false =>
          refine ⟨false, st2 [] a, (Run.single ?_).le (by simp)⟩
          simp [eligProg, TM2.stepAux, st2, up2F, up2T, eligOk]
  | h1 :: h2 :: es, b :: a, v => by
      cases b with
      | true =>
        cases h2 with
        | false =>
          refine ⟨false, st2 es a, (Run.single ?_).le (by simp)⟩
          simp [eligProg, TM2.stepAux, st2, up2F, up2T, eligOk]
        | true =>
          obtain ⟨v', S, hr⟩ := elig_run es a true
          have hs : Run eligProg 1 ⟨some 0, v, st2 (h1 :: true :: es) (true :: a)⟩
              ⟨some 0, true, st2 es a⟩ := by
            apply Run.single
            simp [eligProg, TM2.stepAux, st2, up2F, up2T]
          refine ⟨v', S, ?_⟩
          simpa [eligOk] using ((hs.le le_rfl).trans hr).mono (by omega)
      | false =>
        cases h1 with
        | false =>
          refine ⟨false, st2 (h2 :: es) a, (Run.single ?_).le (by simp)⟩
          simp [eligProg, TM2.stepAux, st2, up2F, up2T, eligOk]
        | true =>
          obtain ⟨v', S, hr⟩ := elig_run es a false
          have hs : Run eligProg 1 ⟨some 0, v, st2 (true :: h2 :: es) (false :: a)⟩
              ⟨some 0, false, st2 es a⟩ := by
            apply Run.single
            simp [eligProg, TM2.stepAux, st2, up2F, up2T]
          refine ⟨v', S, ?_⟩
          simpa [eligOk] using ((hs.le le_rfl).trans hr).mono (by omega)

private abbrev eligComp : Host.Comp where
  K := Bool
  Γ := fun _ => Bool
  L := Fin 3
  prog := eligProg
  ks := [false, true]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem polyEligOk :
    IsPolyTime (fun q : List Bool × List Bool => eligOk q.1 q.2) := by
  apply Host.isPolyTime_verifier (c := eligComp) (cX := false) (cW := true)
    (gX := id) (gW := id) (start := 0) (yes := 1) (no := 2)
    eligOk (Polynomial.X + 1) (by decide) (by decide) rfl rfl
  intro e a
  have he : update (update (fun _ : Bool => ([] : List Bool)) false (e.map id)) true (a.map id) =
      st2 e a := by
    funext k; cases k <;> simp [st2]
  rw [he]
  obtain ⟨v', S, hr⟩ := elig_run e a false
  exact ⟨v', S, hr.mono (by simp)⟩

private theorem eligOk_jobs (jobs : List (List (ℕ × List ℕ))) (a : List Bool) :
    eligOk (jobs.map fun job =>
      [(job.headD (0, [])).2.any (· == 1), (job.headD (0, [])).2.any (· == 2)]).flatten a = true ↔
      a.length = jobs.length ∧
        ∀ j : Fin jobs.length,
          (if a.getD j false then 2 else 1) ∈ ((jobs.get j).headD (0, [])).2 := by
  induction jobs generalizing a with
  | nil =>
    cases a <;> simp [eligOk]
  | cons job jobs ih =>
    cases a with
    | nil => simp [eligOk]
    | cons b bs =>
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append, eligOk,
        Bool.and_eq_true, ih bs, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨hb, hl, hall⟩
        refine ⟨hl, fun j => ?_⟩
        refine Fin.cases ?_ (fun j' => ?_) j
        · cases b <;> simpa [List.any_eq_true] using hb
        · simpa using hall j'
      · rintro ⟨hl, hall⟩
        refine ⟨?_, hl, fun j' => by simpa using hall j'.succ⟩
        have h0 := hall ⟨0, Nat.succ_pos _⟩
        cases b <;> simpa [List.any_eq_true] using h0

end TwoStack

/-! ### Section 4: Machine-masked Flow-Shop row builder (`maskRows`) -/

section MaskRows

private def maskKeep : List Bool → List Bool × Option (List Bool)
  | [] => ([], none)
  | false :: r => ([true, false, false], some r)
  | [true] => ([], none)
  | true :: b :: r =>
      let res := maskKeep r
      ([true, true, true, b] ++ res.1, res.2)

private def maskSkip : List Bool → List Bool × Option (List Bool)
  | [] => ([], none)
  | false :: r => ([true, false, false], some r)
  | [true] => ([], none)
  | true :: _ :: r => maskSkip r

private def maskLoop (mach : Bool) (nums : List Bool) : List Bool → List Bool
  | [] => []
  | a :: bits =>
      let res := if a == mach then maskKeep nums else maskSkip nums
      match res.2 with
      | none => res.1
      | some nums' => res.1 ++ maskLoop mach nums' bits

private def maskRowsRaw (mach : Bool) (raw : List Bool) : List Bool :=
  match undelimit raw with
  | none => []
  | some (nums, bits) => maskLoop mach nums bits

private def maskProg (mach : Bool) : Fin 7 → TM2.Stmt (fun _ : Fin 5 => Bool) (Fin 7) Bool
  | 0 => Block.read 0 1 some id 0 1 5
  | 1 => moveB 1 2 some id 1 2
  | 2 => .peek 0 (fun _ o => o.isSome) <| .branch id
      (.pop 0 (fun _ o => o.getD false == mach) <| .branch id
        (.goto fun _ => 3) (.goto fun _ => 4))
      (.goto fun _ => 5)
  | 3 => .peek 2 (fun _ o => o.isSome) <| .branch id
      (.pop 2 (fun _ o => o.getD false) <| .branch id
        (.peek 2 (fun _ o => o.isSome) <| .branch id
          (.pop 2 (fun _ o => o.getD false) <|
            .push 3 (fun _ => true) <| .push 3 (fun _ => true) <| .push 3 (fun _ => true) <|
              .push 3 id <| .goto fun _ => 3)
          (.goto fun _ => 5))
        (.push 3 (fun _ => true) <| .push 3 (fun _ => false) <| .push 3 (fun _ => false) <|
          .goto fun _ => 2))
      (.goto fun _ => 5)
  | 4 => .peek 2 (fun _ o => o.isSome) <| .branch id
      (.pop 2 (fun _ o => o.getD false) <| .branch id
        (.peek 2 (fun _ o => o.isSome) <| .branch id
          (.pop 2 (fun s _ => s) <| .goto fun _ => 4)
          (.goto fun _ => 5))
        (.push 3 (fun _ => true) <| .push 3 (fun _ => false) <| .push 3 (fun _ => false) <|
          .goto fun _ => 2))
      (.goto fun _ => 5)
  | 5 => moveB 3 4 some id 5 6
  | _ => .halt

private def st5 (a b c d e : List Bool) : Fin 5 → List Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

private theorem up5 (a b c d e z : List Bool) (k : Fin 5) :
    update (st5 a b c d e) k z =
      st5 (if k = 0 then z else a) (if k = 1 then z else b)
        (if k = 2 then z else c) (if k = 3 then z else d) (if k = 4 then z else e) := by
  funext j; fin_cases k <;> fin_cases j <;> rfl

private theorem maskKeep_run (mach : Bool) (bits outR : List Bool) :
    ∀ (nums : List Bool) (v : Bool),
      ∃ v' rem,
        RunLe (maskProg mach) (nums.length - (maskKeep nums).2.elim 0 List.length + 1)
          ⟨some 3, v, st5 bits [] nums outR []⟩
          ⟨some (if (maskKeep nums).2.isSome then 2 else 5), v',
            st5 bits [] rem ((maskKeep nums).1.reverse ++ outR) []⟩ ∧
        (∀ r, (maskKeep nums).2 = some r → rem = r ∧ r.length < nums.length) ∧
        (maskKeep nums).1.length ≤ 4 * (nums.length - (maskKeep nums).2.elim 0 List.length) + 3
  | [], v =>
      ⟨false, [], (Run.single (by simp [maskProg, TM2.stepAux, st5, maskKeep])).le (by simp),
        by simp [maskKeep], by simp [maskKeep]⟩
  | false :: r, v => by
      refine ⟨false, r, (Run.single ?_).le (by simp [maskKeep]), ?_, by simp [maskKeep]⟩
      · simp [maskProg, TM2.stepAux, st5, up5, maskKeep]
      · simp [maskKeep]
  | [true], v => by
      refine ⟨false, [], (Run.single ?_).le (by simp [maskKeep]), by simp [maskKeep],
        by simp [maskKeep]⟩
      simp [maskProg, TM2.stepAux, st5, up5, maskKeep]
  | true :: b :: r, v => by
      obtain ⟨v', rem, hr, hrem, hlen⟩ :=
        maskKeep_run mach bits (b :: true :: true :: true :: outR) r b
      have hs : Run (maskProg mach) 1 ⟨some 3, v, st5 bits [] (true :: b :: r) outR []⟩
          ⟨some 3, b, st5 bits [] r (b :: true :: true :: true :: outR) []⟩ := by
        apply Run.single
        simp [maskProg, TM2.stepAux, st5, up5]
      have h2eq : (maskKeep (true :: b :: r)).2 = (maskKeep r).2 := rfl
      have hlen_sub : r.length - (maskKeep r).2.elim 0 List.length + 2 ≤
          (true :: b :: r).length - (maskKeep r).2.elim 0 List.length := by
        cases h2 : (maskKeep r).2 with
        | none => simp
        | some r' =>
          have hlt := (hrem r' h2).2
          simp only [Option.elim_some, List.length_cons]
          omega
      refine ⟨v', rem, ?_, ?_, ?_⟩
      · simp only [maskKeep, List.reverse_append, List.append_assoc] at hr ⊢
        exact ((hs.le le_rfl).trans hr).mono (by omega)
      · intro r' hr'
        obtain ⟨rfl, hlt⟩ := hrem r' hr'
        exact ⟨rfl, by simp; omega⟩
      · simp only [maskKeep, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        cases h2 : (maskKeep r).2 with
        | none => simp only [h2, Option.elim_none] at hlen ⊢; omega
        | some r' =>
          have hlt := (hrem r' h2).2
          simp only [h2, Option.elim_some] at hlen ⊢
          omega

private theorem maskSkip_run (mach : Bool) (bits outR : List Bool) :
    ∀ (nums : List Bool) (v : Bool),
      ∃ v' rem,
        RunLe (maskProg mach) (nums.length - (maskSkip nums).2.elim 0 List.length + 1)
          ⟨some 4, v, st5 bits [] nums outR []⟩
          ⟨some (if (maskSkip nums).2.isSome then 2 else 5), v',
            st5 bits [] rem ((maskSkip nums).1.reverse ++ outR) []⟩ ∧
        (∀ r, (maskSkip nums).2 = some r → rem = r ∧ r.length < nums.length) ∧
        (maskSkip nums).1.length ≤ 3
  | [], v =>
      ⟨false, [], (Run.single (by simp [maskProg, TM2.stepAux, st5, maskSkip])).le (by simp),
        by simp [maskSkip], by simp [maskSkip]⟩
  | false :: r, v => by
      refine ⟨false, r, (Run.single ?_).le (by simp [maskSkip]), ?_, by simp [maskSkip]⟩
      · simp [maskProg, TM2.stepAux, st5, up5, maskSkip]
      · simp [maskSkip]
  | [true], v => by
      refine ⟨false, [], (Run.single ?_).le (by simp [maskSkip]), by simp [maskSkip],
        by simp [maskSkip]⟩
      simp [maskProg, TM2.stepAux, st5, up5, maskSkip]
  | true :: b :: r, v => by
      obtain ⟨v', rem, hr, hrem, hlen⟩ := maskSkip_run mach bits outR r true
      have hs : Run (maskProg mach) 1 ⟨some 4, v, st5 bits [] (true :: b :: r) outR []⟩
          ⟨some 4, true, st5 bits [] r outR []⟩ := by
        apply Run.single
        simp [maskProg, TM2.stepAux, st5, up5]
      have hlen_sub : r.length - (maskSkip r).2.elim 0 List.length + 2 ≤
          (true :: b :: r).length - (maskSkip r).2.elim 0 List.length := by
        cases h2 : (maskSkip r).2 with
        | none => simp
        | some r' =>
          have hlt := (hrem r' h2).2
          simp only [Option.elim_some, List.length_cons]
          omega
      refine ⟨v', rem, ?_, ?_, hlen⟩
      · simp only [maskSkip] at hr ⊢
        exact ((hs.le le_rfl).trans hr).mono (by omega)
      · intro r' hr'
        obtain ⟨rfl, hlt⟩ := hrem r' hr'
        exact ⟨rfl, by simp; omega⟩

private theorem maskLoop_run (mach : Bool) :
    ∀ (bits nums outR : List Bool) (v : Bool),
      ∃ v' S,
        RunLe (maskProg mach) (nums.length + 2 * bits.length + 1)
          ⟨some 2, v, st5 bits [] nums outR []⟩ ⟨some 5, v', S⟩ ∧
        S 3 = (maskLoop mach nums bits).reverse ++ outR ∧ S 4 = [] ∧
        (maskLoop mach nums bits).length ≤ 4 * nums.length + 3 * bits.length
  | [], nums, outR, v =>
      ⟨false, st5 [] [] nums outR [],
        (Run.single (by simp [maskProg, TM2.stepAux, st5])).le (by simp),
        by simp [st5, maskLoop], rfl, by simp [maskLoop]⟩
  | a :: bits, nums, outR, v => by
      have hs : Run (maskProg mach) 1 ⟨some 2, v, st5 (a :: bits) [] nums outR []⟩
          ⟨some (if a == mach then 3 else 4), a == mach, st5 bits [] nums outR []⟩ := by
        apply Run.single
        cases h : (a == mach) <;> simp [maskProg, TM2.stepAux, st5, up5, h]
      by_cases hm : a == mach
      · simp only [hm, ↓reduceIte] at hs
        obtain ⟨v₁, rem, h1, hrem, hl1⟩ := maskKeep_run mach bits outR nums true
        cases h2 : (maskKeep nums).2 with
        | none =>
          simp only [h2, Option.isSome_none, Option.elim_none, Bool.false_eq_true,
            ↓reduceIte] at h1 hl1
          refine ⟨v₁, st5 bits [] rem ((maskKeep nums).1.reverse ++ outR) [], ?_, ?_, rfl, ?_⟩
          · exact ((hs.le le_rfl).trans h1).mono (by simp; omega)
          · simp [st5, maskLoop, hm, h2]
          · simp only [maskLoop, hm, ↓reduceIte, h2, List.length_cons]; omega
        | some nums' =>
          obtain ⟨hreq, hlt⟩ := hrem nums' h2
          subst rem
          simp only [h2, Option.isSome_some, Option.elim_some, ↓reduceIte] at h1 hl1
          obtain ⟨v', S, h3, hs3, hs4, hl3⟩ :=
            maskLoop_run mach bits nums' ((maskKeep nums).1.reverse ++ outR) v₁
          refine ⟨v', S, ?_, ?_, hs4, ?_⟩
          · exact (((hs.le le_rfl).trans h1).trans h3).mono (by simp; omega)
          · simpa [maskLoop, hm, ↓reduceIte, h2, List.reverse_append, List.append_assoc] using hs3
          · simp only [maskLoop, hm, ↓reduceIte, h2, List.length_append, List.length_cons]; omega
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hs
        obtain ⟨v₁, rem, h1, hrem, hl1⟩ := maskSkip_run mach bits outR nums false
        cases h2 : (maskSkip nums).2 with
        | none =>
          simp only [h2, Option.isSome_none, Option.elim_none, Bool.false_eq_true, ↓reduceIte] at h1
          refine ⟨v₁, st5 bits [] rem ((maskSkip nums).1.reverse ++ outR) [], ?_, ?_, rfl, ?_⟩
          · exact ((hs.le le_rfl).trans h1).mono (by simp; omega)
          · simp [st5, maskLoop, hm, h2]
          · simp only [maskLoop, hm, Bool.false_eq_true, ↓reduceIte, h2, List.length_cons]; omega
        | some nums' =>
          obtain ⟨hreq, hlt⟩ := hrem nums' h2
          subst rem
          simp only [h2, Option.isSome_some, Option.elim_some, ↓reduceIte] at h1
          obtain ⟨v', S, h3, hs3, hs4, hl3⟩ :=
            maskLoop_run mach bits nums' ((maskSkip nums).1.reverse ++ outR) v₁
          refine ⟨v', S, ?_, ?_, hs4, ?_⟩
          · exact (((hs.le le_rfl).trans h1).trans h3).mono (by simp; omega)
          · simpa [maskLoop, hm, Bool.false_eq_true, ↓reduceIte, h2, List.reverse_append,
              List.append_assoc] using hs3
          · simp only [maskLoop, hm, Bool.false_eq_true, ↓reduceIte, h2, List.length_append,
              List.length_cons]
            omega

private abbrev maskComp (mach : Bool) : Host.Comp where
  K := Fin 5
  Γ := fun _ => Bool
  L := Fin 7
  prog := maskProg mach
  ks := [0, 1, 2, 3, 4]
  ks_nodup := by decide
  mem_ks := by decide

private theorem polyMaskRowsRaw (mach : Bool) : IsPolyTime (maskRowsRaw mach) := by
  apply Host.isPolyTime_reduction (c := maskComp mach) (cX := 0) (cO := 4)
    (gX := id) (start := 0) (done := 6) (Equiv.refl Bool) (maskRowsRaw mach)
    (Polynomial.C 10 * Polynomial.X + Polynomial.C 10) rfl
  intro raw
  have hinit : update (fun _ : Fin 5 => ([] : List Bool)) 0 (raw.map id) = st5 raw [] [] [] [] := by
    funext k; fin_cases k <;> simp [st5]
  rw [hinit]
  cases hu : undelimit raw with
  | none =>
    have hclean : ∀ (inp : List Bool) (v : Bool) (b : List Bool), undelimit inp = none →
        ∃ v' S', RunLe (maskProg mach) (inp.length + 1)
          ⟨some 0, v, st5 inp b [] [] []⟩ ⟨some 5, v', S'⟩ ∧ S' 3 = [] ∧ S' 4 = [] := by
      intro inp
      induction inp using undelimit.induct with
      | case1 r => intro _ _ h; simp [undelimit] at h
      | case2 c r ih =>
        intro v b h
        have hr : undelimit r = none := by simpa [undelimit] using h
        have hs : Run (maskProg mach) 1 ⟨some 0, v, st5 (true :: c :: r) b [] [] []⟩
            ⟨some 0, c, st5 r (c :: b) [] [] []⟩ := by
          apply Run.single
          simp [maskProg, Block.read, TM2.stepAux, isBit, bitOf, st5, up5]
        obtain ⟨v', S', hr', h3, h4⟩ := ih c (c :: b) hr
        exact ⟨v', S', ((hs.le le_rfl).trans hr').mono (by simp; omega), h3, h4⟩
      | case3 inp h1' h2' =>
        intro v b _
        have hinp : inp = [] ∨ inp = [true] := by
          cases inp with
          | nil => exact Or.inl rfl
          | cons c inp =>
            cases c
            · exact (h1' inp rfl).elim
            · cases inp with
              | nil => exact Or.inr rfl
              | cons d inp => exact (h2' d inp rfl).elim
        rcases hinp with rfl | rfl
        · refine ⟨false, st5 [] b [] [] [], (Run.single ?_).le (by simp), rfl, rfl⟩
          simp [maskProg, Block.read, TM2.stepAux, isBit, bitOf, st5]
        · refine ⟨false, st5 [] b [] [] [], (Run.single ?_).le (by simp), rfl, rfl⟩
          simp [maskProg, Block.read, TM2.stepAux, isBit, bitOf, st5, up5]
    obtain ⟨v', S', h1', h3, h4⟩ := hclean raw false [] hu
    obtain ⟨v₂, S₂, h2, _, h24, _⟩ := moveB_run (M := maskProg mach) (self := 5) (next := 6)
      (a := (3 : Fin 5)) (b := 4) (d := some) (g := id) rfl (by decide) [] [] [] v' S'
      (by simp [h3]) rfl rfl
    refine ⟨v₂, S₂, (h1'.trans (h2.le le_rfl)).mono (by simp; omega), ?_⟩
    simp [maskRowsRaw, hu, h24, h4]
  | some pr =>
    obtain ⟨nums, bits⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [he]
    obtain ⟨S₁, h1, h10, h11, h1k⟩ := Block.run_delimit (M := maskProg mach) (a := (0 : Fin 5))
      (b := 1) (self := 0) (good := 1) (bad := 5) (d := some) (g := id) rfl (by decide) id
      (fun _ => rfl) nums bits false (st5 (delimit nums ++ bits) [] [] [] []) (by simp [st5])
    have eS₁ : S₁ = st5 bits nums.reverse [] [] [] := by
      funext k; fin_cases k
      · exact h10
      · simpa [st5] using h11
      · exact h1k 2 (by decide) (by decide)
      · exact h1k 3 (by decide) (by decide)
      · exact h1k 4 (by decide) (by decide)
    rw [eS₁] at h1
    obtain ⟨v₂, S₂, h2, h21, h22, h2k⟩ := moveB_run (M := maskProg mach) (self := 1) (next := 2)
      (a := (1 : Fin 5)) (b := 2) (d := some) (g := id) rfl (by decide)
      nums.reverse nums.reverse [] false (st5 bits nums.reverse [] [] []) (by simp [st5]) rfl rfl
    have eS₂ : S₂ = st5 bits [] nums [] [] := by
      funext k; fin_cases k
      · exact h2k 0 (by decide) (by decide)
      · exact h21
      · simpa [st5] using h22
      · exact h2k 3 (by decide) (by decide)
      · exact h2k 4 (by decide) (by decide)
    rw [eS₂, List.length_reverse] at h2
    obtain ⟨v₃, S₃, h3, h33, h34, hlen⟩ := maskLoop_run mach bits nums [] v₂
    simp only [List.append_nil] at h33
    let out := maskLoop mach nums bits
    obtain ⟨v₄, S₄, h4, _, h44, _⟩ := moveB_run (M := maskProg mach) (self := 5) (next := 6)
      (a := (3 : Fin 5)) (b := 4) (d := some) (g := id) rfl (by decide)
      out.reverse out.reverse [] v₃ S₃ (by simp [h33, out]) rfl rfl
    refine ⟨v₄, S₄, (((h1.trans h2).le le_rfl).trans h3 |>.trans (h4.le le_rfl)).mono ?_, ?_⟩
    · simp only [List.length_append, length_delimit, List.length_reverse, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, out]
      omega
    · simp [maskRowsRaw, undelimit_delimit, h44, h34, out]

private theorem maskKeep_delimit (u r : List Bool) :
    maskKeep (delimit u ++ r) = (delimit (delimit u), some r) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [delimit, maskKeep, ih]

private theorem maskSkip_delimit (u r : List Bool) :
    maskSkip (delimit u ++ r) = (delimit (delimit []), some r) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [delimit, maskSkip, ih]

private theorem bitEncode_cons_singleton (n : ℕ) (rows : List (List ℕ)) :
    bitEncode ([n] :: rows) = delimit (delimit (encodeNat n)) ++ bitEncode rows := by
  change delimit (delimit (encodeNat n) ++ []) ++ bitEncode rows = _
  simp

private theorem maskLoop_of_list (mach : Bool) (ns : List ℕ) (bits : List Bool)
    (hl : bits.length = ns.length) :
    maskLoop mach (ns.flatMap fun a => delimit (encodeNat a)) bits =
      bitEncode (List.zipWith (fun n a => [if a == mach then n else 0]) ns bits) := by
  induction ns generalizing bits with
  | nil =>
    cases bits with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons n ns ih =>
    cases bits with
    | nil => simp at hl
    | cons b bits =>
      simp only [List.flatMap_cons, maskLoop, List.zipWith_cons_cons]
      have hsub : bits.length = ns.length := by simp at hl; omega
      by_cases hm : b == mach
      · simp only [hm, ↓reduceIte, maskKeep_delimit, ih bits hsub, bitEncode_cons_singleton]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, maskSkip_delimit, ih bits hsub,
          bitEncode_cons_singleton, TM2Recursive.encodeNat_zero]

private theorem maskRowsRaw_of_list (mach : Bool) (ns : List ℕ) (bits : List Bool)
    (hl : bits.length = ns.length) :
    maskRowsRaw mach (delimit (ns.flatMap fun a => delimit (encodeNat a)) ++ bits) =
      bitEncode (List.zipWith (fun n a => [if a == mach then n else 0]) ns bits) := by
  simp [maskRowsRaw, undelimit_delimit, maskLoop_of_list mach ns bits hl]

end MaskRows

/-! ### Section 5: Shift-and-expand product builder (`expandProducts`) -/

section ExpandProducts

private def shiftNE (curV : List Bool) : List Bool :=
  if curV.isEmpty then [] else false :: curV

private def expandW : List Bool → List Bool → List Bool × Option (List Bool)
  | [], _ => ([], none)
  | false :: w', _ => ([], some w')
  | [true], _ => ([], none)
  | true :: b :: w', curV =>
      let em := if b && !curV.isEmpty then delimit curV else []
      let r := expandW w' (shiftNE curV)
      (em ++ r.1, r.2)

private def expandConsumed : List Bool → ℕ
  | [] => 0
  | false :: _ => 1
  | [true] => 1
  | true :: _ :: w' => 2 + expandConsumed w'

private theorem expandConsumed_le (w : List Bool) : expandConsumed w ≤ w.length := by
  induction w using expandConsumed.induct with
  | case1 => simp [expandConsumed]
  | case2 _ => simp [expandConsumed]
  | case3 => simp [expandConsumed]
  | case4 _ w' ih => simp [expandConsumed]; omega

private theorem expandW_some_len (w curV w' : List Bool) (h : (expandW w curV).2 = some w') :
    w'.length + expandConsumed w = w.length ∧ 1 ≤ expandConsumed w := by
  induction w using expandConsumed.induct generalizing curV with
  | case1 => simp [expandW] at h
  | case2 r =>
      simp only [expandW, Option.some.injEq] at h
      subst h
      simp [expandConsumed]
  | case3 => simp [expandW] at h
  | case4 c r ih =>
      simp only [expandW] at h
      obtain ⟨h1, h2⟩ := ih (shiftNE curV) h
      simp only [expandConsumed, List.length_cons]
      omega

private theorem undelimit_lt' {x p r : List Bool} (h : undelimit x = some (p, r)) :
    r.length < x.length := by
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h]
  simp only [List.length_append, length_delimit]
  omega

private def expandJobs (W V : List Bool) : List Bool :=
  match W with
  | [] => []
  | b :: w' =>
    match _h : undelimit V with
    | none => []
    | some (v, V') =>
      let r := expandW (b :: w') v
      match r.2 with
      | none => r.1
      | some W' => r.1 ++ expandJobs W' V'
termination_by V.length
decreasing_by exact undelimit_lt' _h

private theorem expandJobs_nil (V : List Bool) : expandJobs [] V = [] := by
  rw [expandJobs]

private theorem expandJobs_cons_none (b : Bool) (w' V : List Bool) (hu : undelimit V = none) :
    expandJobs (b :: w') V = [] := by
  rw [expandJobs]; split
  · rfl
  · rename_i h; rw [hu] at h; cases h

private theorem expandJobs_cons_some (b : Bool) (w' V v V' : List Bool)
    (hu : undelimit V = some (v, V')) :
    expandJobs (b :: w') V =
      match (expandW (b :: w') v).2 with
      | none => (expandW (b :: w') v).1
      | some W' => (expandW (b :: w') v).1 ++ expandJobs W' V' := by
  rw [expandJobs]; split
  · rename_i h; rw [hu] at h; cases h
  · rename_i v₁ V₁ h; rw [hu] at h; cases h; rfl

private def expandProductsRaw (raw : List Bool) : List Bool :=
  match undelimit raw with
  | none => []
  | some (W, V) => expandJobs W V

private def expProg : Fin 12 → TM2.Stmt (fun _ : Fin 6 => Bool) (Fin 12) Bool
  | 0 => Block.read 0 3 some id 0 1 9
  | 1 => moveB 3 1 some id 1 2
  | 2 => .peek 1 (fun _ o => o.isSome) <| .branch id (.goto fun _ => 3) (.goto fun _ => 9)
  | 3 => Block.read 0 3 some id 3 4 9
  | 4 => moveB 3 2 some id 4 5
  | 5 => .peek 1 (fun _ o => o.isSome) <| .branch id
      (.pop 1 (fun _ o => o.getD false) <| .branch id
        (.peek 1 (fun _ o => o.isSome) <| .branch id
          (.pop 1 (fun _ o => o.getD false) <| .branch id
            (.peek 2 (fun _ o => o.isSome) <| .branch id (.goto fun _ => 6) (.goto fun _ => 5))
            (.peek 2 (fun _ o => o.isSome) <| .branch id
              (.push 2 (fun _ => false) <| .goto fun _ => 5) (.goto fun _ => 5)))
          (.goto fun _ => 9))
        (.goto fun _ => 8))
      (.goto fun _ => 9)
  | 6 => .peek 2 (fun _ o => o.isSome) <| .branch id
      (.pop 2 (fun _ o => o.getD false) <| .push 3 id <|
        .push 4 (fun _ => true) <| .push 4 id <| .goto fun _ => 6)
      (.push 4 (fun _ => false) <| .goto fun _ => 7)
  | 7 => moveB 3 2 some id 7 10
  | 8 => cleanS [2] 8 2
  | 9 => moveB 4 5 some id 9 11
  | 10 => .push 2 (fun _ => false) (.goto fun _ => 5)
  | _ => .halt

private def st6 (a b c d e f : List Bool) : Fin 6 → List Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private theorem up6 (a b c d e f z : List Bool) (k : Fin 6) :
    update (st6 a b c d e f) k z =
      st6 (if k = 0 then z else a) (if k = 1 then z else b)
        (if k = 2 then z else c) (if k = 3 then z else d)
        (if k = 4 then z else e) (if k = 5 then z else f) := by
  funext j; fin_cases k <;> fin_cases j <;> rfl

private theorem emitV_run (V W : List Bool) :
    ∀ (curV tmp outR : List Bool) (v : Bool),
      ∃ v', Run expProg (curV.length + 1)
        ⟨some 6, v, st6 V W curV tmp outR []⟩
        ⟨some 7, v', st6 V W [] (curV.reverse ++ tmp) ((delimit curV).reverse ++ outR) []⟩
  | [], tmp, outR, v => by
      refine ⟨false, Run.single ?_⟩
      simp [expProg, TM2.stepAux, st6, up6, delimit]
  | c :: curV, tmp, outR, v => by
      obtain ⟨v', hr⟩ := emitV_run V W curV (c :: tmp) (c :: true :: outR) c
      have hs : Run expProg 1 ⟨some 6, v, st6 V W (c :: curV) tmp outR []⟩
          ⟨some 6, c, st6 V W curV (c :: tmp) (c :: true :: outR) []⟩ := by
        apply Run.single
        simp [expProg, TM2.stepAux, st6, up6]
      refine ⟨v', ?_⟩
      simpa only [delimit, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append, List.length_cons] using (hs.trans hr).of_eq (by omega)

private theorem emitRestoreShift_run (V W curV outR : List Bool) (v : Bool) :
    ∃ v', Run expProg (2 * curV.length + 3)
      ⟨some 6, v, st6 V W curV [] outR []⟩
      ⟨some 5, v', st6 V W (false :: curV) [] ((delimit curV).reverse ++ outR) []⟩ := by
  obtain ⟨v₁, h1⟩ := emitV_run V W curV [] outR v
  simp only [List.append_nil] at h1
  obtain ⟨v₂, S₂, h2, h23, h22, h2k⟩ := moveB_run (M := expProg) (self := 7) (next := 10)
    (a := (3 : Fin 6)) (b := 2) (d := some) (g := id) rfl (by decide)
    curV.reverse curV.reverse [] v₁
    (st6 V W [] curV.reverse ((delimit curV).reverse ++ outR) []) (by simp [st6]) rfl rfl
  have eS₂ : S₂ = st6 V W curV [] ((delimit curV).reverse ++ outR) [] := by
    funext k; fin_cases k
    · exact h2k 0 (by decide) (by decide)
    · exact h2k 1 (by decide) (by decide)
    · simpa [st6] using h22
    · exact h23
    · exact h2k 4 (by decide) (by decide)
    · exact h2k 5 (by decide) (by decide)
  rw [eS₂, List.length_reverse] at h2
  have h3 : Run expProg 1
      ⟨some 10, v₂, st6 V W curV [] ((delimit curV).reverse ++ outR) []⟩
      ⟨some 5, v₂, st6 V W (false :: curV) [] ((delimit curV).reverse ++ outR) []⟩ := by
    apply Run.single
    simp [expProg, TM2.stepAux, st6, up6]
  exact ⟨v₂, ((h1.trans h2).trans h3).of_eq (by omega)⟩

private theorem expandW_run (M : ℕ) (V : List Bool) :
    ∀ (w curV outR : List Bool) (v : Bool),
      curV.length + w.length ≤ M →
      ∃ v' S,
        RunLe expProg (expandConsumed w * (2 * M + 7) + 1)
          ⟨some 5, v, st6 V w curV [] outR []⟩
          ⟨some (if (expandW w curV).2.isSome then 2 else 9), v', S⟩ ∧
        S 4 = (expandW w curV).1.reverse ++ outR ∧ S 5 = [] ∧
        (∀ w', (expandW w curV).2 = some w' →
          S = st6 V w' [] [] ((expandW w curV).1.reverse ++ outR) []) ∧
        (expandW w curV).1.length ≤ expandConsumed w * (2 * M + 1)
  | [], curV, outR, v, _ =>
      ⟨false, st6 V [] curV [] outR [],
        (Run.single (by simp [expProg, TM2.stepAux, st6, expandW])).le (by simp),
        by simp [st6, expandW], rfl, by simp [expandW], by simp [expandW]⟩
  | false :: w', curV, outR, v, hM => by
      have hs : Run expProg 1 ⟨some 5, v, st6 V (false :: w') curV [] outR []⟩
          ⟨some 8, false, st6 V w' curV [] outR []⟩ := by
        apply Run.single
        simp [expProg, TM2.stepAux, st6, up6]
      have hc := clean_run (M := expProg) (ks := [(2 : Fin 6)]) (self := 8) (next := 2)
        rfl (by simp) curV.length false (st6 V w' curV [] outR []) (by simp [st6])
      have eS : (fun k => if k ∈ [(2 : Fin 6)] then [] else st6 V w' curV [] outR [] k) =
          st6 V w' [] [] outR [] := by
        funext k; fin_cases k <;> simp [st6]
      rw [eS] at hc
      refine ⟨false, st6 V w' [] [] outR [], ?_, by simp [st6, expandW], rfl,
        by simp [expandW], by simp [expandW]⟩
      simp only [expandW, Option.isSome_some, ↓reduceIte]
      exact ((hs.le le_rfl).trans hc).mono (by simp [expandConsumed]; omega)
  | [true], curV, outR, v, _ => by
      refine ⟨false, st6 V [] curV [] outR [], (Run.single ?_).le (by simp [expandConsumed]),
        by simp [st6, expandW], rfl, by simp [expandW], by simp [expandW]⟩
      simp [expProg, TM2.stepAux, st6, up6, expandW]
  | true :: b :: w', curV, outR, v, hM => by
      have hM' : (shiftNE curV).length + w'.length ≤ M := by
        cases curV <;> simp [shiftNE] at hM ⊢ <;> omega
      cases b with
      | false =>
        have hs : Run expProg 1 ⟨some 5, v, st6 V (true :: false :: w') curV [] outR []⟩
            ⟨some 5, !curV.isEmpty, st6 V w' (shiftNE curV) [] outR []⟩ := by
          apply Run.single
          cases curV <;> simp [expProg, TM2.stepAux, st6, up6, shiftNE]
        obtain ⟨v', S, hr, hS4, hS5, hsome, hlen⟩ :=
          expandW_run M V w' (shiftNE curV) outR (!curV.isEmpty) hM'
        refine ⟨v', S, ?_, ?_, hS5, ?_, ?_⟩
        · simp only [expandW, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact ((hs.le le_rfl).trans hr).mono (by simp [expandConsumed]; nlinarith)
        · simpa [expandW] using hS4
        · intro w'' hw''; simpa [expandW] using hsome w'' hw''
        · simp only [expandW, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append,
            expandConsumed]
          nlinarith
      | true =>
        cases curV with
        | nil =>
          have hs : Run expProg 1 ⟨some 5, v, st6 V (true :: true :: w') [] [] outR []⟩
              ⟨some 5, false, st6 V w' [] [] outR []⟩ := by
            apply Run.single
            simp [expProg, TM2.stepAux, st6, up6]
          obtain ⟨v', S, hr, hS4, hS5, hsome, hlen⟩ := expandW_run M V w' [] outR false hM'
          refine ⟨v', S, ?_, ?_, hS5, ?_, ?_⟩
          · simp only [expandW, shiftNE, List.isEmpty_nil, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, List.nil_append] at hr ⊢
            exact ((hs.le le_rfl).trans hr).mono (by simp [expandConsumed]; nlinarith)
          · simpa [expandW, shiftNE] using hS4
          · intro w'' hw''; simpa [expandW, shiftNE] using hsome w'' hw''
          · simp only [expandW, shiftNE, List.isEmpty_nil, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, List.nil_append, expandConsumed] at hlen ⊢
            nlinarith
        | cons c curV' =>
          have hs : Run expProg 1 ⟨some 5, v, st6 V (true :: true :: w') (c :: curV') [] outR []⟩
              ⟨some 6, true, st6 V w' (c :: curV') [] outR []⟩ := by
            apply Run.single
            simp [expProg, TM2.stepAux, st6, up6]
          obtain ⟨v₁, h1⟩ := emitRestoreShift_run V w' (c :: curV') outR true
          obtain ⟨v', S, hr, hS4, hS5, hsome, hlen⟩ :=
            expandW_run M V w' (false :: c :: curV') ((delimit (c :: curV')).reverse ++ outR) v₁
              (by simpa [shiftNE] using hM')
          refine ⟨v', S, ?_, ?_, hS5, ?_, ?_⟩
          · simp only [expandW, shiftNE, List.isEmpty_cons, Bool.not_false, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte]
            exact (((hs.trans h1).le le_rfl).trans hr).mono (by
              simp only [expandConsumed, List.length_cons] at hM ⊢
              nlinarith)
          · simpa [expandW, shiftNE, List.reverse_append, List.append_assoc] using hS4
          · intro w'' hw''
            simpa [expandW, shiftNE, List.reverse_append, List.append_assoc] using hsome w'' hw''
          · simp only [expandW, shiftNE, List.isEmpty_cons, Bool.not_false, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte, List.length_append, length_delimit, expandConsumed,
              List.length_cons] at hM hlen ⊢
            nlinarith

private theorem expBlock_run_none (W outR : List Bool) :
    ∀ (inp tmp : List Bool) (v : Bool), undelimit inp = none →
      ∃ v' S', RunLe expProg (inp.length + 1)
        ⟨some 3, v, st6 inp W [] tmp outR []⟩ ⟨some 9, v', S'⟩ ∧
        S' 4 = outR ∧ S' 5 = [] := by
  intro inp
  induction inp using undelimit.induct with
  | case1 r => intro _ _ h; simp [undelimit] at h
  | case2 c r ih =>
    intro tmp v h
    have hr : undelimit r = none := by simpa [undelimit] using h
    have hs : Run expProg 1 ⟨some 3, v, st6 (true :: c :: r) W [] tmp outR []⟩
        ⟨some 3, c, st6 r W [] (c :: tmp) outR []⟩ := by
      apply Run.single
      simp [expProg, Block.read, TM2.stepAux, isBit, bitOf, st6, up6]
    obtain ⟨v', S', hr', h4, h5⟩ := ih (c :: tmp) c hr
    exact ⟨v', S', ((hs.le le_rfl).trans hr').mono (by simp; omega), h4, h5⟩
  | case3 inp h1' h2' =>
    intro tmp v _
    have hinp : inp = [] ∨ inp = [true] := by
      cases inp with
      | nil => exact Or.inl rfl
      | cons c inp =>
        cases c
        · exact (h1' inp rfl).elim
        · cases inp with
          | nil => exact Or.inr rfl
          | cons d inp => exact (h2' d inp rfl).elim
    rcases hinp with rfl | rfl
    · refine ⟨false, st6 [] W [] tmp outR [], (Run.single ?_).le (by simp), rfl, rfl⟩
      simp [expProg, Block.read, TM2.stepAux, isBit, bitOf, st6]
    · refine ⟨false, st6 [] W [] tmp outR [], (Run.single ?_).le (by simp), rfl, rfl⟩
      simp [expProg, Block.read, TM2.stepAux, isBit, bitOf, st6, up6]

private theorem expSplit_run_none :
    ∀ (inp tmp : List Bool) (v : Bool), undelimit inp = none →
      ∃ v' S', RunLe expProg (inp.length + 1)
        ⟨some 0, v, st6 inp [] [] tmp [] []⟩ ⟨some 9, v', S'⟩ ∧
        S' 4 = [] ∧ S' 5 = [] := by
  intro inp
  induction inp using undelimit.induct with
  | case1 r => intro _ _ h; simp [undelimit] at h
  | case2 c r ih =>
    intro tmp v h
    have hr : undelimit r = none := by simpa [undelimit] using h
    have hs : Run expProg 1 ⟨some 0, v, st6 (true :: c :: r) [] [] tmp [] []⟩
        ⟨some 0, c, st6 r [] [] (c :: tmp) [] []⟩ := by
      apply Run.single
      simp [expProg, Block.read, TM2.stepAux, isBit, bitOf, st6, up6]
    obtain ⟨v', S', hr', h4, h5⟩ := ih (c :: tmp) c hr
    exact ⟨v', S', ((hs.le le_rfl).trans hr').mono (by simp; omega), h4, h5⟩
  | case3 inp h1' h2' =>
    intro tmp v _
    have hinp : inp = [] ∨ inp = [true] := by
      cases inp with
      | nil => exact Or.inl rfl
      | cons c inp =>
        cases c
        · exact (h1' inp rfl).elim
        · cases inp with
          | nil => exact Or.inr rfl
          | cons d inp => exact (h2' d inp rfl).elim
    rcases hinp with rfl | rfl
    · refine ⟨false, st6 [] [] [] tmp [] [], (Run.single ?_).le (by simp), rfl, rfl⟩
      simp [expProg, Block.read, TM2.stepAux, isBit, bitOf, st6]
    · refine ⟨false, st6 [] [] [] tmp [] [], (Run.single ?_).le (by simp), rfl, rfl⟩
      simp [expProg, Block.read, TM2.stepAux, isBit, bitOf, st6, up6]

private theorem expandJobs_run (M : ℕ) (W V outR : List Bool) (v : Bool)
    (hM : W.length + V.length ≤ M) :
    ∃ v' S,
      RunLe expProg (V.length + W.length * (2 * M + 10) + 3)
        ⟨some 2, v, st6 V W [] [] outR []⟩ ⟨some 9, v', S⟩ ∧
      S 4 = (expandJobs W V).reverse ++ outR ∧ S 5 = [] ∧
      (expandJobs W V).length ≤ W.length * (2 * M + 1) := by
  induction hlen : V.length using Nat.strong_induction_on generalizing W V outR v with
  | _ n ih =>
    subst hlen
    cases W with
    | nil =>
      refine ⟨false, st6 V [] [] [] outR [],
        (Run.single (by simp [expProg, TM2.stepAux, st6])).le (by simp),
        by simp [st6, expandJobs], rfl, by simp [expandJobs]⟩
    | cons b w' =>
      have hs : Run expProg 1 ⟨some 2, v, st6 V (b :: w') [] [] outR []⟩
          ⟨some 3, true, st6 V (b :: w') [] [] outR []⟩ := by
        apply Run.single
        simp [expProg, TM2.stepAux, st6]
      cases hu : undelimit V with
      | none =>
        obtain ⟨v', S', hr, h4, h5⟩ := expBlock_run_none (b :: w') outR V [] true hu
        refine ⟨v', S', ((hs.le le_rfl).trans hr).mono (by simp; omega), ?_, h5, ?_⟩
        · rw [expandJobs_cons_none b w' V hu]; simp [h4]
        · rw [expandJobs_cons_none b w' V hu]; simp
      | some pr =>
        obtain ⟨v_raw, V'⟩ := pr
        have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        have hlt : V'.length < V.length := undelimit_lt' hu
        rw [he] at hs hM
        obtain ⟨S₁, h1, h10, h13, h1k⟩ := Block.run_delimit (M := expProg) (a := (0 : Fin 6))
          (b := 3) (self := 3) (good := 4) (bad := 9) (d := some) (g := id) rfl (by decide) id
          (fun _ => rfl) v_raw V' true (st6 (delimit v_raw ++ V') (b :: w') [] [] outR [])
          (by simp [st6])
        have eS₁ : S₁ = st6 V' (b :: w') [] v_raw.reverse outR [] := by
          funext k; fin_cases k
          · exact h10
          · exact h1k 1 (by decide) (by decide)
          · exact h1k 2 (by decide) (by decide)
          · simpa [st6] using h13
          · exact h1k 4 (by decide) (by decide)
          · exact h1k 5 (by decide) (by decide)
        rw [eS₁] at h1
        obtain ⟨v₂, S₂, h2, h23, h22, h2k⟩ := moveB_run (M := expProg) (self := 4) (next := 5)
          (a := (3 : Fin 6)) (b := 2) (d := some) (g := id) rfl (by decide)
          v_raw.reverse v_raw.reverse [] false
          (st6 V' (b :: w') [] v_raw.reverse outR []) (by simp [st6]) rfl rfl
        have eS₂ : S₂ = st6 V' (b :: w') v_raw [] outR [] := by
          funext k; fin_cases k
          · exact h2k 0 (by decide) (by decide)
          · exact h2k 1 (by decide) (by decide)
          · simpa [st6] using h22
          · exact h23
          · exact h2k 4 (by decide) (by decide)
          · exact h2k 5 (by decide) (by decide)
        rw [eS₂, List.length_reverse] at h2
        have hvM : v_raw.length + (b :: w').length ≤ M := by
          simp only [List.length_append, length_delimit] at hM; omega
        obtain ⟨v₃, S₃, h3, h34, h35, hsome, hwl⟩ :=
          expandW_run M V' (b :: w') v_raw outR v₂ hvM
        cases hres : (expandW (b :: w') v_raw).2 with
        | none =>
          simp only [hres, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h3
          have hc := expandConsumed_le (b :: w')
          refine ⟨v₃, S₃, ?_, ?_, h35, ?_⟩
          · rw [he]
            exact (((hs.trans h1).trans h2).le le_rfl |>.trans h3).mono (by
              simp only [List.length_append, length_delimit, List.length_cons] at hc ⊢
              nlinarith)
          · rw [expandJobs_cons_some b w' V v_raw V' hu, hres]; exact h34
          · rw [expandJobs_cons_some b w' V v_raw V' hu, hres]
            exact hwl.trans (Nat.mul_le_mul_right _ hc)
        | some W' =>
          have eS₃ := hsome W' hres
          rw [eS₃] at h3
          simp only [hres, Option.isSome_some, ↓reduceIte] at h3
          obtain ⟨hWlen, hCpos⟩ := expandW_some_len (b :: w') v_raw W' hres
          have hM' : W'.length + V'.length ≤ M := by
            simp only [List.length_append, length_delimit] at hM; omega
          obtain ⟨v₄, S₄, h4, h44, h45, hjl⟩ :=
            ih V'.length hlt W' V' ((expandW (b :: w') v_raw).1.reverse ++ outR) v₃ hM' rfl
          refine ⟨v₄, S₄, ?_, ?_, h45, ?_⟩
          · rw [he]
            exact ((((hs.trans h1).trans h2).le le_rfl |>.trans h3).trans h4).mono (by
              simp only [List.length_append, length_delimit] at hWlen ⊢
              nlinarith)
          · rw [expandJobs_cons_some b w' V v_raw V' hu, hres]
            simpa [List.reverse_append, List.append_assoc] using h44
          · rw [expandJobs_cons_some b w' V v_raw V' hu, hres, List.length_append]
            nlinarith

private abbrev expComp : Host.Comp where
  K := Fin 6
  Γ := fun _ => Bool
  L := Fin 12
  prog := expProg
  ks := [0, 1, 2, 3, 4, 5]
  ks_nodup := by decide
  mem_ks := by decide

private theorem polyExpandProductsRaw : IsPolyTime expandProductsRaw := by
  apply Host.isPolyTime_reduction (c := expComp) (cX := 0) (cO := 5)
    (gX := id) (start := 0) (done := 11) (Equiv.refl Bool) expandProductsRaw
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 2) rfl
  intro raw
  have hinit : update (fun _ : Fin 6 => ([] : List Bool)) 0 (raw.map id) =
      st6 raw [] [] [] [] [] := by
    funext k; fin_cases k <;> simp [st6]
  rw [hinit]
  cases hu : undelimit raw with
  | none =>
    obtain ⟨v₁, S₁, h1, h14, h15⟩ := expSplit_run_none raw [] false hu
    obtain ⟨v₂, S₂, h2, _, h25, _⟩ := moveB_run (M := expProg) (self := 9) (next := 11)
      (a := (4 : Fin 6)) (b := 5) (d := some) (g := id) rfl (by decide) [] [] [] v₁ S₁
      (by simp [h14]) rfl rfl
    refine ⟨v₂, S₂, (h1.trans (h2.le le_rfl)).mono (by
      simp only [List.length_nil, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith), ?_⟩
    simp [expandProductsRaw, hu, h25, h15]
  | some pr =>
    obtain ⟨W, V⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [he]
    obtain ⟨S₁, h1, h10, h13, h1k⟩ := Block.run_delimit (M := expProg) (a := (0 : Fin 6))
      (b := 3) (self := 0) (good := 1) (bad := 9) (d := some) (g := id) rfl (by decide) id
      (fun _ => rfl) W V false (st6 (delimit W ++ V) [] [] [] [] []) (by simp [st6])
    have eS₁ : S₁ = st6 V [] [] W.reverse [] [] := by
      funext k; fin_cases k
      · exact h10
      · exact h1k 1 (by decide) (by decide)
      · exact h1k 2 (by decide) (by decide)
      · simpa [st6] using h13
      · exact h1k 4 (by decide) (by decide)
      · exact h1k 5 (by decide) (by decide)
    rw [eS₁] at h1
    obtain ⟨v₂, S₂, h2, h23, h21, h2k⟩ := moveB_run (M := expProg) (self := 1) (next := 2)
      (a := (3 : Fin 6)) (b := 1) (d := some) (g := id) rfl (by decide)
      W.reverse W.reverse [] false (st6 V [] [] W.reverse [] []) (by simp [st6]) rfl rfl
    have eS₂ : S₂ = st6 V W [] [] [] [] := by
      funext k; fin_cases k
      · exact h2k 0 (by decide) (by decide)
      · simpa [st6] using h21
      · exact h2k 2 (by decide) (by decide)
      · exact h23
      · exact h2k 4 (by decide) (by decide)
      · exact h2k 5 (by decide) (by decide)
    rw [eS₂, List.length_reverse] at h2
    obtain ⟨v₃, S₃, h3, h34, h35, hlen⟩ :=
      expandJobs_run (W.length + V.length) W V [] v₂ le_rfl
    simp only [List.append_nil] at h34
    let out := expandJobs W V
    obtain ⟨v₄, S₄, h4, _, h45, _⟩ := moveB_run (M := expProg) (self := 9) (next := 11)
      (a := (4 : Fin 6)) (b := 5) (d := some) (g := id) rfl (by decide)
      out.reverse out.reverse [] v₃ S₃ (by simp [h34, out]) rfl rfl
    refine ⟨v₄, S₄, (((h1.trans h2).le le_rfl).trans h3 |>.trans (h4.le le_rfl)).mono ?_, ?_⟩
    · simp only [List.length_append, length_delimit, List.length_reverse, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, out]
      nlinarith
    · simp [expandProductsRaw, undelimit_delimit, h45, h35, out]

private theorem encodeNat_two_mul {m : ℕ} (hm : m ≠ 0) :
    encodeNat (2 * m) = false :: encodeNat m := by
  rw [TM2Recursive.encodeNat_eq_cons (by omega)]
  simp

private theorem encodeNat_eq_nil_iff (m : ℕ) : encodeNat m = [] ↔ m = 0 := by
  constructor
  · intro h
    have h0 : decodeNat [] = 0 := rfl
    have := congrArg decodeNat h
    rw [decode_encodeNat, h0] at this
    exact this
  · rintro rfl; rfl

private def mulTermsBits : List Bool → ℕ → List ℕ
  | [], _ => []
  | b :: bs, v =>
      if v = 0 then []
      else (if b then [v] else []) ++ mulTermsBits bs (2 * v)

private theorem mulTermsBits_sum (w v : ℕ) :
    (mulTermsBits (encodeNat w) v).sum = w * v := by
  induction w using Nat.strong_induction_on generalizing v with
  | _ w ih =>
    by_cases hw : w = 0
    · subst hw; simp [mulTermsBits, TM2Recursive.encodeNat_zero]
    · rw [TM2Recursive.encodeNat_eq_cons hw, mulTermsBits]
      by_cases hv : v = 0
      · subst hv; simp
      · simp only [hv, ↓reduceIte, List.sum_append, ih (w / 2) (by omega) (2 * v)]
        have hdm := Nat.div_add_mod w 2
        by_cases hp : w % 2 = 1
        · simp only [hp, decide_true, ↓reduceIte, List.sum_singleton]
          nlinarith
        · have hp0 : w % 2 = 0 := by omega
          simp only [hp0, show ¬(0 = 1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.sum_nil, Nat.zero_add]
          nlinarith

private theorem expandW_encode (bs : List Bool) (r : List Bool) (v : ℕ) :
    expandW (delimit bs ++ r) (encodeNat v) =
      ((mulTermsBits bs v).flatMap fun a => delimit (encodeNat a), some r) := by
  induction bs generalizing v with
  | nil => simp [delimit, expandW, mulTermsBits]
  | cons b bs ih =>
    simp only [delimit, List.cons_append, expandW, mulTermsBits]
    by_cases hv : v = 0
    · subst hv
      have hnil : encodeNat 0 = [] := rfl
      have hzero : ∀ s, expandW (delimit s ++ r) [] = ([], some r) := by
        intro s
        induction s with
        | nil => simp [delimit, expandW]
        | cons c s ihs => simp [delimit, expandW, shiftNE, ihs]
      simp [hnil, shiftNE, hzero]
    · have hne : (encodeNat v).isEmpty = false := by
        cases h : encodeNat v with
        | nil => exact (hv ((encodeNat_eq_nil_iff v).mp h)).elim
        | cons _ _ => rfl
      have hsh : shiftNE (encodeNat v) = encodeNat (2 * v) := by
        simp [shiftNE, hne, encodeNat_two_mul hv]
      rw [hsh, ih (2 * v)]
      cases b <;> simp [hv, hne]

private def allMulTerms : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | w :: ws, v :: vs => mulTermsBits (encodeNat w) v ++ allMulTerms ws vs

private theorem allMulTerms_sum : ∀ (ws vs : List ℕ),
    (allMulTerms ws vs).sum = (List.zipWith (· * ·) ws vs).sum
  | [], _ => by simp [allMulTerms]
  | _ :: _, [] => by simp [allMulTerms]
  | w :: ws, v :: vs => by
      simp [allMulTerms, mulTermsBits_sum, allMulTerms_sum ws vs]

private theorem expandJobs_of_lists : ∀ (ws vs : List ℕ), ws.length = vs.length →
    expandJobs (ws.flatMap fun a => delimit (encodeNat a))
      (vs.flatMap fun a => delimit (encodeNat a)) =
      (allMulTerms ws vs).flatMap fun a => delimit (encodeNat a)
  | [], [], _ => expandJobs_nil []
  | w :: ws, v :: vs, hl => by
      have hsub : ws.length = vs.length := by simp at hl; omega
      have hne : (delimit (encodeNat w) ++ ws.flatMap fun a => delimit (encodeNat a)) ≠ [] := by
        cases encodeNat w <;> simp [delimit]
      obtain ⟨b, w', hcons⟩ := List.exists_cons_of_ne_nil hne
      rw [List.flatMap_cons, List.flatMap_cons, hcons,
        expandJobs_cons_some b w' _ (encodeNat v) _ (undelimit_delimit _ _), ← hcons,
        expandW_encode]
      simp only [allMulTerms, List.flatMap_append]
      exact congrArg _ (expandJobs_of_lists ws vs hsub)

private theorem expandProductsRaw_of_lists (ws vs : List ℕ) (hl : ws.length = vs.length) :
    expandProductsRaw
      (delimit (ws.flatMap fun a => delimit (encodeNat a)) ++
        vs.flatMap fun a => delimit (encodeNat a)) =
      (allMulTerms ws vs).flatMap fun a => delimit (encodeNat a) := by
  simp [expandProductsRaw, undelimit_delimit, expandJobs_of_lists ws vs hl]

end ExpandProducts

/-! ### Section 6: Assembling the NP verifier and proving membership -/

section Verifier

private def xOf (s : List Bool) : List Bool := unframeBits (field true false s)
private def wOf (s : List Bool) : List Bool := unframeBits (field false true s)
private def instOf (s : List Bool) : List Bool := field true false (xOf s)
private def wRawOf (s : List Bool) : List Bool := field false true (xOf s)
private def mRawOf (s : List Bool) : List Bool := field true false (instOf s)
private def jkRawOf (s : List Bool) : List Bool := field false true (instOf s)
private def jRawOf (s : List Bool) : List Bool := field true false (jkRawOf s)
private def kRawOf (s : List Bool) : List Bool := field false true (jkRawOf s)
private def aBitsOf (s : List Bool) : List Bool := field true false (wOf s)
private def ssRawOf (s : List Bool) : List Bool := field false true (wOf s)
private def sRawOf (s : List Bool) : List Bool := field true false (ssRawOf s)
private def slackRawOf (s : List Bool) : List Bool := field false true (ssRawOf s)

private theorem polyUnframeBits : IsPolyTime unframeBits := polyBlocks _ _ _
private theorem polyXOf : IsPolyTime xOf := (polyField true false).comp polyUnframeBits
private theorem polyWOf : IsPolyTime wOf := (polyField false true).comp polyUnframeBits
private theorem polyInstOf : IsPolyTime instOf := polyXOf.comp (polyField true false)
private theorem polyWRawOf : IsPolyTime wRawOf := polyXOf.comp (polyField false true)
private theorem polyMRawOf : IsPolyTime mRawOf := polyInstOf.comp (polyField true false)
private theorem polyJKRawOf : IsPolyTime jkRawOf := polyInstOf.comp (polyField false true)
private theorem polyJRawOf : IsPolyTime jRawOf := polyJKRawOf.comp (polyField true false)
private theorem polyKRawOf : IsPolyTime kRawOf := polyJKRawOf.comp (polyField false true)
private theorem polyABitsOf : IsPolyTime aBitsOf := polyWOf.comp (polyField true false)
private theorem polySSRawOf : IsPolyTime ssRawOf := polyWOf.comp (polyField false true)
private theorem polySRawOf : IsPolyTime sRawOf := polySSRawOf.comp (polyField true false)
private theorem polySlackRawOf : IsPolyTime slackRawOf := polySSRawOf.comp (polyField false true)

private theorem polyPair' {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

private theorem polyMarksTrue : IsPolyTime (marks [true]) := polyBlocks _ _ _

private theorem polyConst (c : List Bool) : IsPolyTime (fun _ : List Bool => c) := by
  have h : (fun _ : List Bool => c) = scan (fun (_ : Unit) _ => ((), [])) (fun _ => c) () := by
    funext x
    induction x with
    | nil => rfl
    | cons _ _ ih => simpa [scan] using ih
  exact h ▸ polyScan (fun (_ : Unit) _ => ((), [])) (fun _ => c) ()

private def fsInst (mach : Bool) (s : List Bool) : List Bool :=
  (delimit [true] ++
    delimit (maskRowsRaw mach (delimit (extractP (jRawOf s)) ++ aBitsOf s))) ++
    powTwoBits s

private def fsSched (mach : Bool) (s : List Bool) : List Bool :=
  maskRowsRaw mach (delimit (normalizeList (sRawOf s)) ++ aBitsOf s)

private def ssTerms (s : List Bool) : List Bool :=
  (delimit (normalizeNat (slackRawOf s)) ++
    expandProductsRaw (delimit (normalizeList (wRawOf s)) ++ extractP (jRawOf s))) ++
    expandProductsRaw (delimit (normalizeList (wRawOf s)) ++ normalizeList (sRawOf s))

private def ssInput (s : List Bool) : List Bool :=
  delimit (normalizeNat (kRawOf s)) ++ ssTerms s

private def ssMask (s : List Bool) : List Bool :=
  marks [true] (ssTerms s)

private def verifyRaw (s : List Bool) : Bool :=
  ((((((((((undelimit (xOf s)).isSome && (undelimit (instOf s)).isSome) &&
    (undelimit (jkRawOf s)).isSome) &&
    (isTwo (mRawOf s) && checkJobs (jRawOf s))) &&
    (undelimitBlocks (wRawOf s)).isSome) &&
    (((undelimit (wOf s)).isSome && (undelimit (ssRawOf s)).isSome) &&
      (undelimitBlocks (sRawOf s)).isSome)) &&
    (decide ((marks [true] (wRawOf s)).length = (aBitsOf s).length) &&
      decide ((marks [true] (sRawOf s)).length = (aBitsOf s).length))) &&
    eligOk (extractElig (jRawOf s)) (aBitsOf s)) &&
    (FlowShopScheduling.Verification.check (fsInst false s) (fsSched false s) &&
      FlowShopScheduling.Verification.check (fsInst true s) (fsSched true s))) &&
    SSVerify.ssCheck (ssInput s) (ssMask s))

private def verify (q : List Bool × List Bool) : Bool := verifyRaw (bitEncode q)

private theorem polyVerifyRaw : IsPolyTime verifyRaw := by
  have hfsI (m : Bool) : IsPolyTime (fsInst m) :=
    polyAppend
      (polyAppend (polyConst (delimit [true]))
        (((polyAppend ((polyJRawOf.comp polyExtractP).comp polyDelimit) polyABitsOf).comp
          (polyMaskRowsRaw m)).comp polyDelimit))
      polyPowTwoBits
  have hfsS (m : Bool) : IsPolyTime (fsSched m) :=
    (polyAppend ((polySRawOf.comp polyNormalizeList).comp polyDelimit) polyABitsOf).comp
      (polyMaskRowsRaw m)
  have hterms : IsPolyTime ssTerms :=
    polyAppend
      (polyAppend ((polySlackRawOf.comp NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit)
        ((polyAppend ((polyWRawOf.comp polyNormalizeList).comp polyDelimit)
          (polyJRawOf.comp polyExtractP)).comp polyExpandProductsRaw))
      ((polyAppend ((polyWRawOf.comp polyNormalizeList).comp polyDelimit)
        (polySRawOf.comp polyNormalizeList)).comp polyExpandProductsRaw)
  have hssI : IsPolyTime ssInput :=
    polyAppend ((polyKRawOf.comp NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit) hterms
  have hssM : IsPolyTime ssMask := hterms.comp polyMarksTrue
  refine IsPolyTime.combine Bool.and ?_ ((polyPair' hssI hssM).comp isPolyTime_ssCheck)
  refine IsPolyTime.combine Bool.and ?_
    (IsPolyTime.combine Bool.and
      ((polyPair' (hfsI false) (hfsS false)).comp FlowShopScheduling.Verification.isPolyTime_check)
      ((polyPair' (hfsI true) (hfsS true)).comp FlowShopScheduling.Verification.isPolyTime_check))
  refine IsPolyTime.combine Bool.and ?_
    ((polyPair' (polyJRawOf.comp polyExtractElig) polyABitsOf).comp polyEligOk)
  refine IsPolyTime.combine Bool.and ?_
    (IsPolyTime.combine Bool.and
      ((polyPair' (polyWRawOf.comp polyMarksTrue) polyABitsOf).comp polySameLen)
      ((polyPair' (polySRawOf.comp polyMarksTrue) polyABitsOf).comp polySameLen))
  refine IsPolyTime.combine Bool.and ?_
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (polyWOf.comp polyUndelimitIsSome)
        (polySSRawOf.comp polyUndelimitIsSome))
      (polySRawOf.comp polyUndelimitBlocksIsSome))
  refine IsPolyTime.combine Bool.and ?_ (polyWRawOf.comp polyUndelimitBlocksIsSome)
  refine IsPolyTime.combine Bool.and ?_
    (IsPolyTime.combine Bool.and (polyMRawOf.comp polyIsTwo) (polyJRawOf.comp polyCheckJobs))
  refine IsPolyTime.combine Bool.and ?_ (polyJKRawOf.comp polyUndelimitIsSome)
  exact IsPolyTime.combine Bool.and (polyXOf.comp polyUndelimitIsSome)
    (polyInstOf.comp polyUndelimitIsSome)

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨m⟩ := polyVerifyRaw
  obtain ⟨mach⟩ := tm2ComputableInPolyTime_comp (f := id) (g := verifyRaw)
    Cslib.Complexity.DenseSAT.EncodeBits.computable m
  exact ⟨{ mach with outputsFun := fun q => mach.outputsFun (bitEncode q) }⟩

private theorem xOf_pair (x w : List Bool) : xOf (bitEncode (x, w)) = x := by
  change unframeBits (field true false (delimit (bitEncode x) ++ bitEncode w)) = x
  simp [field_delimit, unframeBits_encode]

private theorem wOf_pair (x w : List Bool) : wOf (bitEncode (x, w)) = w := by
  change unframeBits (field false true (delimit (bitEncode x) ++ bitEncode w)) = w
  simp [field_delimit, unframeBits_encode]

private theorem marks_true_decoded {x : List Bool} {ns : List ℕ}
    (h : bitDecode (α := List ℕ) x = some ns) :
    marks [true] x = List.replicate ns.length true := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, marks_frames, List.length_map]
  clear h hb
  induction bs with
  | nil => rfl
  | cons _ bs ih => simp [List.replicate_succ, ih]

private theorem marks_true_flatMap (ns : List ℕ) :
    marks [true] (ns.flatMap fun a => delimit (encodeNat a)) = List.replicate ns.length true := by
  have h : (ns.flatMap fun a => delimit (encodeNat a)) =
      ((ns.map encodeNat).map delimit).flatten := by
    induction ns with
    | nil => rfl
    | cons a ns ih => simp [ih]
  rw [h, marks_frames, List.length_map]
  induction ns with
  | nil => rfl
  | cons _ ns ih => simp [List.replicate_succ]

private theorem length_bitEncode_pair (x w : List Bool) :
    x.length + w.length + 1 ≤ (bitEncode (x, w)).length := by
  have hlen (l : List Bool) : (bitEncode l).length = 3 * l.length := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list]
    induction l with
    | nil => rfl
    | cons b l ih =>
      change (delimit [b] ++ Cslib.Complexity.DenseSAT.Converter.encSnd l).length = _
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil, ih]
      omega
  change (delimit (bitEncode x) ++ bitEncode w).length ≥ _
  simp only [List.length_append, length_delimit, hlen]
  omega

private theorem bitEncode_fs_inst (jrows : List (List ℕ)) (D : ℕ) :
    bitEncode ((1, jrows, D) : FlowShopScheduling.FlowShopSchedulingInstance) =
      delimit [true] ++ (delimit (bitEncode jrows) ++ encodeNat D) := by
  change delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode jrows) ++ bitEncode D) = _
  rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat]
  have h1 : encodeNat 1 = [true] := by decide
  rw [h1]

private theorem get_zero_eq_headD {α : Type} (l : List α) (d : α) (h : 0 < l.length) :
    l.get ⟨0, h⟩ = l.headD d := by
  cases l with
  | nil => simp at h
  | cons a l => rfl

private theorem flatten_map_eq_flatMap {α β : Type} (f : α → ℕ) (g : ℕ → List β) (l : List α) :
    (l.map fun a => g (f a)).flatten = (l.map f).flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem zipWith_mul_eq_sum_fin (ws vs : List ℕ) (n : ℕ)
    (hw : ws.length = n) (hv : vs.length = n) :
    (List.zipWith (· * ·) ws vs).sum =
      ∑ j : Fin n, ws.getD j 0 * vs.getD j 0 := by
  induction n generalizing ws vs with
  | zero =>
    rw [List.length_eq_zero_iff.mp hw, List.length_eq_zero_iff.mp hv]
    simp
  | succ n ih =>
    cases ws with
    | nil => simp at hw
    | cons w ws =>
      cases vs with
      | nil => simp at hv
      | cons v vs =>
        rw [List.zipWith_cons_cons, List.sum_cons,
          ih ws vs (by simp at hw; omega) (by simp at hv; omega), Fin.sum_univ_succ]
        simp

private theorem verify_sound {x w : List Bool} (hv : verify (x, w) = true) :
    multipurposeParallelTwoMachinesWeightedCompletionDec x = true := by
  classical
  unfold verify verifyRaw at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx_u, hinst_u⟩, hjk_u⟩, ⟨hm2, hjobs⟩⟩, hw_b⟩, ⟨⟨hw_u, hss_u⟩, hs_b⟩⟩,
    ⟨hlenW, hlenS⟩⟩, helig⟩, ⟨hfs0, hfs1⟩⟩, hss⟩ := hv
  -- Unpack x
  rw [xOf_pair] at hx_u
  obtain ⟨⟨inst, W_raw⟩, hxu⟩ := Option.isSome_iff_exists.mp hx_u
  have hx_eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hxu
  have hinst_eq : instOf (bitEncode (x, w)) = inst := by
    simp [instOf, xOf_pair, hx_eq, field_delimit]
  have hwraw_eq : wRawOf (bitEncode (x, w)) = W_raw := by
    simp [wRawOf, xOf_pair, hx_eq, field_delimit]
  rw [hinst_eq] at hinst_u
  obtain ⟨⟨M_raw, JK_raw⟩, hinstu⟩ := Option.isSome_iff_exists.mp hinst_u
  have hinst_eq' := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hinstu
  have hmraw_eq : mRawOf (bitEncode (x, w)) = M_raw := by
    simp [mRawOf, hinst_eq, hinst_eq', field_delimit]
  have hjkraw_eq : jkRawOf (bitEncode (x, w)) = JK_raw := by
    simp [jkRawOf, hinst_eq, hinst_eq', field_delimit]
  rw [hjkraw_eq] at hjk_u
  obtain ⟨⟨J_raw, K_raw⟩, hjku⟩ := Option.isSome_iff_exists.mp hjk_u
  have hjk_eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hjku
  have hjraw_eq : jRawOf (bitEncode (x, w)) = J_raw := by
    simp [jRawOf, hjkraw_eq, hjk_eq, field_delimit]
  have hkraw_eq : kRawOf (bitEncode (x, w)) = K_raw := by
    simp [kRawOf, hjkraw_eq, hjk_eq, field_delimit]
  rw [hmraw_eq] at hm2
  have hm2' : decodeNat M_raw = 2 := (isTwo_iff M_raw).mp hm2
  rw [hjraw_eq] at hjobs
  obtain ⟨jobs, hjobs_dec, hjobs_len1, hjobs_ms⟩ := (checkJobs_iff J_raw).mp hjobs
  rw [hwraw_eq] at hw_b
  obtain ⟨w_blocks, hwb⟩ := Option.isSome_iff_exists.mp hw_b
  let weights : List ℕ := w_blocks.map decodeNat
  have hweights_dec : bitDecode (α := List ℕ) W_raw = some weights := by
    rw [decode_list_nat, hwb]; rfl
  let K : ℕ := decodeNat K_raw
  let instVal : MultipurposeParallelTwoMachinesWeightedCompletionInstance :=
    ((2, jobs, K), weights)
  have hx_dec : bitDecode (α := MultipurposeParallelTwoMachinesWeightedCompletionInstance) x =
      some instVal := by
    have hjk_dec : bitDecode (α := List (List (ℕ × List ℕ)) × ℕ) JK_raw = some (jobs, K) := by
      rw [hjk_eq, decode_pair_delimit, hjobs_dec]
      rfl
    have hm_dec : bitDecode (α := ℕ) M_raw = some 2 := by
      change some (decodeNat M_raw) = some 2; rw [hm2']
    have hi_dec : bitDecode (α := MPMJobShopInstance) inst = some (2, jobs, K) := by
      rw [hinst_eq', decode_pair_delimit, hm_dec, hjk_dec]
    rw [hx_eq, decode_pair_delimit, hi_dec, hweights_dec]
  -- Unpack w
  rw [wOf_pair] at hw_u
  obtain ⟨⟨A_bits, SS_raw⟩, hwu⟩ := Option.isSome_iff_exists.mp hw_u
  have hw_eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hwu
  have ha_eq : aBitsOf (bitEncode (x, w)) = A_bits := by
    simp [aBitsOf, wOf_pair, hw_eq, field_delimit]
  have hss_eq : ssRawOf (bitEncode (x, w)) = SS_raw := by
    simp [ssRawOf, wOf_pair, hw_eq, field_delimit]
  rw [hss_eq] at hss_u
  obtain ⟨⟨S_raw, slack_raw⟩, hssu⟩ := Option.isSome_iff_exists.mp hss_u
  have hss_eq' := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hssu
  have hsraw_eq : sRawOf (bitEncode (x, w)) = S_raw := by
    simp [sRawOf, hss_eq, hss_eq', field_delimit]
  have hslack_eq : slackRawOf (bitEncode (x, w)) = slack_raw := by
    simp [slackRawOf, hss_eq, hss_eq', field_delimit]
  rw [hsraw_eq] at hs_b
  obtain ⟨s_blocks, hsb⟩ := Option.isSome_iff_exists.mp hs_b
  let starts : List ℕ := s_blocks.map decodeNat
  have hstarts_dec : bitDecode (α := List ℕ) S_raw = some starts := by
    rw [decode_list_nat, hsb]; rfl
  let slack : ℕ := decodeNat slack_raw
  -- Lengths and eligibility
  rw [hjraw_eq, ha_eq, extractElig_of_valid hjobs_dec hjobs_len1 hjobs_ms] at helig
  obtain ⟨hAlen, hAelig⟩ := (eligOk_jobs jobs A_bits).mp helig
  rw [hwraw_eq, ha_eq, marks_true_decoded hweights_dec, List.length_replicate] at hlenW
  rw [hsraw_eq, ha_eq, marks_true_decoded hstarts_dec, List.length_replicate] at hlenS
  have hwf : WellFormed instVal := by
    refine ⟨⟨⟨rfl, fun job hj => by have := hjobs_len1 job hj; intro h; subst h; simp at this,
      fun job hj o ho => (hjobs_ms job hj o ho).1,
      fun job hj o ho M hM => (hjobs_ms job hj o ho).2 M hM⟩, hjobs_len1⟩,
      hlenW.trans hAlen⟩
  -- Unpack processing times
  let ps : List ℕ := jobs.map fun job => (job.headD (0, [])).1
  have hps_len : ps.length = jobs.length := List.length_map _
  have hps_eq : extractP J_raw = ps.flatMap fun a => delimit (encodeNat a) := by
    rw [extractP_of_valid hjobs_dec hjobs_len1 hjobs_ms]
    exact flatten_map_eq_flatMap (fun job => (job.headD (0, [])).1)
      (fun a => delimit (encodeNat a)) jobs
  -- Non-overlap from FlowShop checks
  have hfs_pair (mach : Bool)
      (hfs : FlowShopScheduling.Verification.check (fsInst mach (bitEncode (x, w)))
        (fsSched mach (bitEncode (x, w))) = true) :
      ∀ j k, j < k → k < jobs.length → A_bits.getD j false = mach → A_bits.getD k false = mach →
        starts.getD j 0 + ps.getD j 0 ≤ starts.getD k 0 ∨
        starts.getD k 0 + ps.getD k 0 ≤ starts.getD j 0 := by
    have hI : fsInst mach (bitEncode (x, w)) =
        bitEncode ((1, List.zipWith (fun n a => [if a == mach then n else 0]) ps A_bits,
          2 ^ (bitEncode (x, w)).length) : FlowShopScheduling.FlowShopSchedulingInstance) := by
      unfold fsInst
      rw [hjraw_eq, ha_eq, hps_eq, maskRowsRaw_of_list mach ps A_bits (hAlen.trans hps_len.symm),
        powTwoBits_eq, List.append_assoc, bitEncode_fs_inst]
    have hS : fsSched mach (bitEncode (x, w)) =
        bitEncode (List.zipWith (fun n a => [if a == mach then n else 0]) starts A_bits) := by
      unfold fsSched
      rw [hsraw_eq, ha_eq, normalizeList_decoded hstarts_dec,
        maskRowsRaw_of_list mach starts A_bits hlenS.symm]
    rw [hI, hS, FlowShopScheduling.Verification.check_iff] at hfs
    obtain ⟨m', jrows, D', srows, hId, hSd, -, -, ho⟩ := hfs
    rw [bitDecode_bitEncode] at hId
    change bitDecode (bitEncode _) = some srows at hSd
    rw [bitDecode_bitEncode] at hSd
    simp only [Option.some.injEq, Prod.mk.injEq] at hId hSd
    obtain ⟨rfl, rfl, rfl⟩ := hId
    subst hSd
    obtain ⟨-, -, hpair⟩ := (FlowShopScheduling.Verification.outerD_iff _ _ _ _).mp ho
    intro j k hjk hk hjM hkM
    have hlen_zip : (List.zipWith (fun n a => [if a == mach then n else 0]) ps A_bits).length =
        jobs.length := by
      simp [hps_len, hAlen]
    have hp := (FlowShopScheduling.Verification.pairD_iff _ _ _ _).mp (hpair j k hjk (by omega))
    have h0 := hp.2.2.2 0 (by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith]
      simp)
    have hgetP (idx : ℕ) (hidx : idx < jobs.length) (hM : A_bits.getD idx false = mach) :
        ((List.zipWith (fun n a => [if a == mach then n else 0]) ps A_bits).getD idx []).getD 0 0 =
          ps.getD idx 0 := by
      rw [List.getD_eq_getElem (l := A_bits) _ (by omega)] at hM
      rw [List.getD_eq_getElem
          (l := List.zipWith (fun n a => [if a == mach then n else 0]) ps A_bits)
          _ (by omega), List.getElem_zipWith, List.getD_eq_getElem (l := ps) _ (by omega)]
      simp [hM]
    have hgetS (idx : ℕ) (hidx : idx < jobs.length) (hM : A_bits.getD idx false = mach) :
        ((List.zipWith (fun n a => [if a == mach then n else 0]) starts A_bits).getD
            idx []).getD 0 0 =
          starts.getD idx 0 := by
      have hzs : (List.zipWith (fun n a => [if a == mach then n else 0]) starts A_bits).length =
          jobs.length := by simp [hlenS, hAlen]
      rw [List.getD_eq_getElem (l := A_bits) _ (by omega)] at hM
      rw [List.getD_eq_getElem
          (l := List.zipWith (fun n a => [if a == mach then n else 0]) starts A_bits)
          _ (by omega), List.getElem_zipWith, List.getD_eq_getElem (l := starts) _ (by omega)]
      simp [hM]
    rw [hgetP j (by omega) hjM, hgetP k hk hkM, hgetS j (by omega) hjM, hgetS k hk hkM] at h0
    exact h0
  -- Cost from SUBSET-SUM check
  have hcost_eq : slack + (List.zipWith (· * ·) weights ps).sum +
      (List.zipWith (· * ·) weights starts).sum = K := by
    let allT := slack :: (allMulTerms weights ps ++ allMulTerms weights starts)
    have hterms_eq : ssTerms (bitEncode (x, w)) = allT.flatMap fun a => delimit (encodeNat a) := by
      unfold ssTerms
      rw [hslack_eq, hwraw_eq, hjraw_eq, hsraw_eq, normalizeNat_eq_encode_decode,
        normalizeList_decoded hweights_dec, hps_eq, normalizeList_decoded hstarts_dec,
        expandProductsRaw_of_lists weights ps (by omega),
        expandProductsRaw_of_lists weights starts (by omega)]
      simp [allT, slack, List.flatMap_append, List.append_assoc]
    have hssI : ssInput (bitEncode (x, w)) = encodeSS allT K := by
      unfold ssInput encodeSS
      rw [hkraw_eq, normalizeNat_eq_encode_decode, hterms_eq]
    have hssM : ssMask (bitEncode (x, w)) = List.replicate allT.length true := by
      unfold ssMask
      rw [hterms_eq, marks_true_flatMap]
    rw [hssI, hssM, SSVerify.ssCheck_encode, SSVerifierSum.pick_all _ _ le_rfl] at hss
    simpa [allT, allMulTerms_sum, Nat.add_assoc] using hss
  -- Build schedule
  let a : Operation instVal.1 → ℕ := fun t => if A_bits.getD t.1 false then 2 else 1
  let σ : Operation instVal.1 → ℕ := fun t => starts.getD t.1 0
  have hop_head (j : Fin jobs.length) :
      ((jobs.get j).get ⟨0, by rw [hjobs_len1 _ (List.get_mem _ _)]; omega⟩) =
        (jobs.get j).headD (0, []) :=
    get_zero_eq_headD (jobs.get j) (0, []) _
  have hps_get (j : Fin jobs.length) :
      ps.getD j 0 = opLength instVal.1 (singleOp instVal.1 hjobs_len1 j) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [ps, List.getElem_map, opLength, singleOp]
    exact congrArg Prod.fst (hop_head j).symm
  have hsched : IsMPMJobShopSchedule instVal.1 a σ := by
    refine ⟨fun t => ?_, fun t t' hne ha _ _ => ?_, fun j k k' hk => ?_⟩
    · rw [op_eq_singleOp instVal.1 hjobs_len1 t]
      unfold eligible
      change _ ∈ ((jobs.get t.1).get _).2
      rw [hop_head t.1]
      exact hAelig t.1
    · have hne1 : t.1.1 ≠ t'.1.1 := by
        intro he
        apply hne
        rw [op_eq_singleOp instVal.1 hjobs_len1 t, op_eq_singleOp instVal.1 hjobs_len1 t']
        congr 1
        exact Fin.ext he
      have hAe : A_bits.getD t.1 false = A_bits.getD t'.1 false := by
        dsimp only [a] at ha
        cases h1 : A_bits.getD t.1 false <;> cases h2 : A_bits.getD t'.1 false <;>
          simp_all
      have hlt_eq : opLength instVal.1 t = ps.getD t.1 0 := by
        rw [op_eq_singleOp instVal.1 hjobs_len1 t, hps_get]
      have hlt_eq' : opLength instVal.1 t' = ps.getD t'.1 0 := by
        rw [op_eq_singleOp instVal.1 hjobs_len1 t', hps_get]
      rw [hlt_eq, hlt_eq']
      rcases Nat.lt_or_gt_of_ne hne1 with hlt | hgt
      · cases hM : A_bits.getD t.1 false
        · exact hfs_pair false hfs0 t.1 t'.1 hlt t'.1.isLt hM (hAe.symm.trans hM)
        · exact hfs_pair true hfs1 t.1 t'.1 hlt t'.1.isLt hM (hAe.symm.trans hM)
      · cases hM : A_bits.getD t'.1 false
        · exact (hfs_pair false hfs0 t'.1 t.1 hgt t.1.isLt hM (hAe.trans hM)).symm
        · exact (hfs_pair true hfs1 t'.1 t.1 hgt t.1.isLt hM (hAe.trans hM)).symm
    · have hlen := hjobs_len1 _ (List.get_mem _ j)
      have := k'.isLt
      omega
  have hfeas : MultipurposeParallelTwoMachinesWeightedCompletionFeasible instVal := by
    refine ⟨a, σ, hsched, ?_⟩
    rw [sum_ops_eq_sum_jobs instVal hjobs_len1]
    have hsum1 := zipWith_mul_eq_sum_fin weights ps jobs.length (by omega) hps_len
    have hsum2 := zipWith_mul_eq_sum_fin weights starts jobs.length (by omega) (by omega)
    have htot : (∑ j : Fin jobs.length,
        weight instVal j * (σ (singleOp instVal.1 hjobs_len1 j) +
          opLength instVal.1 (singleOp instVal.1 hjobs_len1 j))) =
        (List.zipWith (· * ·) weights starts).sum + (List.zipWith (· * ·) weights ps).sum := by
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [weight, σ, ← hps_get j, instVal, Nat.mul_add]
    rw [htot]
    change _ ≤ K
    omega
  unfold multipurposeParallelTwoMachinesWeightedCompletionDec
  rw [hx_dec]
  exact decide_eq_true ⟨hwf, hfeas⟩

private theorem verify_complete {x : List Bool}
    (hx : multipurposeParallelTwoMachinesWeightedCompletionDec x = true) :
    ∃ w : List Bool, w.length ≤ 10 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  classical
  unfold multipurposeParallelTwoMachinesWeightedCompletionDec at hx
  cases hx_dec : bitDecode (α := MultipurposeParallelTwoMachinesWeightedCompletionInstance) x with
  | none => rw [hx_dec] at hx; cases hx
  | some i =>
    rw [hx_dec] at hx
    simp only [decide_eq_true_eq] at hx
    obtain ⟨hwf, hfeas⟩ := hx
    rcases i with ⟨⟨m, jobs, K⟩, weights⟩
    have hm2 : m = 2 := hwf.1.1.1
    subst hm2
    have hjobs_len1 : ∀ job ∈ jobs, job.length = 1 := hwf.1.2
    have hjobs_ms : ∀ job ∈ jobs, ∀ o ∈ job, o.2 ≠ [] ∧ ∀ M ∈ o.2, 1 ≤ M ∧ M ≤ 2 :=
      fun job hj o ho => ⟨hwf.1.1.2.2.1 job hj o ho, hwf.1.1.2.2.2 job hj o ho⟩
    -- Deconstruct x
    obtain ⟨inst, W_raw, hx_eq, hinst_dec, hweights_dec⟩ := decoded_pair_parts hx_dec
    obtain ⟨M_raw, JK_raw, hinst_eq, hM_dec, hjk_dec⟩ := decoded_pair_parts hinst_dec
    obtain ⟨J_raw, K_raw, hjk_eq, hjobs_dec, hK_dec⟩ := decoded_pair_parts hjk_dec
    change some (decodeNat M_raw) = some 2 at hM_dec
    have hM2 : decodeNat M_raw = 2 := Option.some.inj hM_dec
    change some (decodeNat K_raw) = some K at hK_dec
    have hK_eq : decodeNat K_raw = K := Option.some.inj hK_dec
    -- Packed schedule
    obtain ⟨a, σ, ha_elig, hsep, hcost, hσ_sum⟩ :=
      exists_packed_schedule ((2, jobs, K), weights) hjobs_len1 hfeas
    let A_bits : List Bool := List.ofFn fun j => decide (a j = 2)
    let starts : List ℕ := List.ofFn σ
    let S_raw : List Bool := bitEncode starts
    let totalCost : ℕ := ∑ j : Fin jobs.length,
      weight ((2, jobs, K), weights) j *
        (σ j + opLength (2, jobs, K) (singleOp (2, jobs, K) hjobs_len1 j))
    let slack : ℕ := K - totalCost
    let slack_raw : List Bool := encodeNat slack
    let w : List Bool := delimit A_bits ++ delimit S_raw ++ slack_raw
    -- Size bounds for w
    have hJ_le_x : J_raw.length ≤ x.length := by
      rw [hx_eq, hinst_eq, hjk_eq]
      simp only [List.length_append, length_delimit]; omega
    have hK_le_x : K_raw.length ≤ x.length := by
      rw [hx_eq, hinst_eq, hjk_eq]
      simp only [List.length_append, length_delimit]; omega
    have hn_le_x : jobs.length ≤ x.length :=
      (decoded_list_length_le hjobs_dec).trans hJ_le_x
    have hop_size : ∀ j : Fin jobs.length,
        (opLength (2, jobs, K) (singleOp (2, jobs, K) hjobs_len1 j)).size ≤ x.length := by
      intro j
      exact (jobs_opLength_size_le hjobs_dec (List.get_mem _ j) (List.get_mem _ _)).trans hJ_le_x
    have hσ_size : ∀ s ∈ starts, s.size ≤ 2 * x.length := by
      intro s hs
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
      have hsum_le : (∑ k : Fin jobs.length,
          opLength (2, jobs, K) (singleOp (2, jobs, K) hjobs_len1 k)) < 2 ^ (2 * x.length) := by
        have h1 : ∀ k : Fin jobs.length,
            opLength (2, jobs, K) (singleOp (2, jobs, K) hjobs_len1 k) < 2 ^ x.length := fun k =>
          lt_of_lt_of_le (lt_two_pow_size _) (Nat.pow_le_pow_right (by decide) (hop_size k))
        have h2 : (∑ k : Fin jobs.length,
            opLength (2, jobs, K) (singleOp (2, jobs, K) hjobs_len1 k)) ≤
            jobs.length * 2 ^ x.length := by
          calc _ ≤ ∑ _k : Fin jobs.length, 2 ^ x.length :=
                Finset.sum_le_sum fun k _ => (h1 k).le
            _ = jobs.length * 2 ^ x.length := by simp
        have h3 : jobs.length * 2 ^ x.length < 2 ^ x.length * 2 ^ x.length :=
          Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hn_le_x (nat_lt_two_pow x.length))
            (by positivity)
        have h4 : 2 ^ x.length * 2 ^ x.length = 2 ^ (2 * x.length) := by
          rw [← pow_add, two_mul]
        omega
      exact Nat.size_le.mpr (lt_of_le_of_lt (hσ_sum j) hsum_le)
    have hS_len : S_raw.length ≤ jobs.length * (4 * x.length + 1) := by
      have h1 := list_nat_encode_length_le starts (2 * x.length) hσ_size
      have h2 : starts.length = jobs.length := List.length_ofFn
      rw [h2] at h1
      exact h1.trans (le_of_eq (by ring))
    have hslack_len : slack_raw.length ≤ x.length + 1 := by
      have hks : K.size ≤ x.length + 1 := by
        rw [← hK_eq]; exact (decodeNat_size_le K_raw).trans (by omega)
      have hss : slack.size ≤ K.size := Nat.size_le_size (Nat.sub_le _ _)
      simpa [slack_raw, BinaryNatEncoding.length_encodeNat] using hss.trans hks
    have hw_bound : w.length ≤ 10 * (x.length + 1) ^ 2 := by
      have hAl : A_bits.length = jobs.length := List.length_ofFn
      have : w.length = 2 * A_bits.length + 1 + (2 * S_raw.length + 1) + slack_raw.length := by
        simp [w, List.length_append, length_delimit]; omega
      nlinarith
    refine ⟨w, hw_bound, ?_⟩
    -- Field projections on bitEncode (x, w)
    have hinst_f : instOf (bitEncode (x, w)) = inst := by
      simp [instOf, xOf_pair, hx_eq, field_delimit]
    have hwraw_f : wRawOf (bitEncode (x, w)) = W_raw := by
      simp [wRawOf, xOf_pair, hx_eq, field_delimit]
    have hmraw_f : mRawOf (bitEncode (x, w)) = M_raw := by
      simp [mRawOf, hinst_f, hinst_eq, field_delimit]
    have hjkraw_f : jkRawOf (bitEncode (x, w)) = JK_raw := by
      simp [jkRawOf, hinst_f, hinst_eq, field_delimit]
    have hjraw_f : jRawOf (bitEncode (x, w)) = J_raw := by
      simp [jRawOf, hjkraw_f, hjk_eq, field_delimit]
    have hkraw_f : kRawOf (bitEncode (x, w)) = K_raw := by
      simp [kRawOf, hjkraw_f, hjk_eq, field_delimit]
    have ha_f : aBitsOf (bitEncode (x, w)) = A_bits := by
      simp [aBitsOf, wOf_pair, w, List.append_assoc, field_delimit]
    have hss_f : ssRawOf (bitEncode (x, w)) = delimit S_raw ++ slack_raw := by
      simp [ssRawOf, wOf_pair, w, List.append_assoc, field_delimit]
    have hsraw_f : sRawOf (bitEncode (x, w)) = S_raw := by
      simp [sRawOf, hss_f, field_delimit]
    have hslack_f : slackRawOf (bitEncode (x, w)) = slack_raw := by
      simp [slackRawOf, hss_f, field_delimit]
    have hweights_ub : (undelimitBlocks W_raw).isSome = true := by
      rw [decode_list_nat] at hweights_dec
      cases h : undelimitBlocks W_raw <;> simp [h] at hweights_dec ⊢
    have hS_dec : bitDecode (α := List ℕ) S_raw = some starts := bitDecode_bitEncode starts
    have hS_ub : (undelimitBlocks S_raw).isSome = true := by
      rw [decode_list_nat] at hS_dec
      cases h : undelimitBlocks S_raw <;> simp [h] at hS_dec ⊢
    have hstarts_len : starts.length = jobs.length := List.length_ofFn
    have hop_head (j : Fin jobs.length) :
        ((jobs.get j).get ⟨0, by rw [hjobs_len1 _ (List.get_mem _ _)]; omega⟩) =
          (jobs.get j).headD (0, []) :=
      get_zero_eq_headD (jobs.get j) (0, []) _
    let ps : List ℕ := jobs.map fun job => (job.headD (0, [])).1
    have hps_len : ps.length = jobs.length := List.length_map _
    have hps_get (j : Fin jobs.length) :
        ps.getD j 0 = opLength (2, jobs, K) (singleOp (2, jobs, K) hjobs_len1 j) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [ps, List.getElem_map, opLength, singleOp]
      exact congrArg Prod.fst (hop_head j).symm
    have hps_eq : extractP J_raw = ps.flatMap fun a => delimit (encodeNat a) := by
      rw [extractP_of_valid hjobs_dec hjobs_len1 hjobs_ms]
      exact flatten_map_eq_flatMap (fun job => (job.headD (0, [])).1)
        (fun a => delimit (encodeNat a)) jobs
    have hA_len : A_bits.length = jobs.length := List.length_ofFn
    have hA_get (j : Fin jobs.length) : A_bits.getD j false = decide (a j = 2) := by
      simp [A_bits, j.isLt]
    have hS_get (j : Fin jobs.length) : starts.getD j 0 = σ j := by
      simp [starts, j.isLt]
    -- FlowShop checks for both machines
    have hfs_ok (mach : Bool) :
        FlowShopScheduling.Verification.check (fsInst mach (bitEncode (x, w)))
          (fsSched mach (bitEncode (x, w))) = true := by
      let jrows := List.zipWith (fun n b => [if b == mach then n else 0]) ps A_bits
      let srows := List.zipWith (fun n b => [if b == mach then n else 0]) starts A_bits
      have hI : fsInst mach (bitEncode (x, w)) =
          bitEncode ((1, jrows, 2 ^ (bitEncode (x, w)).length) :
            FlowShopScheduling.FlowShopSchedulingInstance) := by
        unfold fsInst
        rw [hjraw_f, ha_f, hps_eq, maskRowsRaw_of_list mach ps A_bits (hA_len.trans hps_len.symm),
          powTwoBits_eq, List.append_assoc, bitEncode_fs_inst]
      have hS : fsSched mach (bitEncode (x, w)) = bitEncode srows := by
        unfold fsSched
        rw [hsraw_f, ha_f, normalizeList_decoded hS_dec,
          maskRowsRaw_of_list mach starts A_bits (hA_len.trans hstarts_len.symm)]
      rw [hI, hS, FlowShopScheduling.Verification.check_iff]
      refine ⟨1, jrows, 2 ^ (bitEncode (x, w)).length, srows, bitDecode_bitEncode _,
        bitDecode_bitEncode _, Nat.one_pos, by positivity, ?_⟩
      rw [FlowShopScheduling.Verification.outerD_iff]
      have hjlen : jrows.length = jobs.length := by simp [jrows, hps_len, hA_len]
      have hslen : srows.length = jobs.length := by simp [srows, hstarts_len, hA_len]
      refine ⟨hslen.trans hjlen.symm, ?_, ?_⟩
      · intro j hj
        rw [hjlen] at hj
        rw [FlowShopScheduling.Verification.localD_iff]
        have hjr : jrows.getD j [] = [if A_bits.getD j false == mach then ps.getD j 0 else 0] := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith,
            List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have hsr : srows.getD j [] =
            [if A_bits.getD j false == mach then starts.getD j 0 else 0] := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith,
            List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        refine ⟨by rw [hjr]; rfl, by rw [hsr]; rfl, ?_, fun _ hp => by omega, fun _ h => by cases h⟩
        intro p hp
        have hp0 : p = 0 := by omega
        subst hp0
        rw [hjr, hsr]
        simp only [List.getD_cons_zero]
        split_ifs
        · have h1 : ps.getD j 0 < 2 ^ x.length := by
            rw [hps_get ⟨j, hj⟩]
            exact lt_of_lt_of_le (lt_two_pow_size _)
              (Nat.pow_le_pow_right (by decide) (hop_size ⟨j, hj⟩))
          have h2 : starts.getD j 0 < 2 ^ w.length := by
            have hj_st : j < starts.length := hstarts_len.symm ▸ hj
            have hsm := list_nat_mem_size_le hS_dec (List.getElem_mem (l := starts) (n := j) hj_st)
            have hSw : S_raw.length ≤ w.length := by
              simp [w, List.length_append, length_delimit]; omega
            rw [List.getD_eq_getElem _ _ hj_st]
            exact lt_of_lt_of_le (lt_two_pow_size _)
              (Nat.pow_le_pow_right (by decide) (hsm.trans hSw))
          have h3 : 2 ^ x.length + 2 ^ w.length ≤ 2 ^ (x.length + w.length + 1) := by
            have ha : 2 ^ x.length ≤ 2 ^ (x.length + w.length) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hb : 2 ^ w.length ≤ 2 ^ (x.length + w.length) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            rw [pow_succ]; omega
          have h4 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (length_bitEncode_pair x w)
          omega
        · exact Nat.zero_le _
      · intro j k hjk hk
        rw [hjlen] at hk
        have hj_lt : j < jobs.length := lt_trans hjk hk
        rw [FlowShopScheduling.Verification.pairD_iff]
        have hjr (idx : ℕ) (hidx : idx < jobs.length) :
            jrows.getD idx [] = [if A_bits.getD idx false == mach then ps.getD idx 0 else 0] := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith,
            List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have hsr (idx : ℕ) (hidx : idx < jobs.length) :
            srows.getD idx [] =
              [if A_bits.getD idx false == mach then starts.getD idx 0 else 0] := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith,
            List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        rw [hjr j hj_lt, hjr k hk, hsr j hj_lt, hsr k hk]
        refine ⟨rfl, rfl, rfl, fun p hp => ?_⟩
        have hp0 : p = 0 := by simp only [List.length_singleton] at hp; omega
        subst hp0
        simp only [List.getD_cons_zero]
        split_ifs with hjm hkm
        · let jf : Fin jobs.length := ⟨j, hj_lt⟩
          let kf : Fin jobs.length := ⟨k, hk⟩
          have hj' : jf ≠ kf := fun h => by
            have := congrArg Fin.val h; simp [jf, kf] at this; omega
          have hae : a jf = a kf := by
            have h1 := hA_get jf
            have h2 := hA_get kf
            have hm1 : a jf = 1 ∨ a jf = 2 := by
              have hbound := (hjobs_ms (jobs.get jf) (List.get_mem _ _)
                ((jobs.get jf).get ⟨0, by rw [hjobs_len1 _ (List.get_mem _ _)]; omega⟩)
                (List.get_mem _ _)).2 _ (ha_elig jf)
              omega
            have hm2 : a kf = 1 ∨ a kf = 2 := by
              have hbound := (hjobs_ms (jobs.get kf) (List.get_mem _ _)
                ((jobs.get kf).get ⟨0, by rw [hjobs_len1 _ (List.get_mem _ _)]; omega⟩)
                (List.get_mem _ _)).2 _ (ha_elig kf)
              omega
            rw [h1] at hjm; rw [h2] at hkm
            cases mach <;> rcases hm1 with e1 | e1 <;> rcases hm2 with e2 | e2 <;>
              simp [e1, e2] at hjm hkm ⊢
          rw [hS_get jf, hS_get kf, hps_get jf, hps_get kf]
          exact hsep jf kf hj' hae
        · right; omega
        · left; omega
        · left; omega
    -- SUBSET-SUM cost check
    have hss_ok : SSVerify.ssCheck (ssInput (bitEncode (x, w)))
        (ssMask (bitEncode (x, w))) = true := by
      let allT := slack :: (allMulTerms weights ps ++ allMulTerms weights starts)
      have hterms_eq : ssTerms (bitEncode (x, w)) =
          allT.flatMap fun a => delimit (encodeNat a) := by
        unfold ssTerms
        rw [hslack_f, hwraw_f, hjraw_f, hsraw_f, normalizeNat_encodeNat,
          normalizeList_decoded hweights_dec, hps_eq, normalizeList_decoded hS_dec,
          expandProductsRaw_of_lists weights ps (hwf.2.trans hps_len.symm),
          expandProductsRaw_of_lists weights starts (by simp [hwf.2, starts])]
        simp [allT, List.flatMap_append, List.append_assoc]
      have hssI : ssInput (bitEncode (x, w)) = encodeSS allT K := by
        unfold ssInput encodeSS
        rw [hkraw_f, normalizeNat_eq_encode_decode, hK_eq, hterms_eq]
      have hssM : ssMask (bitEncode (x, w)) = List.replicate allT.length true := by
        unfold ssMask
        rw [hterms_eq, marks_true_flatMap]
      rw [hssI, hssM, SSVerify.ssCheck_encode, SSVerifierSum.pick_all _ _ le_rfl]
      have hsum1 := zipWith_mul_eq_sum_fin weights ps jobs.length hwf.2 hps_len
      have hsum2 := zipWith_mul_eq_sum_fin weights starts jobs.length hwf.2 (by simp [starts])
      have htot : (List.zipWith (· * ·) weights ps).sum +
          (List.zipWith (· * ·) weights starts).sum = totalCost := by
        rw [hsum1, hsum2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [weight, hS_get j, hps_get j, Nat.mul_add, Nat.add_comm]
      simp only [allT, List.sum_cons, List.sum_append, allMulTerms_sum, ← Nat.add_assoc]
      rw [Nat.add_assoc, htot]
      exact Nat.sub_add_cancel hcost
    -- Combine everything into verify
    unfold verify verifyRaw
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨?_, ?_⟩⟩, ?_⟩,
      ⟨hfs_ok false, hfs_ok true⟩⟩, hss_ok⟩
    · rw [xOf_pair, hx_eq, undelimit_delimit]; rfl
    · rw [hinst_f, hinst_eq, undelimit_delimit]; rfl
    · rw [hjkraw_f, hjk_eq, undelimit_delimit]; rfl
    · rw [hmraw_f]; exact (isTwo_iff M_raw).mpr hM2
    · rw [hjraw_f]; exact (checkJobs_iff J_raw).mpr ⟨jobs, hjobs_dec, hjobs_len1, hjobs_ms⟩
    · rw [hwraw_f]; exact hweights_ub
    · rw [wOf_pair]; simp [w, List.append_assoc, undelimit_delimit]
    · rw [hss_f, undelimit_delimit]; rfl
    · rw [hsraw_f]; exact hS_ub
    · rw [hwraw_f, ha_f, marks_true_decoded hweights_dec, List.length_replicate, hwf.2, hA_len]
    · rw [hsraw_f, ha_f, marks_true_decoded hS_dec, List.length_replicate, hA_len]; simp [starts]
    · rw [hjraw_f, ha_f, extractElig_of_valid hjobs_dec hjobs_len1 hjobs_ms]
      refine (eligOk_jobs jobs A_bits).mpr ⟨hA_len, fun j => ?_⟩
      rw [hA_get j]
      have hbound := (hjobs_ms _ (List.get_mem _ j) _ (List.get_mem _ _)).2 _ (ha_elig j)
      have hel := ha_elig j
      unfold eligible singleOp at hel
      change a j ∈ ((jobs.get j).get _).2 at hel
      rw [hop_head j] at hel
      have ha12 : a j = 1 ∨ a j = 2 := by omega
      rcases ha12 with h1 | h1
      · simp only [h1, show ¬(1 = 2) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [← h1]; exact hel
      · simp only [h1, decide_true, ↓reduceIte]
        rw [← h1]; exact hel

end Verifier

/-- **`PMPM2||Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesWeightedCompletion_mem_NP :
    multipurposeParallelTwoMachinesWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact ⟨verify_complete, fun ⟨_, _, hv⟩ => verify_sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion
