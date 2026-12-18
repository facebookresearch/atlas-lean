/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# UNIT-TIME PARALLEL-TASK SCHEDULING, TOTAL COMPLETION TIME (P|sizeⱼ, pⱼ = 1|∑ Cⱼ) belongs to NP
-/
module

public import CSLibExt.Complexity.NPComplete.UnitParallelTaskCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound belongs to NP

A certificate is the list `s` of the start times of the tasks. The check `check i s` asks that the
instance `(m, q, K)` is well formed, that `s` gives one start time per task, that at each start
time `t` in `s` the tasks started at `t` need at most `m` processors in total (`load`), and that
the total completion time `∑ⱼ (sⱼ + 1)` is at most `K`. Every start time of a schedule whose total
completion time is at most `K` is below `K`, so the certificate stays short when `m` and `K` are
large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  schedule whose total completion time is at most `K` (no task starts at a time that `s` does not
  contain), and a well-formed instance with such a schedule passes the certificate of its start
  times, which has at most `3 (|x| + 1)²` bits on an encoding `x` (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The loads and the total completion time are sums of binary numbers, computed by
  three loops of this module, each the bounded iteration
  (`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`) of a step built from the maps of
  `FrameLoop`: `addStep` adds two binary numbers bit by bit, giving the ripple-carry sum
  `Cslib.Complexity.Karp.SSVerify.addB`, and `loadStep` and `totalStep` add up the sizes of the
  tasks started at a given time and the completion times.
* `unitParallelTaskCompletionTime_mem_NP`: UNIT-TIME PARALLEL-TASK SCHEDULING with total completion
  time bound belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open Cslib.Complexity.Karp.SSVerify (addB incB carry addB_encodeNat incB_encodeNat length_addB)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Binary addition on raw bit strings -/

private theorem polyRawId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- A Boolean written as a one-bit string.
private theorem polyBitOf {g : List Bool → Bool} (hg : IsPolyTime g) :
    IsPolyTime fun x => [g x] := by
  have h := polyIte hg (polyConst [true]) (polyConst [false])
  convert h using 2 with x
  cases g x <;> rfl

-- One step of the ripple-carry adder, on the state `delimit u ++ delimit p ++ delimit o ++ [c]`:
-- the bits of the two summands still to add (least significant bit first), the sum bits so far
-- and the carry. Unless both summands are used up and the carry is clear, it appends the sum bit
-- of the two low bits and the carry, and keeps their carry out.
private def addStep (s : List Bool) : List Bool :=
  let u := firstFrame s
  let p := firstFrame (afterFrame s)
  let o := firstFrame (afterFrame (afterFrame s))
  let c := (afterFrame (afterFrame (afterFrame s))).headD false
  delimit u.tail ++ (delimit p.tail ++
    (delimit (if u.isEmpty && p.isEmpty && !c then o
      else o ++ [(u.headD false ^^ p.headD false) ^^ c]) ++
      [carry (u.headD false) (p.headD false) c]))

private theorem addStep_state (c : Bool) (u p o : List Bool) :
    addStep (delimit u ++ (delimit p ++ (delimit o ++ [c]))) =
      delimit u.tail ++ (delimit p.tail ++
        (delimit (if u.isEmpty && p.isEmpty && !c then o
          else o ++ [(u.headD false ^^ p.headD false) ^^ c]) ++
          [carry (u.headD false) (p.headD false) c])) := by
  simp only [addStep, firstFrame_delimit, afterFrame_delimit, List.headD_cons]

-- Once both summands are used up and the carry is clear, the adder stays put.
private theorem addStep_iterate_done (o : List Bool) : ∀ k : ℕ,
    addStep^[k] (delimit [] ++ (delimit [] ++ (delimit o ++ [false]))) =
      delimit [] ++ (delimit [] ++ (delimit o ++ [false]))
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, addStep_state]
    simpa [carry] using addStep_iterate_done o k

-- The ripple-carry sum takes one bit of each summand at a time.
private theorem addB_step (c : Bool) {u p : List Bool} (h : ¬ (u = [] ∧ p = [])) :
    addB c u p = ((u.headD false ^^ p.headD false) ^^ c) ::
      addB (carry (u.headD false) (p.headD false) c) u.tail p.tail := by
  cases p with
  | cons b p => rfl
  | nil =>
    cases u with
    | nil => exact absurd ⟨rfl, rfl⟩ h
    | cons a u => cases a <;> cases c <;> simp [addB, incB, carry]

private theorem addStep_iterate : ∀ (k : ℕ) (c : Bool) (u p o : List Bool),
    u.length < k → p.length < k →
      addStep^[k] (delimit u ++ (delimit p ++ (delimit o ++ [c]))) =
        delimit [] ++ (delimit [] ++ (delimit (o ++ addB c u p) ++ [false]))
  | 0, _, _, _, _, hu, _ => absurd hu (Nat.not_lt_zero _)
  | k + 1, c, u, p, o, hu, hp => by
    rw [Function.iterate_succ_apply, addStep_state]
    by_cases hup : u = [] ∧ p = []
    · obtain ⟨rfl, rfl⟩ := hup
      cases c
      · simpa [carry, addB, incB] using addStep_iterate_done o k
      · simpa [carry, addB, incB] using addStep_iterate_done (o ++ [true]) k
    · have hne : (u.isEmpty && p.isEmpty && !c) = false := by
        cases hu' : u.isEmpty <;> cases hp' : p.isEmpty <;> simp_all
      have hpos : 0 < u.length ∨ 0 < p.length := by
        rcases u with _ | ⟨a, u⟩
        · rcases p with _ | ⟨b, p⟩
          · exact absurd ⟨rfl, rfl⟩ hup
          · exact Or.inr (by simp)
        · exact Or.inl (by simp)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [addStep_iterate k _ u.tail p.tail _ (by simp; omega) (by simp; omega), addB_step c hup]
      simp

-- The ripple-carry sum `addB c u p`, read on `delimit u ++ delimit p ++ delimit [] ++ [c]`.
private def addOut (s : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (addStep^[(bitEncode s).length + 1] s)))

private theorem addOut_eq (c : Bool) (u p : List Bool) :
    addOut (delimit u ++ (delimit p ++ (delimit [] ++ [c]))) = addB c u p := by
  simp only [addOut]
  rw [addStep_iterate _ c u p []]
  · simp
  · rw [length_bitEncode_bits]; simp; omega
  · rw [length_bitEncode_bits]; simp; omega

-- A choice between a list and that list with one more bit is at most one bit longer.
private theorem length_ite_append_le (b : Bool) (o : List Bool) (x : Bool) :
    (if b = true then o else o ++ [x]).length ≤ o.length + 1 := by
  split_ifs <;> simp

private theorem length_addStep (s : List Bool) : (addStep s).length ≤ s.length + 6 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have h₄ := length_ite_append_le ((firstFrame s).isEmpty && (firstFrame (afterFrame s)).isEmpty &&
    !(afterFrame (afterFrame (afterFrame s))).headD false) (firstFrame (afterFrame (afterFrame s)))
    (((firstFrame s).headD false ^^ (firstFrame (afterFrame s)).headD false) ^^
      (afterFrame (afterFrame (afterFrame s))).headD false)
  simp only [addStep, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyAddStep : IsPolyTime addStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp := hA.comp hF
  have ho := (hA.comp hA).comp hF
  have hc := polyHead ((hA.comp hA).comp hA)
  have hx := polyHead hF
  have hy := polyHead hp
  have hcond := combine Bool.and (combine Bool.and (hF.comp polyIsEmpty) (hp.comp polyIsEmpty))
    (polyNotB hc)
  have hbit := combine Bool.xor (combine Bool.xor hx hy) hc
  have hcar := combine Bool.or (combine Bool.and hx hy) (combine Bool.and hc
    (combine Bool.xor hx hy))
  have hout := polyIte hcond ho (polyAppend ho (polyBitOf hbit))
  have h := polyPack (hF.comp polyTail) (polyPack (hp.comp polyTail)
    (polyPack hout (polyBitOf hcar)))
  convert h using 2 with s
  simp only [addStep, carry, Function.comp_apply]

private theorem polyAddOut : IsPolyTime addOut := by
  have h := IsPolyTime.iterate polyAddStep 18 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_addStep s
    omega)
  exact h.comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem length_addOut (c : Bool) (u p : List Bool) :
    (addOut (delimit u ++ (delimit p ++ (delimit [] ++ [c])))).length ≤
      u.length + p.length + 1 := by
  rw [addOut_eq]
  exact length_addB c u p

/-! ### The load and total completion time loops -/

-- The frame of a lone self-delimiting form, with nothing after it.
@[simp] private theorem firstFrame_delimit_only (p : List Bool) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

@[simp] private theorem afterFrame_delimit_only (p : List Bool) : afterFrame (delimit p) = [] := by
  simpa using afterFrame_delimit p []

-- The total size of the tasks started at time `t`, for sizes `qs` and start times `ss` read in
-- lockstep.
private def load (t : ℕ) : List ℕ → List ℕ → ℕ
  | q :: qs, a :: ss => (if a = t then q else 0) + load t qs ss
  | _, _ => 0

-- `normalizeNat` of the empty bit string, the canonical expansion of zero.
private theorem normalizeNat_nil : normalizeNat [] = [] :=
  Cslib.Complexity.FramedCNF.normalizeNat_encodeNat 0

-- One step of the load loop, on the state `delimit a ++ delimit t ++ delimit Q ++ S`: the load so
-- far, the time, and the raw lists of sizes and of start times still to read. It adds the next
-- size, normalized, when the next start time is `t`, and moves on in both lists.
private def loadStep (s : List Bool) : List Bool :=
  let a := firstFrame s
  let t := firstFrame (afterFrame s)
  let Q := firstFrame (afterFrame (afterFrame s))
  let S := afterFrame (afterFrame (afterFrame s))
  delimit (if decodeNat (firstFrame S) = decodeNat t then
      addOut (delimit a ++ (delimit (normalizeNat (firstFrame Q)) ++ (delimit [] ++ [false])))
    else a) ++ (delimit t ++ (delimit (afterFrame Q) ++ afterFrame S))

-- Once both lists are used up, the load loop stays put.
private theorem loadStep_iterate_done (a : ℕ) (T : List Bool) : ∀ k : ℕ,
    loadStep^[k] (delimit (encodeNat a) ++ (delimit T ++ delimit [])) =
      delimit (encodeNat a) ++ (delimit T ++ delimit [])
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have hstep : loadStep (delimit (encodeNat a) ++ (delimit T ++ delimit [])) =
        delimit (encodeNat a) ++ (delimit T ++ delimit []) := by
      simp only [loadStep, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit_only,
        afterFrame_delimit_only, firstFrame_nil, afterFrame_nil, normalizeNat_nil, List.append_nil]
      split_ifs
      · rw [addOut_eq]
        simp [addB, incB_encodeNat]
      · rfl
    rw [hstep, loadStep_iterate_done a T k]

private theorem loadStep_iterate (T : List Bool) : ∀ (bq bs : List (List Bool)) (a k : ℕ),
    bq.length = bs.length → bq.length ≤ k →
      loadStep^[k] (delimit (encodeNat a) ++ (delimit T ++
        (delimit (bq.map delimit).flatten ++ (bs.map delimit).flatten))) =
      delimit (encodeNat (a + load (decodeNat T) (bq.map decodeNat) (bs.map decodeNat))) ++
        (delimit T ++ delimit [])
  | [], [], a, k, _, _ => by simpa [load] using loadStep_iterate_done a T k
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | b :: bq, b' :: bs, a, k, h, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have hstep : loadStep (delimit (encodeNat a) ++ (delimit T ++
        (delimit ((b :: bq).map delimit).flatten ++ ((b' :: bs).map delimit).flatten))) =
        delimit (encodeNat (a + if decodeNat b' = decodeNat T then decodeNat b else 0)) ++
          (delimit T ++ (delimit (bq.map delimit).flatten ++ (bs.map delimit).flatten)) := by
      simp only [loadStep, List.map_cons, List.flatten_cons, firstFrame_delimit,
        afterFrame_delimit]
      split_ifs with h₁
      · rw [normalizeNat_eq_encode_decode, addOut_eq, addB_encodeNat]
        simp
      · simp
    rw [hstep, loadStep_iterate T bq bs _ k (by simpa using h) (by simpa using hk)]
    simp only [List.map_cons, load]
    congr 3
    split_ifs <;> omega

private theorem length_loadStep (s : List Bool) : (loadStep s).length ≤ s.length + 7 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have h₄ := length_frames (firstFrame (afterFrame (afterFrame s)))
  have h₅ := length_afterFrame_le (afterFrame (afterFrame (afterFrame s)))
  have h₆ := length_addOut false (firstFrame s)
    (normalizeNat (firstFrame (firstFrame (afterFrame (afterFrame s)))))
  have h₇ := length_normalizeNat_le (firstFrame (firstFrame (afterFrame (afterFrame s))))
  simp only [loadStep, List.length_append, length_delimit]
  split_ifs <;> omega

private theorem polyLoadStep : IsPolyTime loadStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ht := hA.comp hF
  have hQ := (hA.comp hA).comp hF
  have hS := (hA.comp hA).comp hA
  have hadd := (polyPack hF (polyPack ((hQ.comp hF).comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
    (polyConst (delimit [] ++ [false])))).comp polyAddOut
  have h := polyPack (polyIte (polyNatEq (hS.comp hF) ht) hadd hF)
    (polyPack ht (polyPack (hQ.comp hA) (hS.comp hA)))
  convert h using 2 with s
  simp only [loadStep, Function.comp_apply]
  split_ifs <;> simp_all

-- The load at the time `t`, read on `delimit t ++ delimit Q ++ S`.
private def loadRaw (s : List Bool) : List Bool :=
  firstFrame (loadStep^[(bitEncode (delimit [] ++ s)).length + 1] (delimit [] ++ s))

private theorem polyLoadRaw : IsPolyTime loadRaw := by
  have h := IsPolyTime.iterate polyLoadStep 21 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_loadStep s
    omega)
  exact ((polyPack (polyConst []) polyRawId).comp h).comp polyFirstFrame

-- One step of the total completion time loop, on the state `delimit a ++ S`: the sum so far and
-- the raw list of start times still to read. It adds the next start time, normalized, plus one;
-- once the list is used up it adds nothing.
private def totalStep (s : List Bool) : List Bool :=
  let a := firstFrame s
  let S := afterFrame s
  delimit (addOut (delimit a ++ (delimit (normalizeNat (firstFrame S)) ++
    (delimit [] ++ [!S.isEmpty])))) ++ afterFrame S

private theorem totalStep_iterate_done (a : ℕ) : ∀ k : ℕ,
    totalStep^[k] (delimit (encodeNat a)) = delimit (encodeNat a)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have hstep : totalStep (delimit (encodeNat a)) = delimit (encodeNat a) := by
      simp only [totalStep, firstFrame_delimit_only, afterFrame_delimit_only, firstFrame_nil,
        afterFrame_nil, normalizeNat_nil, List.isEmpty_nil, Bool.not_true, List.append_nil]
      rw [addOut_eq]
      simp [addB, incB_encodeNat]
    rw [hstep, totalStep_iterate_done a k]

private theorem totalStep_iterate : ∀ (bs : List (List Bool)) (a k : ℕ), bs.length ≤ k →
    totalStep^[k] (delimit (encodeNat a) ++ (bs.map delimit).flatten) =
      delimit (encodeNat (a + ((bs.map decodeNat).map (· + 1)).sum))
  | [], a, k, _ => by simpa using totalStep_iterate_done a k
  | b :: bs, a, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
      cases b <;> rfl
    have hstep : totalStep (delimit (encodeNat a) ++ ((b :: bs).map delimit).flatten) =
        delimit (encodeNat (a + (decodeNat b + 1))) ++ (bs.map delimit).flatten := by
      simp only [totalStep, List.map_cons, List.flatten_cons, firstFrame_delimit,
        afterFrame_delimit, hne, Bool.not_false]
      rw [normalizeNat_eq_encode_decode, addOut_eq, addB_encodeNat]
      simp [Nat.add_assoc]
    rw [hstep, totalStep_iterate bs _ k (by simpa using hk)]
    simp only [List.map_cons, List.sum_cons]
    congr 2
    omega

private theorem length_totalStep (s : List Bool) : (totalStep s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_addOut (!(afterFrame s).isEmpty) (firstFrame s)
    (normalizeNat (firstFrame (afterFrame s)))
  have h₄ := length_normalizeNat_le (firstFrame (afterFrame s))
  simp only [totalStep, List.length_append, length_delimit]
  omega

private theorem polyTotalStep : IsPolyTime totalStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hadd := (polyPack hF (polyPack ((hA.comp hF).comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
    (polyPack (polyConst []) (polyBitOf (polyNotB (hA.comp polyIsEmpty)))))).comp polyAddOut
  have h := polyPack hadd (hA.comp hA)
  convert h using 2 with s
  simp only [totalStep, Function.comp_apply]

-- The total completion time `∑ⱼ (sⱼ + 1)`, read on the raw list `S` of start times.
private def totalRaw (S : List Bool) : List Bool :=
  firstFrame (totalStep^[(bitEncode (delimit [] ++ S)).length + 1] (delimit [] ++ S))

private theorem polyTotalRaw : IsPolyTime totalRaw := by
  have h := IsPolyTime.iterate polyTotalStep 15 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_totalStep s
    omega)
  exact ((polyPack (polyConst []) polyRawId).comp h).comp polyFirstFrame

-- A raw list of natural numbers is the list of the frames of its entries.
private theorem frames_of_decode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧ bs.map decodeNat = as := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, rfl⟩

private theorem loadRaw_eq {T Q S : List Bool} {qs ss : List ℕ}
    (hQ : bitDecode (α := List ℕ) Q = some qs) (hS : bitDecode (α := List ℕ) S = some ss)
    (hl : qs.length = ss.length) :
    loadRaw (delimit T ++ (delimit Q ++ S)) = encodeNat (load (decodeNat T) qs ss) := by
  obtain ⟨bq, rfl, rfl⟩ := frames_of_decode hQ
  obtain ⟨bs, rfl, rfl⟩ := frames_of_decode hS
  simp only [List.length_map] at hl
  have h0 : (delimit [] : List Bool) = delimit (encodeNat 0) := rfl
  simp only [loadRaw]
  rw [h0, loadStep_iterate T bq bs 0 _ hl]
  · simp
  · have := length_le_length_flatten_delimit bq
    rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega

private theorem totalRaw_eq {S : List Bool} {ss : List ℕ}
    (hS : bitDecode (α := List ℕ) S = some ss) :
    totalRaw S = encodeNat ((ss.map (· + 1)).sum) := by
  obtain ⟨bs, rfl, rfl⟩ := frames_of_decode hS
  have h0 : (delimit [] : List Bool) = delimit (encodeNat 0) := rfl
  simp only [totalRaw]
  rw [h0, totalStep_iterate bs 0 _]
  · simp
  · have := length_le_length_flatten_delimit bs
    rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega

/-! ### The check on decoded instances -/

/-- The certificate: the start time of each task. -/
private abbrev Certificate := List ℕ

/-- The check of a certificate against a decoded instance `(m, q, K)`: the instance is well
formed, there is one start time per task, the tasks started at each start time that occurs need at
most `m` processors in total, and the total completion time is at most `K`. -/
private def check (i : UnitParallelTaskInstance) (s : Certificate) : Bool :=
  decide (0 < i.1) && i.2.1.all (fun q => decide (0 < q) && decide (q ≤ i.1)) &&
    decide (0 < i.2.2) && decide (i.2.1.length = s.length) &&
    s.all (fun t => decide (load t i.2.1 s ≤ i.1)) && decide ((s.map (· + 1)).sum ≤ i.2.2)

-- The load of a schedule given as a function on the tasks, task by task.
private theorem load_ofFn_eq_sum (t : ℕ) : ∀ (qs : List ℕ) (f : Fin qs.length → ℕ),
    load t qs (List.ofFn f) = (List.ofFn fun j => if f j = t then qs.get j else 0).sum
  | [], f => by simp [load]
  | q :: qs, f => by
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, load,
      load_ofFn_eq_sum t qs (fun j => f j.succ)]
    rfl

-- The load of a schedule given as a function on the tasks is the total size of the tasks it
-- starts at `t`.
private theorem load_ofFn (t : ℕ) (qs : List ℕ) (f : Fin qs.length → ℕ) :
    load t qs (List.ofFn f) = (Finset.univ.filter fun j => f j = t).sum fun j => qs.get j := by
  rw [load_ofFn_eq_sum, List.sum_ofFn, Finset.sum_filter]

-- No task is started at a time that the start times do not contain.
private theorem load_eq_zero {t : ℕ} : ∀ (qs ss : List ℕ), t ∉ ss → load t qs ss = 0
  | [], _, _ => by simp [load]
  | _ :: _, [], _ => by simp [load]
  | q :: qs, a :: ss, h => by
    simp only [List.mem_cons, not_or] at h
    simp [load, Ne.symm h.1, load_eq_zero qs ss h.2]

-- A list as the function on its positions.
private theorem eq_ofFn_get {n : ℕ} (s : List ℕ) (hl : n = s.length) :
    s = List.ofFn fun j : Fin n => s.get (j.cast hl) := by
  subst hl
  exact (List.ofFn_get s).symm

/-- **Soundness.** A passing certificate gives a well-formed instance with a schedule whose total
completion time is at most `K`. -/
private theorem check_sound {i : UnitParallelTaskInstance} {s : Certificate}
    (h : check i s = true) : WellFormed i ∧ UnitParallelTaskCompletionTimeFeasible i := by
  obtain ⟨m, qs, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, hqs⟩, hK⟩, hl⟩, hload⟩, htot⟩ := h
  have hs := eq_ofFn_get s hl
  refine ⟨⟨hm, fun q hq => ?_, hK⟩, fun j => s.get (j.cast hl), fun t => ?_, ?_⟩
  · simpa using hqs q hq
  · dsimp only
    rw [← load_ofFn t qs (fun j => s.get (j.cast hl)), ← hs]
    by_cases ht : t ∈ s
    · exact hload t ht
    · rw [load_eq_zero qs s ht]
      exact Nat.zero_le _
  · dsimp only
    have hsum : (s.map (· + 1)).sum = ∑ j : Fin qs.length, (s.get (j.cast hl) + 1) := by
      conv_lhs => rw [hs]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    exact hsum ▸ htot

/-- **Completeness.** A well-formed instance with a schedule whose total completion time is at
most `K` passes the certificate of its start times. -/
private theorem check_complete {i : UnitParallelTaskInstance} (hw : WellFormed i)
    {f : Fin i.2.1.length → ℕ}
    (hload : ∀ t, ((Finset.univ.filter fun j => f j = t).sum fun j => i.2.1.get j) ≤ i.1)
    (htot : ∑ j, (f j + 1) ≤ i.2.2) : check i (List.ofFn f) = true := by
  obtain ⟨m, qs, K⟩ := i
  obtain ⟨hm, hqs, hK⟩ := hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_ofFn]
  refine ⟨⟨⟨⟨⟨hm, fun q hq => by simpa using hqs q hq⟩, hK⟩, trivial⟩, fun t _ => ?_⟩, ?_⟩
  · rw [load_ofFn]
    exact hload t
  · rw [List.map_ofFn, List.sum_ofFn]
    exact htot

/-! ### The check on raw bit strings -/

-- A size `q` with `0 < q ≤ m`, read on `delimit m ++ q`.
private def sizeOkRaw (M q : List Bool) : Bool :=
  !q.isEmpty && !decide (decodeNat M < decodeNat q)

-- The load at the time `t` is at most `m`, read on `delimit (delimit m ++ delimit Q ++ S) ++ t`,
-- where `Q` lists the sizes and `S` the start times.
private def loadOkRaw (c t : List Bool) : Bool :=
  !decide (decodeNat (firstFrame c) < decodeNat (loadRaw (delimit t ++ afterFrame c)))

-- The check on a raw instance `x = delimit m ++ delimit Q ++ K` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  !(firstFrame x).isEmpty && allF sizeOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    all2 (fun _ _ _ => true) [] (firstFrame (afterFrame x)) w &&
    allF loadOkRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ w)) w &&
    !decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (totalRaw w))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := UnitParallelTaskInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

-- A payload is nonempty exactly when its value is positive.
private theorem not_isEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  by_cases h : p = []
  · subst h
    rfl
  · have h0 : decodeNat p ≠ 0 := fun h0 => h ((decodeNat_eq_zero_iff p).mp h0)
    simp [h, Nat.pos_of_ne_zero h0]

-- A negated strict comparison of naturals is the reverse non-strict one.
private theorem not_decide_lt (a b : ℕ) : (!decide (a < b)) = decide (b ≤ a) := by
  by_cases h : b ≤ a
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : UnitParallelTaskInstance} {s : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some s) : checkRaw x w = check i s := by
  obtain ⟨m, qs, K⟩ := i
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hQ, hK⟩ := decode_pair_fields hx₁
  have em := decodeNat_eq_of_decode hM
  have eK := decodeNat_eq_of_decode hK
  have hsize : allF sizeOkRaw (firstFrame x) (firstFrame (afterFrame x)) =
      qs.all fun q => decide (0 < q) && decide (q ≤ m) := by
    rw [allF_decode hQ]
    intro b q hb
    rw [sizeOkRaw, not_isEmpty_eq, decodeNat_eq_of_decode hb, em, not_decide_lt]
  have hlen : all2 (fun _ _ _ => true) [] (firstFrame (afterFrame x)) w =
      decide (qs.length = s.length) := by
    rw [all2_decode (Q := fun _ _ => true) hQ hw (fun _ _ _ _ _ _ => rfl)]
    simp
  have htot : (!decide (K < decodeNat (totalRaw w))) = decide ((s.map (· + 1)).sum ≤ K) := by
    rw [totalRaw_eq hw, decode_encodeNat, not_decide_lt]
  simp only [checkRaw, check]
  rw [not_isEmpty_eq, em, hsize, not_isEmpty_eq (afterFrame (afterFrame x)), eK, hlen, htot]
  by_cases hl : qs.length = s.length
  · rw [allF_decode (Q := fun t => decide (load t qs s ≤ m)) hw]
    intro b t hb
    rw [loadOkRaw, firstFrame_delimit, afterFrame_delimit, em, loadRaw_eq hQ hw hl,
      decode_encodeNat, decodeNat_eq_of_decode hb, not_decide_lt]
  · simp [hl]

private theorem verify_of_decode {x w : List Bool} {i : UnitParallelTaskInstance}
    {s : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some s) :
    verify (x, w) = check i s := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := UnitParallelTaskInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hSize : IsPolyTime fun s => sizeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (hA.comp polyIsEmpty)) (polyNotB (polyNatLt hF hA))
  have hLoad : IsPolyTime fun s => loadOkRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatLt (hF.comp hF) ((polyPack hA (hF.comp hA)).comp polyLoadRaw))
  have hTrue : IsPolyTime fun _ : List Bool => true := by
    simpa using polyHead (polyConst [true])
  have hM := hX.comp hF
  have hQ := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have h₁ := polyNotB (hM.comp polyIsEmpty)
  have h₂ := polyAllF hSize hM hQ
  have h₃ := polyNotB (hK.comp polyIsEmpty)
  have h₄ := polyAll2 (P := fun _ _ _ => true) hTrue (polyConst []) hQ hW
  have h₅ := polyAllF hLoad (polyPack hM (polyPack hQ hW)) hW
  have h₆ := polyNotB (polyNatLt hK (hW.comp polyTotalRaw))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and h₁ h₂) h₃) h₄) h₅) h₆

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable UnitParallelTaskInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_list_le (l : List ℕ) (b : ℕ) (h : ∀ a ∈ l, a.size ≤ b) :
    (bitEncode l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun c hc => h c (by simp [hc])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons]
    have hmul : (l.length + 1) * (2 * b + 1) = l.length * (2 * b + 1) + (2 * b + 1) :=
      Nat.succ_mul _ _
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

/-- **The certificate is short.** The start times of a schedule whose total completion time is at
most `K` are at most `3 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificate_le {x : List Bool} {i : UnitParallelTaskInstance}
    (hx : bitDecode x = some i) {f : Fin i.2.1.length → ℕ} (htot : ∑ j, (f j + 1) ≤ i.2.2) :
    (bitEncode (List.ofFn f)).length ≤ 3 * (x.length + 1) ^ 2 := by
  obtain ⟨m, qs, K⟩ := i
  change ∑ j, (f j + 1) ≤ K at htot
  have hn : qs.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨-, hK⟩ := decode_pair_fields hx₁
  have hKs : K.size ≤ x.length + 1 := by
    have h₁ := size_decodeNat_le (afterFrame (afterFrame x))
    rw [decodeNat_eq_of_decode hK] at h₁
    have h₂ := length_afterFrame_le (afterFrame x)
    have h₃ := length_afterFrame_le x
    omega
  have hsize : ∀ a ∈ List.ofFn f, a.size ≤ K.size := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have : f j + 1 ≤ K :=
      le_trans (Finset.single_le_sum (f := fun j => f j + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)) htot
    exact Nat.size_le_size (by omega)
  have hl := length_encode_list_le _ _ hsize
  rw [List.length_ofFn] at hl
  calc (bitEncode (List.ofFn f)).length ≤ qs.length * (2 * K.size + 1) := hl
    _ ≤ x.length * (2 * (x.length + 1) + 1) := Nat.mul_le_mul hn (by omega)
    _ ≤ 3 * (x.length + 1) ^ 2 := by nlinarith

/-- **UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound (`P|sizeⱼ, pⱼ = 1|∑ Cⱼ`)
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem unitParallelTaskCompletionTime_mem_NP :
    unitParallelTaskCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnitParallelTaskInstance) x with
  | none =>
    simp [unitParallelTaskCompletionTimeDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [unitParallelTaskCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, f, hload, htot⟩
      refine ⟨bitEncode (List.ofFn f), ?_, ?_⟩
      · simpa using length_certificate_le hx htot
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hload htot
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some s =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime
