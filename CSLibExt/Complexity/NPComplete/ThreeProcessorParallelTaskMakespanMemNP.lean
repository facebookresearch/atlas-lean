/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# THREE-PROCESSOR PARALLEL TASK SCHEDULING `P3|size_i|Cmax` belongs to NP

A certificate lists one record `(ι, s, W)` per task: an index `ι`, the start time `s` of the task,
and a list `W` of pairs `(m, c)`. The check `check ts K recs` asks that there are as many records as
tasks; that every task `(p, z)` has `p > 0` and `1 ≤ z ≤ 3` and completes by the bound, `s + p ≤ K`;
that the indices increase from one record to the next; and that the list `W` of every record has at
most three entries and contains the pairs `(ι_k, c)`, `c < z_k`, of every task `k` running at the
start time `s` of the record (`s_k ≤ s < s_k + p_k`). Start times are only compared, never
enumerated, so the certificate stays short when `K` is large.

* `check_sound`: the pairs of the tasks running at a start time are distinct entries of its list,
  so these tasks have total size at most `3`; at any time, the tasks running then all run at the
  latest start time among them (`cap_of_starts`).
* `check_complete`: the start times of a feasible schedule pass, with the position of each task as
  its index and the pairs of the tasks running at each start time as its list; the certificate has
  at most `80 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The comparisons `u < s + p` with a sum use `polyLtAdd`, a bounded loop that reads
  the three binary numbers one bit at a time with a carry.
* `threeProcessorParallelTaskMakespan_mem_NP`: THREE-PROCESSOR PARALLEL TASK SCHEDULING
  `P3|size_i|Cmax` belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Comparing a binary natural with a sum of two

The loop follows the private comparison loop (`stepC`, `compare`) of
`CSLibExt/Computability/Complexity/PolynomialEncoding/FrameLoop.lean`, with a carry; `bitsVal_eq'`,
`cmp_bit'` and `bitsVal_normalizeNat'` are its private `bitsVal_eq`, `cmp_bit` and
`bitsVal_normalizeNat`. Other membership proofs carry similar private binary arithmetic (the
increment of `CSLibExt/Complexity/NPComplete/FlowShopScheduling/Membership.lean`, for example); the
comparison here can be folded with them into one shared lemma. -/

private theorem bitsVal_eq' (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

-- The comparison of `c` with `a + b + cy`, given that the bits already read decided `lt`:
-- `lt` says whether the low part of `c` is below the low part of the sum.
private def cmpVal (a b c : List Bool) (cy lt : Bool) : Bool :=
  if bitsVal c = bitsVal a + bitsVal b + cy.toNat then lt
  else decide (bitsVal c < bitsVal a + bitsVal b + cy.toNat)

-- The state `delimit a ++ delimit b ++ delimit c ++ [cy, lt]`: the bits of `a`, `b` and `c` still
-- to read (least significant first), the carry, and the comparison of the bits read so far.
private def stA (a b c : List Bool) (cy lt : Bool) : List Bool :=
  delimit a ++ (delimit b ++ (delimit c ++ [cy, lt]))

-- One step reads one bit of each number: the sum bit `z`, the new carry, and the new verdict.
private def stepA (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let v := afterFrame (afterFrame (afterFrame s))
  let x := a.headD false
  let y := b.headD false
  let cy := v.headD false
  let z := (x ^^ y) ^^ cy
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [x && y || cy && (x ^^ y), if c.headD false == z then v.tail.headD false else z]))

private theorem stepA_stA (a b c : List Bool) (cy lt : Bool) :
    stepA (stA a b c cy lt) =
      stA a.tail b.tail c.tail
        (a.headD false && b.headD false || cy && (a.headD false ^^ b.headD false))
        (if c.headD false == ((a.headD false ^^ b.headD false) ^^ cy) then lt
          else (a.headD false ^^ b.headD false) ^^ cy) := by
  simp [stepA, stA]

private theorem cmp_bit' (x y : Bool) (A B : ℕ) (lt : Bool) :
    (if A = B then (if (x == y) = true then lt else y) else decide (A < B)) =
      (if x.toNat + 2 * A = y.toNat + 2 * B then lt
        else decide (x.toNat + 2 * A < y.toNat + 2 * B)) := by
  rcases lt_trichotomy A B with h | h | h
  · have h₁ : x.toNat + 2 * A ≠ y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    have h₂ : x.toNat + 2 * A < y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    simp [h.ne, h, h₁, h₂]
  · subst h
    cases x <;> cases y <;> simp
  · have h₁ : x.toNat + 2 * A ≠ y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    have h₂ : ¬ x.toNat + 2 * A < y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    simp [h.ne', h₁, h₂, not_lt.mpr h.le]

-- A step keeps the comparison value.
private theorem cmpVal_step (a b c : List Bool) (cy lt : Bool) :
    cmpVal a.tail b.tail c.tail
        (a.headD false && b.headD false || cy && (a.headD false ^^ b.headD false))
        (if c.headD false == ((a.headD false ^^ b.headD false) ^^ cy) then lt
          else (a.headD false ^^ b.headD false) ^^ cy) =
      cmpVal a b c cy lt := by
  unfold cmpVal
  rw [bitsVal_eq' a, bitsVal_eq' b, bitsVal_eq' c]
  generalize a.headD false = x
  generalize b.headD false = y
  generalize c.headD false = w
  generalize bitsVal a.tail = A
  generalize bitsVal b.tail = B
  generalize bitsVal c.tail = C
  have key : x.toNat + 2 * A + (y.toNat + 2 * B) + cy.toNat =
      ((x ^^ y) ^^ cy).toNat + 2 * (A + B + (x && y || cy && (x ^^ y)).toNat) := by
    cases x <;> cases y <;> cases cy <;> simp <;> omega
  rw [key, ← cmp_bit']

private theorem stepA_iterate : ∀ (k : ℕ) (a b c : List Bool) (cy lt : Bool),
    a.length ≤ k → b.length ≤ k → c.length ≤ k →
      stepA^[k + 1] (stA a b c cy lt) = stA [] [] [] false (cmpVal a b c cy lt) := by
  intro k
  induction k with
  | zero =>
    intro a b c cy lt ha hb hc
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    cases cy <;> simp [stepA_stA, cmpVal, bitsVal]
  | succ k ih =>
    intro a b c cy lt ha hb hc
    rw [Function.iterate_succ_apply, stepA_stA, ih _ _ _ _ _ (by simp; omega) (by simp; omega)
      (by simp; omega), cmpVal_step]

private theorem length_stepA (s : List Bool) : (stepA s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [stepA, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyStepA : IsPolyTime stepA := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := polyHead hF
  have hy := polyHead (hA.comp hF)
  have hw := polyHead ((hA.comp hA).comp hF)
  have hcy := polyHead ((hA.comp hA).comp hA)
  have hlt := polyHead (((hA.comp hA).comp hA).comp polyTail)
  have hxy := combine (fun p q => p ^^ q) hx hy
  have hz := combine (fun p q => p ^^ q) hxy hcy
  have hcy' := combine Bool.or (combine Bool.and hx hy) (combine Bool.and hcy hxy)
  have hlt' := polyIteB (combine (fun p q => p == q) hw hz) hlt hz
  exact polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyPack (((hA.comp hA).comp hF).comp polyTail)
      (polyAppend (hcy'.comp isPolyTime_singleton) (hlt'.comp isPolyTime_singleton))))

-- The comparison of `normalizeNat c` with `normalizeNat a + normalizeNat b` on the raw triple
-- `delimit a ++ delimit b ++ c`.
private def addCmp (s : List Bool) : List Bool :=
  let t := stA (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s))
    (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s)))
    (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))) false false
  afterFrame (afterFrame (afterFrame (stepA^[(bitEncode t).length + 1] t)))

private theorem polyAddCmp : IsPolyTime addCmp := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hinit : IsPolyTime fun s => stA (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s))
      (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s)))
      (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))) false false :=
    polyPack (hF.comp hN) (polyPack ((hA.comp hF).comp hN)
      (polyPack ((hA.comp hA).comp hN) (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
        [false, false])))
  have hiter := IsPolyTime.iterate polyStepA 15 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepA t
    omega)
  exact (hinit.comp hiter).comp ((hA.comp hA).comp hA)

private theorem bitsVal_normalizeNat' (p : List Bool) :
    bitsVal (Cslib.Complexity.FramedCNF.normalizeNat p) = decodeNat p := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem addCmp_eq (s : List Bool) :
    addCmp s = [false, decide (decodeNat (afterFrame (afterFrame s)) <
      decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)))] := by
  simp only [addCmp]
  rw [length_bitEncode_bits, stepA_iterate]
  · simp only [stA, afterFrame_delimit, cmpVal, bitsVal_normalizeNat', Bool.toNat_false,
      Nat.add_zero]
    split <;> simp_all
  all_goals simp only [stA, List.length_append, length_delimit, List.length_cons,
    List.length_nil]; omega

/-- `c < a + b` on binary naturals is polynomial-time to test. -/
private theorem polyLtAdd {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (c s) < decodeNat (a s) + decodeNat (b s)) := by
  have h := polyHead ((polyPack ha (polyPack hb hc)).comp (polyAddCmp.comp polyTail))
  simpa [Function.comp_def, addCmp_eq] using h

/-! ### The check on decoded instances -/

/-- A certificate record `(ι, s, W)` of a task: an index `ι`, the start time `s`, and the list `W`
of the pairs `(m, c)`, unit `c` of the task of index `m`, for the tasks running at time `s`. -/
private abbrev Rec := ℕ × ℕ × List (ℕ × ℕ)

/-- The certificate: one record per task. -/
private abbrev Certificate := List Rec

/-- A task `(p, z)` with record `(ι, s, W)`: `0 < p`, `0 < z ≤ 3` and `s + p ≤ K`. -/
private def taskOk (K : ℕ) (t : ℕ × ℕ) (r : Rec) : Bool :=
  decide (0 < t.1) && decide (0 < t.2) && !decide (3 < t.2) && !decide (K < r.2.1 + t.1)

/-- The task `(p, z)` with record `(ι, s, W)` runs at time `u`: `s ≤ u < s + p`. -/
private def runsAt (u : ℕ) (t : ℕ × ℕ) (r : Rec) : Bool :=
  !decide (u < r.2.1) && decide (u < r.2.1 + t.1)

/-- The pair `(m, c)` is listed in `W`. -/
private def listed (W : List (ℕ × ℕ)) (m c : ℕ) : Bool :=
  W.any fun q => decide (q.1 = m) && decide (q.2 = c)

/-- The units `c < z` of the task of index `ι` are listed in `W`, for `z ≤ 3`. -/
private def covers (W : List (ℕ × ℕ)) (ι z : ℕ) : Bool :=
  (!decide (0 < z) || listed W ι 0) && (!decide (1 < z) || listed W ι 1) &&
    (!decide (2 < z) || listed W ι 2)

/-- The check at the start time `u` of a record with list `W`: `W` has at most three entries and
lists the units of every task running at `u`. -/
private def rowOk (ts : List (ℕ × ℕ)) (recs : Certificate) (r : Rec) : Bool :=
  !decide (3 < r.2.2.length) &&
    (decide (ts.length = recs.length) &&
      (ts.zip recs).all fun p => !runsAt r.2.1 p.1 p.2 || covers r.2.2 p.2.1 p.1.2)

/-- Consecutive records have increasing indices. -/
private def chainOk : Certificate → Bool
  | r :: r' :: rs => decide (r.1 < r'.1) && chainOk (r' :: rs)
  | _ => true

/-- The check of a certificate against a decoded instance. -/
private def check (ts : List (ℕ × ℕ)) (K : ℕ) (recs : Certificate) : Bool :=
  (decide (ts.length = recs.length) && (ts.zip recs).all fun p => taskOk K p.1 p.2) &&
    chainOk recs && recs.all (rowOk ts recs)

private theorem pairwise_of_chainOk : ∀ {recs : Certificate}, chainOk recs = true →
    (recs.map Prod.fst).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | r :: r' :: rs, h => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_chainOk h.2
    simp only [List.map_cons] at ih ⊢
    refine List.Pairwise.cons (fun a ha => ?_) ih
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons ih ha)

private theorem chainOk_of_pairwise : ∀ {recs : Certificate},
    (recs.map Prod.fst).Pairwise (· < ·) → chainOk recs = true
  | [], _ => rfl
  | [_], _ => rfl
  | r :: r' :: rs, h => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h.1.1, chainOk_of_pairwise ?_⟩
    simpa only [List.map_cons, List.pairwise_cons] using h.2

private theorem lt_of_len {ts : List (ℕ × ℕ)} {recs : Certificate}
    (hlen : ts.length = recs.length) {j : ℕ} (hj : j < ts.length) : j < recs.length :=
  hlen ▸ hj

private theorem zip_mem {ts : List (ℕ × ℕ)} {recs : Certificate} (hlen : ts.length = recs.length)
    (j : ℕ) (hj : j < ts.length) : (ts[j], recs[j]'(hlen ▸ hj)) ∈ ts.zip recs := by
  have hz : j < (ts.zip recs).length := by simp only [List.length_zip]; omega
  have := List.getElem_mem hz
  simpa [List.getElem_zip] using this

private theorem covers_iff {W : List (ℕ × ℕ)} {ι z : ℕ} (hz : z ≤ 3) :
    covers W ι z = true ↔ ∀ c < z, (ι, c) ∈ W := by
  have hl : ∀ c, listed W ι c = true ↔ (ι, c) ∈ W := by
    intro c
    simp only [listed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, h₁, h₂⟩
      rwa [← h₁, ← h₂]
    · intro h
      exact ⟨_, h, rfl, rfl⟩
  simp only [covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    hl]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ c hc
    have hc3 : c < 3 := by omega
    interval_cases c
    · exact h0.resolve_left (by omega)
    · exact h1.resolve_left (by omega)
    · exact h2.resolve_left (by omega)
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hc : 0 < z
      · exact Or.inr (h 0 hc)
      · exact Or.inl hc
    · by_cases hc : 1 < z
      · exact Or.inr (h 1 hc)
      · exact Or.inl hc
    · by_cases hc : 2 < z
      · exact Or.inr (h 2 hc)
      · exact Or.inl hc

/-- The tasks running at time `u` under start times `s`. -/
private abbrev running (ts : List (ℕ × ℕ)) (s : Fin ts.length → ℕ) (u : ℕ) :
    Finset (Fin ts.length) :=
  Finset.univ.filter fun j => s j ≤ u ∧ u < s j + (ts.get j).1

/-- **Start times suffice.** If the total size of the running tasks is at most `3` at every start
time, it is at most `3` at every time: the tasks running at a time `u` all run at the latest start
time among them. -/
private theorem cap_of_starts {ts : List (ℕ × ℕ)} {s : Fin ts.length → ℕ}
    (h : ∀ j, ∑ k ∈ running ts s (s j), (ts.get k).2 ≤ 3) (u : ℕ) :
    ∑ k ∈ running ts s u, (ts.get k).2 ≤ 3 := by
  rcases (running ts s u).eq_empty_or_nonempty with he | hne
  · simp [he]
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ s hne
    refine le_trans (Finset.sum_le_sum_of_subset fun k hk => ?_) (h j)
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk ⊢
    exact ⟨hmax k (by simpa [running] using hk), by omega⟩

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem check_sound {ts : List (ℕ × ℕ)} {K : ℕ} {recs : Certificate}
    (h : check ts K recs = true) :
    WellFormed (ts, K) ∧ ThreeProcessorParallelTaskMakespanFeasible (ts, K) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, htask⟩, hchain⟩, hrow⟩ := h
  have hT : ∀ (j : ℕ) (hj : j < ts.length), taskOk K ts[j] (recs[j]'(hlen ▸ hj)) = true :=
    fun j hj => htask _ (zip_mem hlen j hj)
  simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at hT
  have hpw := pairwise_of_chainOk hchain
  have hinj : ∀ (k k' : ℕ) (hk : k < recs.length) (hk' : k' < recs.length),
      recs[k].1 = recs[k'].1 → k = k' := by
    intro k k' hk hk' he
    rw [List.pairwise_iff_getElem] at hpw
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have := hpw k k' (by simpa using hk) (by simpa using hk') hl
      simp only [List.getElem_map] at this
      omega
    · have := hpw k' k (by simpa using hk') (by simpa using hk) hl
      simp only [List.getElem_map] at this
      omega
  refine ⟨fun t ht => ?_, fun j => (recs[(j : ℕ)]'(lt_of_len hlen j.2)).2.1, fun j => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩ := hT j hj
    exact ⟨h₁, h₂, h₃⟩
  · have := (hT j j.2).2
    simp only [List.get_eq_getElem]
    omega
  · apply cap_of_starts
    intro j
    have hr := hrow _ (List.getElem_mem (lt_of_len hlen j.2))
    simp only [rowOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hr
    obtain ⟨hW, -, hcov⟩ := hr
    set r := recs[(j : ℕ)]'(lt_of_len hlen j.2)
    set R := running ts (fun j => (recs[(j : ℕ)]'(lt_of_len hlen j.2)).2.1) r.2.1
    -- The units `(ι_k, c)` of the running tasks `k` are distinct entries of `W`.
    let S : Finset (ℕ × ℕ) := R.biUnion fun k =>
      (Finset.range (ts.get k).2).image fun c => ((recs[(k : ℕ)]'(lt_of_len hlen k.2)).1, c)
    have hsub : S ⊆ r.2.2.toFinset := by
      intro q hq
      simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hq
      obtain ⟨k, hk, c, hc, rfl⟩ := hq
      simp only [R, running, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hc' := hcov _ (zip_mem hlen k k.2)
      dsimp only at hc'
      have hrun : runsAt r.2.1 ts[(k : ℕ)] (recs[(k : ℕ)]'(lt_of_len hlen k.2)) = true := by
        simp only [List.get_eq_getElem] at hk
        simp only [runsAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
          decide_eq_true_eq]
        omega
      have hcv := hc'.resolve_left (by rw [hrun]; simp)
      rw [covers_iff (by simpa [List.get_eq_getElem] using (hT k k.2).1.2)] at hcv
      exact List.mem_toFinset.mpr (hcv c (by simpa [List.get_eq_getElem] using hc))
    have hcard : S.card = ∑ k ∈ R, (ts.get k).2 := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab),
          Finset.card_range]
      · intro k _ k' _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq hq'
        simp only [Finset.mem_image, Finset.mem_range] at hq hq'
        obtain ⟨c, -, rfl⟩ := hq
        obtain ⟨c', -, he⟩ := hq'
        simp only [Prod.mk.injEq] at he
        exact hne (Fin.ext (hinj _ _ _ _ he.1.symm))
    calc ∑ k ∈ R, (ts.get k).2 = S.card := hcard.symm
      _ ≤ r.2.2.toFinset.card := Finset.card_le_card hsub
      _ ≤ r.2.2.length := List.toFinset_card_le _
      _ ≤ 3 := hW

/-- The units of the tasks running at time `u`, in the certificate of start times `s`. -/
private def unitsAt (ts : List (ℕ × ℕ)) (s : Fin ts.length → ℕ) (u : ℕ) : List (ℕ × ℕ) :=
  (List.finRange ts.length).flatMap fun k =>
    if s k ≤ u ∧ u < s k + (ts.get k).1 then (List.range (ts.get k).2).map fun c => ((k : ℕ), c)
    else []

/-- The certificate of start times `s`. -/
private def certificateOf (ts : List (ℕ × ℕ)) (s : Fin ts.length → ℕ) : Certificate :=
  List.ofFn fun j => ((j : ℕ), s j, unitsAt ts s (s j))

private theorem length_unitsAt (ts : List (ℕ × ℕ)) (s : Fin ts.length → ℕ) (u : ℕ) :
    (unitsAt ts s u).length = ∑ k ∈ running ts s u, (ts.get k).2 := by
  rw [unitsAt, List.length_flatMap, Finset.sum_filter, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  split <;> simp

private theorem mem_unitsAt {ts : List (ℕ × ℕ)} {s : Fin ts.length → ℕ} {u : ℕ}
    {k : Fin ts.length} (hk : s k ≤ u ∧ u < s k + (ts.get k).1) {c : ℕ} (hc : c < (ts.get k).2) :
    ((k : ℕ), c) ∈ unitsAt ts s u := by
  simp only [unitsAt, List.mem_flatMap, List.mem_finRange, true_and]
  simp only [List.get_eq_getElem] at hk hc
  exact ⟨k, by simp [hk, hc]⟩

/-- **Completeness.** A well-formed instance with a feasible schedule passes the certificate of
its start times. -/
private theorem check_complete {ts : List (ℕ × ℕ)} {K : ℕ} (hw : WellFormed (ts, K))
    {s : Fin ts.length → ℕ} (hs : ∀ j, s j + (ts.get j).1 ≤ K)
    (hcap : ∀ u, ∑ k ∈ running ts s u, (ts.get k).2 ≤ 3) :
    check ts K (certificateOf ts s) = true := by
  have hlen : ts.length = (certificateOf ts s).length := by simp [certificateOf]
  have hget : ∀ (j : ℕ) (hj : j < ts.length),
      (certificateOf ts s)[j]'(hlen ▸ hj) = (j, s ⟨j, hj⟩, unitsAt ts s (s ⟨j, hj⟩)) := by
    intro j hj
    simp [certificateOf]
  have hzip : ∀ p ∈ ts.zip (certificateOf ts s), ∃ (j : ℕ) (hj : j < ts.length),
      p = (ts[j], (j, s ⟨j, hj⟩, unitsAt ts s (s ⟨j, hj⟩))) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < ts.length := by simp only [List.length_zip] at hj; omega
    exact ⟨j, hj', by rw [List.getElem_zip, hget j hj']⟩
  have hwf : ∀ (j : ℕ) (hj : j < ts.length), 0 < ts[j].1 ∧ 1 ≤ ts[j].2 ∧ ts[j].2 ≤ 3 :=
    fun j hj => hw _ (List.getElem_mem hj)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hlen, fun p hp => ?_⟩, ?_⟩, fun r hr => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := hzip p hp
    have := hs ⟨j, hj⟩
    have := hwf j hj
    simp only [List.get_eq_getElem] at *
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    omega
  · apply chainOk_of_pairwise
    simp only [certificateOf, List.map_ofFn]
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hij
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj' : j < ts.length := by simpa [certificateOf] using hj
    rw [hget j hj']
    simp only [rowOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨by rw [length_unitsAt]; exact hcap _, hlen, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := hzip p hp
    simp only [runsAt]
    by_cases hrun : s ⟨k, hk⟩ ≤ s ⟨j, hj'⟩ ∧ s ⟨j, hj'⟩ < s ⟨k, hk⟩ + ts[k].1
    · refine Or.inr ((covers_iff (hwf k hk).2.2).mpr fun c hc => ?_)
      exact mem_unitsAt (k := ⟨k, hk⟩) (by simpa using hrun) (by simpa using hc)
    · left
      rw [not_and_or, not_le, not_lt] at hrun
      rcases hrun with h₁ | h₁
      · simp [h₁]
      · simp [show ¬ s ⟨j, hj'⟩ < s ⟨k, hk⟩ + ts[k].1 by omega]

/-! ### The check on raw bit strings -/

/-- A task `t = delimit p ++ z` with a record `r = delimit ι ++ (delimit s ++ W)`, read with the
bound `K` as context. -/
private def taskOkRaw (K t r : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame t)) &&
    decide (decodeNat [] < decodeNat (afterFrame t)) &&
    !decide (decodeNat [true, true] < decodeNat (afterFrame t)) &&
    !decide (decodeNat K < decodeNat (firstFrame (afterFrame r)) + decodeNat (firstFrame t))

/-- The task `t` with record `r` runs at time `u`. -/
private def runsAtRaw (u t r : List Bool) : Bool :=
  !decide (decodeNat u < decodeNat (firstFrame (afterFrame r))) &&
    decide (decodeNat u < decodeNat (firstFrame (afterFrame r)) + decodeNat (firstFrame t))

/-- An entry `q = delimit m' ++ c'` of a list equals the pair `k = delimit m ++ c`. -/
private def pairEqRaw (k q : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame q) = decodeNat (afterFrame k))

/-- The units `c < z` of the task of index `ι` are listed in `W`. -/
private def coversRaw (W ι z : List Bool) : Bool :=
  (!decide (decodeNat [] < decodeNat z) || anyF pairEqRaw (delimit ι ++ []) W) &&
    (!decide (decodeNat [true] < decodeNat z) || anyF pairEqRaw (delimit ι ++ [true]) W) &&
    (!decide (decodeNat [false, true] < decodeNat z) ||
      anyF pairEqRaw (delimit ι ++ [false, true]) W)

/-- A task `t` with record `r`, read on the context `delimit u ++ W` of a row. -/
private def rowStepRaw (c t r : List Bool) : Bool :=
  !runsAtRaw (firstFrame c) t r || coversRaw (afterFrame c) (firstFrame r) (afterFrame t)

/-- A row: the record `r`, read on the context `delimit ts ++ recs`. -/
private def rowOkRaw (c r : List Bool) : Bool :=
  !frameLt [true, true] (afterFrame (afterFrame r)) &&
    all2 rowStepRaw (delimit (firstFrame (afterFrame r)) ++ afterFrame (afterFrame r))
      (firstFrame c) (afterFrame c)

/-- Consecutive records have increasing indices: the list against its tail followed by an empty
sentinel frame. -/
private def chainRaw (w : List Bool) : Bool :=
  w.isEmpty || all2 (fun _ x y => y.isEmpty ||
    decide (decodeNat (firstFrame x) < decodeNat (firstFrame y))) [] w (afterFrame w ++ [false])

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 taskOkRaw (afterFrame x) (firstFrame x) w && chainRaw w &&
    allF rowOkRaw (delimit (firstFrame x) ++ w) w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ThreeProcessorParallelTaskMakespanInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem dn0 : decodeNat [] = 0 := rfl
private theorem dn1 : decodeNat [true] = 1 := rfl
private theorem dn2 : decodeNat [false, true] = 2 := rfl
private theorem dn3 : decodeNat [true, true] = 3 := rfl

private theorem taskOkRaw_eq (Kw t r : List Bool) {task : ℕ × ℕ} {rec : Rec}
    (ht : bitDecode t = some task) (hr : bitDecode r = some rec) :
    taskOkRaw Kw t r = taskOk (decodeNat Kw) task rec := by
  obtain ⟨p, z⟩ := task
  obtain ⟨ι, st, W⟩ := rec
  obtain ⟨hp, hz⟩ := decode_pair_fields ht
  obtain ⟨-, hr'⟩ := decode_pair_fields hr
  obtain ⟨hs, -⟩ := decode_pair_fields hr'
  simp only [taskOkRaw, taskOk, decodeNat_eq_of_decode hp, decodeNat_eq_of_decode hz,
    decodeNat_eq_of_decode hs, dn0, dn3]

private theorem coversRaw_eq (Ww ιw zw : List Bool) {W : List (ℕ × ℕ)}
    (hW : bitDecode Ww = some W) :
    coversRaw Ww ιw zw = covers W (decodeNat ιw) (decodeNat zw) := by
  have hl : ∀ cw : List Bool, anyF pairEqRaw (delimit ιw ++ cw) Ww =
      listed W (decodeNat ιw) (decodeNat cw) := by
    intro cw
    rw [listed, anyF_decode hW]
    intro q y hq
    obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
    simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hq₁,
      decodeNat_eq_of_decode hq₂]
  simp only [coversRaw, covers, hl, dn0, dn1, dn2]
  rfl

private theorem rowStepRaw_eq (uw Ww t r : List Bool) {W : List (ℕ × ℕ)} {task : ℕ × ℕ}
    {rec : Rec} (hW : bitDecode Ww = some W) (ht : bitDecode t = some task)
    (hr : bitDecode r = some rec) :
    rowStepRaw (delimit uw ++ Ww) t r =
      (!runsAt (decodeNat uw) task rec || covers W rec.1 task.2) := by
  obtain ⟨p, z⟩ := task
  obtain ⟨ι, st, W'⟩ := rec
  obtain ⟨hp, hz⟩ := decode_pair_fields ht
  obtain ⟨hι, hr'⟩ := decode_pair_fields hr
  obtain ⟨hs, -⟩ := decode_pair_fields hr'
  simp only [rowStepRaw, firstFrame_delimit, afterFrame_delimit, coversRaw_eq _ _ _ hW,
    runsAtRaw, runsAt, decodeNat_eq_of_decode hp, decodeNat_eq_of_decode hz,
    decodeNat_eq_of_decode hs, decodeNat_eq_of_decode hι]

private theorem rowOkRaw_eq (tsw w r : List Bool) {ts : List (ℕ × ℕ)} {recs : Certificate}
    {rec : Rec} (hts : bitDecode tsw = some ts) (hw : bitDecode w = some recs)
    (hr : bitDecode r = some rec) :
    rowOkRaw (delimit tsw ++ w) r = rowOk ts recs rec := by
  obtain ⟨ι, st, W⟩ := rec
  obtain ⟨-, hr'⟩ := decode_pair_fields hr
  obtain ⟨hs, hW⟩ := decode_pair_fields hr'
  simp only [rowOkRaw, rowOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hW, dn3]
  rw [all2_decode hts hw fun t r' task rec' ht hr'' =>
    rowStepRaw_eq _ _ t r' hW ht hr'', decodeNat_eq_of_decode hs]
  rfl

private theorem ne_nil_of_decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {b : List Bool} {a : α × β} (h : bitDecode b = some a) : b ≠ [] := by
  rintro rfl
  obtain ⟨p, r, he, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have := congrArg List.length he
  simp only [List.length_nil, List.length_append, length_delimit] at this
  omega

private theorem chain_frames : ∀ (b : List Bool) (rec : Rec) (bs : List (List Bool))
    (recs : Certificate), bitDecode b = some rec →
    List.Forall₂ (fun b r => bitDecode (α := Rec) b = some r) bs recs →
    (((b :: bs).zip (bs ++ [[]])).all fun p => p.2.isEmpty ||
      decide (decodeNat (firstFrame p.1) < decodeNat (firstFrame p.2))) = chainOk (rec :: recs)
  | b, rec, [], [], _, _ => by simp [chainOk]
  | b, rec, b' :: bs, rec' :: recs, hb, List.Forall₂.cons hb' hf => by
    have ih := chain_frames b' rec' bs recs hb' hf
    obtain ⟨h₁, -⟩ := decode_pair_fields hb
    obtain ⟨h₁', -⟩ := decode_pair_fields hb'
    have hne : b'.isEmpty = false := by
      simpa using ne_nil_of_decode_pair hb'
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, hne, Bool.false_or,
      decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₁'] at ih ⊢
    rw [ih]
    rfl

private theorem chainRaw_eq {w : List Bool} {recs : Certificate} (hw : bitDecode w = some recs) :
    chainRaw w = chainOk recs := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some recs at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have ew := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  subst ew
  cases hf with
  | nil => rfl
  | cons hb₀ hf' =>
    rename_i b rec bs' recs'
    have hd : delimit ([] : List Bool) = [false] := rfl
    have hs : afterFrame ((List.map delimit (b :: bs')).flatten) ++ [false] =
        ((bs' ++ [[]]).map delimit).flatten := by
      simp [hd]
    have hne : ((List.map delimit (b :: bs')).flatten).isEmpty = false := by
      cases b <;> simp [delimit]
    rw [chainRaw, hne, hs, Bool.false_or, all2_frames, ← chain_frames b rec bs' recs' hb₀ hf']
    simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {ts : List (ℕ × ℕ)} {K : ℕ} {recs : Certificate}
    (hx : bitDecode x = some (ts, K)) (hw : bitDecode w = some recs) :
    checkRaw x w = check ts K recs := by
  obtain ⟨hts, hK⟩ := decode_pair_fields hx
  simp only [checkRaw, check]
  rw [all2_decode hts hw fun t r task rec ht hr => taskOkRaw_eq _ t r ht hr,
    decodeNat_eq_of_decode hK, chainRaw_eq hw,
    allF_decode hw fun r rec hr => rowOkRaw_eq _ w r hts hw hr]

private theorem verify_of_decode {x w : List Bool} {ts : List (ℕ × ℕ)} {K : ℕ}
    {recs : Certificate} (hx : bitDecode x = some (ts, K)) (hw : bitDecode w = some recs) :
    verify (x, w) = check ts K recs := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ThreeProcessorParallelTaskMakespanInstance) x = none) (w : List Bool) :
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
  have h0 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst ([] : List Bool)
  have h1 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]
  have h2 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false, true]
  have h3 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true]
  have hT := hA.comp hF
  have hR := hA.comp hA
  have hTask : IsPolyTime fun s => taskOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt h0 (hT.comp hF))
      (polyNatLt h0 (hT.comp hA))) (polyNotB (polyNatLt h3 (hT.comp hA))))
      (polyNotB (polyLtAdd (hR.comp hT) (hT.comp hF) hF))
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq hT (hF.comp hF)) (polyNatEq hR (hF.comp hA))
  have hCovers : ∀ {Wm ιm zm : List Bool → List Bool}, IsPolyTime Wm → IsPolyTime ιm →
      IsPolyTime zm → IsPolyTime fun s => coversRaw (Wm s) (ιm s) (zm s) := by
    intro Wm ιm zm hWm hιm hzm
    exact combine Bool.and (combine Bool.and
      (combine Bool.or (polyNotB (polyNatLt h0 hzm)) (polyAnyF hPair (polyPack hιm h0) hWm))
      (combine Bool.or (polyNotB (polyNatLt h1 hzm)) (polyAnyF hPair (polyPack hιm h1) hWm)))
      (combine Bool.or (polyNotB (polyNatLt h2 hzm)) (polyAnyF hPair (polyPack hιm h2) hWm))
  have hStep : IsPolyTime fun s => rowStepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hu := hF.comp hF
    have hs := hR.comp hT
    have hRuns : IsPolyTime fun s => runsAtRaw (firstFrame (firstFrame s))
        (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
      combine Bool.and (polyNotB (polyNatLt hu hs)) (polyLtAdd hs (hT.comp hF) hu)
    exact combine Bool.or (polyNotB hRuns) (hCovers (hF.comp hA) (hR.comp hF) (hT.comp hA))
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyFrameLt h3 (hR.comp hA)))
      (polyAll2 hStep (polyPack (hR.comp hF) (hR.comp hA)) (hF.comp hF) (hF.comp hA))
  have hChainP : IsPolyTime fun s =>
      (fun (_ x y : List Bool) => y.isEmpty ||
        decide (decodeNat (firstFrame x) < decodeNat (firstFrame y)))
        (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (hR.comp polyIsEmpty) (polyNatLt (hT.comp hF) (hR.comp hF))
  have hChain : IsPolyTime fun s => chainRaw (W s) :=
    combine Bool.or (hW.comp polyIsEmpty) (polyAll2 hChainP h0 hW
      (polyAppend (hW.comp hA) (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
        [false])))
  exact combine Bool.and (combine Bool.and (polyAll2 hTask (hX.comp hA) (hX.comp hF) hW) hChain)
    (polyAllF hRow (polyPack (hX.comp hF) hW) hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ThreeProcessorParallelTaskMakespanInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem mem_unitsAt_iff {ts : List (ℕ × ℕ)} {s : Fin ts.length → ℕ} {u : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ unitsAt ts s u) : ∃ k : Fin ts.length, q.1 = k ∧ q.2 < (ts.get k).2 := by
  simp only [unitsAt, List.mem_flatMap, List.mem_finRange, true_and] at hq
  obtain ⟨k, hk⟩ := hq
  split at hk
  · simp only [List.mem_map, List.mem_range] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    exact ⟨k, rfl, hc⟩
  · simp at hk

/-- **The certificate is short.** The certificate of start times that complete by `K` has at most
`80 (|x| + 1)²` bits on an encoding `x` of a well-formed instance. -/
private theorem length_certificateOf_le {x : List Bool} {ts : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (ts, K)) (hw : WellFormed (ts, K)) {s : Fin ts.length → ℕ}
    (hs : ∀ j, s j + (ts.get j).1 ≤ K) (hcap : ∀ u, ∑ k ∈ running ts s u, (ts.get k).2 ≤ 3) :
    (bitEncode (certificateOf ts s)).length ≤ 80 * (x.length + 1) ^ 2 := by
  obtain ⟨T, Kw, rfl, hT, hK⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hn : ts.length ≤ T.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hT
  have hKs : K.size ≤ Kw.length + 1 := by
    have := size_decodeNat_le Kw
    rwa [decodeNat_eq_of_decode hK] at this
  have hidx : ∀ k : ℕ, k < ts.length → k.size ≤ ts.length := fun k hk =>
    Nat.size_le.mpr (lt_of_lt_of_le hk (Nat.lt_two_pow_self).le)
  have hunit : ∀ u, ∀ q ∈ unitsAt ts s u, (bitEncode q).length ≤ 2 * ts.length + 3 := by
    intro u q hq
    obtain ⟨k, hk1, hk2⟩ := mem_unitsAt_iff hq
    have hz := (hw _ (List.get_mem ts k)).2.2
    have hc : q.2.size ≤ 2 := Nat.size_le.mpr (by omega)
    have hk := hidx q.1 (by rw [hk1]; exact k.2)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hrec : ∀ r ∈ certificateOf ts s, (bitEncode r).length ≤
      14 * ts.length + 2 * K.size + 23 := by
    intro r hr
    simp only [certificateOf, List.mem_ofFn] at hr
    obtain ⟨j, rfl⟩ := hr
    have hW := length_encode_list_le _ _ (hunit (s j))
    rw [length_unitsAt] at hW
    have hW3 := hcap (s j)
    have hsj : (s j).size ≤ K.size := Nat.size_le_size (le_trans (Nat.le_add_right _ _) (hs j))
    have hj := hidx j j.2
    change (delimit (bitEncode (j : ℕ)) ++ (delimit (bitEncode (s j)) ++
      bitEncode (unitsAt ts s (s j)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have : (∑ k ∈ running ts s (s j), (ts.get k).2) * (2 * (2 * ts.length + 3) + 1) ≤
        3 * (2 * (2 * ts.length + 3) + 1) := Nat.mul_le_mul_right _ hW3
    omega
  have hl := length_encode_list_le _ _ hrec
  have hlen : (certificateOf ts s).length = ts.length := by simp [certificateOf]
  rw [hlen] at hl
  simp only [List.length_append, length_delimit]
  have h₁ : ts.length * (2 * (14 * ts.length + 2 * K.size + 23) + 1) ≤
      T.length * (2 * (14 * T.length + 2 * (Kw.length + 1) + 23) + 1) :=
    Nat.mul_le_mul hn (by omega)
  nlinarith

/-- **THREE-PROCESSOR PARALLEL TASK SCHEDULING `P3|size_i|Cmax` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorParallelTaskMakespan_mem_NP :
    threeProcessorParallelTaskMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ThreeProcessorParallelTaskMakespanInstance) x with
  | none =>
    simp [threeProcessorParallelTaskMakespanDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨ts, K⟩ := i
    simp only [threeProcessorParallelTaskMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hs, hcap⟩
      refine ⟨bitEncode (certificateOf ts s), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw hs hcap
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hs hcap
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some recs =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespan
