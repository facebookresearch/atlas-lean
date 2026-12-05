/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding
public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.ObjectiveTable
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Serial-read bit cost of Theorem 3 from the tables `u` and `g`

`BitCost` reads table entries for free. Here the procedure reads its input the way Conitzer
and Sandholm's Definitions 1 and 5 supply it, the utility table `u`, the objective table `g`,
the type weights (their prior `γ`) and the threshold, with no separate decomposition `v`, and
reaches every input entry by a counted serial walk.

## Input and cost model

An `SInstance` holds `u` and `g` as lists of rows of binary rationals (`BQ`), the type weights
as a list, and the threshold. The numbers of types `n + 1` and outcomes `m + 1` are parameters of
the procedures in this file; `SerialBits` reads them from a header of a self-delimiting bit
encoding and validates the tables against them. Costs are counted in Cslib's `TimeM ℕ`;
every tick is a step of an explicit recursive program. The programs of this file recurse
structurally; the additions and comparisons of `BitCost` (`addC`, `leAux`) recurse on a pair of
bit lists by well-founded recursion, so `decide` does not evaluate them, but their equations
rewrite.

Charged:

* reaching an input entry: `readT l i` walks from the head of `l` past the first `i` entries
  bit by bit and copies entry `i` (`readT_time_le`); `read2T t θ o` first walks past `θ`
  whole rows (`read2T_time_le`); `rowT t θ` walks past `θ` rows and copies row `θ`
  (`rowT_time_le`);
* every bit step of the arithmetic of `BitCost`, plus `subQT` (one tick for the sign swap) and
  `eqQT` (two comparisons);
* one tick per iteration of the check loop (`allLoopT`);
* every bit written to the output (`pushT`, `pushEncBitsT`, `pushUnaryT`).

Not charged: loop control (a loop index and the program text indexed by it), the outcome
index carried by the recursion of the row scan (one `Fin (m + 1)` per frame, depth `m`), and
keeping the head pointers of the input lists. Between iterations, the check keeps one Boolean
(`allLoopT`) and the weighted-sum loop one binary rational (`wsumLoopT`); no table of
intermediate results is formed. The only whole row copied is the current objective row, one at
a time, and every access to it is a serial read (`ltAtT`). The procedures also hold temporary
copies of individual entries: the four entries read by one promise test (`checkEntryT`), the
entries compared by one scan step (`ltAtT`), and the weight and chosen value of the current
type (`wsumLoopT`). The cost theorems count ticks; they do not bound peak memory.

The mechanism is emitted as a bit string (`outCode`) with no record count. Given the number
`k` of records, and when all `k` transfers have positive denominators, `decOutT k` reads the
`k` records back and leaves any following suffix unread (`decOutT_enc`).

## Algorithm

1. Promise check (`checkT`): for every `θ, o`, read `g θ o, u θ o, g 0 o, u 0 o` and test
   `g θ o - u θ o = g 0 o - u 0 o`. When every input denominator is positive, this decides
   `IsGeneralizedWelfare` exactly (`checkT_ret`).
2. Rows (`chosenValueT`): copy the row `g θ ·` serially and scan it for the least-indexed
   maximizer; every comparison reads both entries serially from the copied row, and the chosen
   value is read out serially at the end.
3. Weighted objective (`wsumLoopT`): for `θ = 0, 1, …`, read the weight of `θ`, compute the
   chosen value, and add the product to the accumulator; then copy the threshold and compare.
   Answer `check && compare`. The sum is an expectation only for probability weights.
4. Mechanism (`serialMechanismT`): for each type `θ`, the chosen outcome `o` in unary and the
   transfer `g θ o - u θ o`, with `g θ o` taken from the copied row and `u θ o` read from `u`;
   under the promise this is `v o`.

The arithmetic compares and subtracts by cross-multiplication, which is correct only for
positive denominators. A raw table can hold a zero denominator: `1 / 0` has Lean value `0`, but
the comparison `1 / 0 ≤ 0 / 1` cross-multiplies to `1 ≤ 0` and fails. The correctness theorems
below therefore assume `SInstance.WellFormed` (every input denominator is positive). The
bit-string decoder of `SerialBits` rejects zero denominators.

## Main results

* `serialDecideT_ret`: when every input denominator is positive, the answer is `samdDecideG`
  of the rational instance. With nonnegative type weights as well, `serialDecideT_eq_true_iff`
  identifies that answer with the promise and the existence of a nonmanipulable mechanism
  reaching the weighted threshold.
* `serialMechanismT_ret`: when every input denominator is positive, the output is the code of
  the outcomes and transfers of `gMechanism`; under the promise this is the mechanism of
  Theorem 3.
* `serialDecideT_time_le_explicit`, `serialMechanismT_time_le_explicit`: explicit tick bounds in
  `n`, `m` and the structural size `S = inputBits`, for every instance.
* `serialDecideT_time_le`, `serialMechanismT_time_le`: in the declared shape `Shape n m`, at
  most `3000 (S + 2)^5` and `200 (S + 2)^4` ticks.

## Qualifications

* `toGInstance` reads entries missing from the lists as `0`; under `Shape` (which `SerialBits`
  validates) none is missing.
* The economic equivalence `serialDecideT_eq_true_iff` needs nonnegative type weights, not
  weights summing to one. Reading `expectedValue` as an expectation needs the weights to sum to
  one as well.
* `inputBits` is a structural size (`bitsQ` counts three fields and one separator), not the
  length of a code. Only in the declared shape is it within a factor of eight of the code length
  (`SerialBits.inputBits_le_length`, `SerialBits.length_le_inputBits`): extra empty rows raise it
  without lengthening the code, and a larger declared dimension lengthens the header alone. The
  bound in terms of the length of an actual encoding is `SerialBits.decideBitsT_time_le`.
* This is a count of steps of explicit list programs under the charges above, not a step count
  of a Turing machine; no machine is constructed and no simulation overhead is proved.
-/

namespace CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead

open Cslib.Algorithms.Lean
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding

/-! ### Serial traversal primitives -/

/-- Pass over a bit list, one tick per bit. -/
def walkBits : Bits → TimeM ℕ Unit
  | [] => pure ()
  | _ :: bs => do
    TimeM.tick 1
    walkBits bs

/-- Copy a bit list, one tick per bit. -/
def copyBits : Bits → TimeM ℕ Bits
  | [] => pure []
  | x :: bs => do
    TimeM.tick 1
    let r ← copyBits bs
    pure (x :: r)

@[simp] theorem walkBits_time : ∀ b : Bits, (walkBits b).time = b.length
  | [] => rfl
  | _ :: bs => by simp [walkBits, walkBits_time bs]; omega

@[simp] theorem copyBits_ret : ∀ b : Bits, (copyBits b).ret = b
  | [] => rfl
  | x :: bs => by simp [copyBits, copyBits_ret bs]

@[simp] theorem copyBits_time : ∀ b : Bits, (copyBits b).time = b.length
  | [] => rfl
  | _ :: bs => by simp [copyBits, copyBits_time bs]; omega

/-- Pass over one binary rational: its three bit lists and one separator. -/
def skipQT (q : BQ) : TimeM ℕ Unit := do
  walkBits q.1.1
  walkBits q.1.2
  walkBits q.2
  TimeM.tick 1

/-- Copy one binary rational: its three bit lists and one separator. -/
def copyQT (q : BQ) : TimeM ℕ BQ := do
  let a ← copyBits q.1.1
  let b ← copyBits q.1.2
  let c ← copyBits q.2
  TimeM.tick 1
  pure ((a, b), c)

@[simp] theorem skipQT_time (q : BQ) : (skipQT q).time = bitsQ q := by
  simp [skipQT, bitsQ]; omega

@[simp] theorem copyQT_ret (q : BQ) : (copyQT q).ret = q := by
  simp [copyQT]

@[simp] theorem copyQT_time (q : BQ) : (copyQT q).time = bitsQ q := by
  simp [copyQT, bitsQ]; omega

/-- Serial read of entry `i`: walk past the entries before it, then copy it. Past the end,
the default `0 / 1`. -/
def readT : List BQ → ℕ → TimeM ℕ BQ
  | [], _ => do
    TimeM.tick 1
    pure zeroQ
  | q :: _, 0 => copyQT q
  | q :: l, i + 1 => do
    skipQT q
    readT l i

theorem readT_ret : ∀ (l : List BQ) (i : ℕ), (readT l i).ret = l.getD i zeroQ
  | [], _ => by simp [readT]
  | q :: _, 0 => by simp [readT]
  | q :: l, i + 1 => by simp [readT, readT_ret l i]

theorem readT_time_le : ∀ (l : List BQ) (i : ℕ), (readT l i).time ≤ listBits l + 1
  | [], _ => by simp [readT]
  | q :: l, 0 => by simp [readT]; omega
  | q :: l, i + 1 => by
    have := readT_time_le l i
    simp [readT]; omega

/-- Pass over a whole row and its separator. -/
def skipRowT : List BQ → TimeM ℕ Unit
  | [] => TimeM.tick 1
  | q :: r => do
    skipQT q
    skipRowT r

@[simp] theorem skipRowT_time : ∀ r : List BQ, (skipRowT r).time = listBits r + 1
  | [] => rfl
  | q :: r => by simp [skipRowT, skipRowT_time r]; omega

/-- Entry `o` of row `θ` of a table, with the default `0 / 1` past either end. -/
def getQ2 (t : List (List BQ)) (θ o : ℕ) : BQ := (t.getD θ []).getD o zeroQ

/-- Serial read of entry `(θ, o)`: walk past `θ` whole rows, then read entry `o`. -/
def read2T : List (List BQ) → ℕ → ℕ → TimeM ℕ BQ
  | [], _, _ => do
    TimeM.tick 1
    pure zeroQ
  | r :: _, 0, o => readT r o
  | r :: t, θ + 1, o => do
    skipRowT r
    read2T t θ o

theorem read2T_ret : ∀ (t : List (List BQ)) (θ o : ℕ), (read2T t θ o).ret = getQ2 t θ o
  | [], _, _ => by simp [read2T, getQ2]
  | r :: _, 0, o => by simp [read2T, getQ2, readT_ret]
  | r :: t, θ + 1, o => by simp [read2T, getQ2, read2T_ret t θ o]

theorem read2T_time_le : ∀ (t : List (List BQ)) (θ o : ℕ), (read2T t θ o).time ≤ tableBits t + 1
  | [], _, _ => by simp [read2T]
  | r :: t, 0, o => by have := readT_time_le r o; simp [read2T]; omega
  | r :: t, θ + 1, o => by
    have := read2T_time_le t θ o
    simp [read2T]; omega

/-- Copy a whole row, entry by entry, plus one separator. -/
def copyRowT : List BQ → TimeM ℕ (List BQ)
  | [] => do
    TimeM.tick 1
    pure []
  | q :: r => do
    let q' ← copyQT q
    let r' ← copyRowT r
    pure (q' :: r')

@[simp] theorem copyRowT_ret : ∀ r : List BQ, (copyRowT r).ret = r
  | [] => rfl
  | q :: r => by simp [copyRowT, copyRowT_ret r]

@[simp] theorem copyRowT_time : ∀ r : List BQ, (copyRowT r).time = listBits r + 1
  | [] => rfl
  | q :: r => by simp [copyRowT, copyRowT_time r]; omega

/-- Serial read of row `θ`: walk past `θ` whole rows, then copy row `θ` into working memory.
Past the end, the empty row. -/
def rowT : List (List BQ) → ℕ → TimeM ℕ (List BQ)
  | [], _ => do
    TimeM.tick 1
    pure []
  | r :: _, 0 => copyRowT r
  | r :: t, θ + 1 => do
    skipRowT r
    rowT t θ

theorem rowT_ret : ∀ (t : List (List BQ)) (θ : ℕ), (rowT t θ).ret = t.getD θ []
  | [], _ => by simp [rowT]
  | r :: _, 0 => by simp [rowT]
  | r :: t, θ + 1 => by simp [rowT, rowT_ret t θ]

theorem rowT_time_le : ∀ (t : List (List BQ)) (θ : ℕ), (rowT t θ).time ≤ tableBits t + 1
  | [], _ => by simp [rowT]
  | r :: t, 0 => by simp [rowT]; omega
  | r :: t, θ + 1 => by
    have := rowT_time_le t θ
    simp [rowT]; omega

/-! ### Lengths and positivity of what is read -/

theorem pos_zeroQ : Pos zeroQ := by simp [Pos, zeroQ]

theorem lenQ_zeroQ : lenQ zeroQ = 1 := rfl

theorem lenQ_getD_le : ∀ (l : List BQ) (i : ℕ), lenQ (l.getD i zeroQ) ≤ listBits l + 1
  | [], _ => by simp [lenQ_zeroQ]
  | q :: l, 0 => by have := lenQ_le_bitsQ q; simp; omega
  | q :: l, i + 1 => by
    have := lenQ_getD_le l i; simp only [List.getD_cons_succ, listBits_cons]; omega

theorem listBits_getD_le : ∀ (t : List (List BQ)) (θ : ℕ), listBits (t.getD θ []) ≤ tableBits t
  | [], _ => by simp
  | r :: t, 0 => by simp only [List.getD_cons_zero, tableBits_cons]; omega
  | r :: t, θ + 1 => by
    have := listBits_getD_le t θ; simp only [List.getD_cons_succ, tableBits_cons]; omega

theorem lenQ_getQ2_le (t : List (List BQ)) (θ o : ℕ) : lenQ (getQ2 t θ o) ≤ tableBits t + 1 :=
  (lenQ_getD_le _ o).trans (by have := listBits_getD_le t θ; omega)

theorem pos_getD : ∀ (l : List BQ), (∀ q ∈ l, Pos q) → ∀ i, Pos (l.getD i zeroQ)
  | [], _, _ => by simpa using pos_zeroQ
  | q :: _, h, 0 => by simpa using h q (by simp)
  | _ :: l, h, i + 1 => by
    simpa using pos_getD l (fun q hq => h q (List.mem_cons_of_mem _ hq)) i

theorem pos_getQ2 : ∀ (t : List (List BQ)), (∀ r ∈ t, ∀ q ∈ r, Pos q) → ∀ θ o, Pos (getQ2 t θ o)
  | [], _, _, o => by simpa [getQ2] using pos_zeroQ
  | r :: _, h, 0, o => by simpa [getQ2] using pos_getD r (h r (by simp)) o
  | _ :: t, h, θ + 1, o => by
    simpa [getQ2] using pos_getQ2 t (fun r hr => h r (List.mem_cons_of_mem _ hr)) θ o

theorem pos_mem_getD : ∀ (t : List (List BQ)), (∀ r ∈ t, ∀ q ∈ r, Pos q) → ∀ θ,
    ∀ q ∈ t.getD θ [], Pos q
  | [], _, _, q, hq => by simp at hq
  | r :: _, h, 0, q, hq => h r (by simp) q (by simpa using hq)
  | _ :: t, h, θ + 1, q, hq =>
    pos_mem_getD t (fun r hr => h r (List.mem_cons_of_mem _ hr)) θ q (by simpa using hq)

/-! ### Subtraction, equality and conjunction -/

/-- Negation: swap the two components of the numerator. -/
def negQ (q : BQ) : BQ := ((q.1.2, q.1.1), q.2)

theorem qval_negQ (q : BQ) : qval (negQ q) = -qval q := by
  simp only [qval, zval, negQ]; push_cast; ring

theorem pos_negQ {q : BQ} (h : Pos q) : Pos (negQ q) := h

theorem lenQ_negQ (q : BQ) : lenQ (negQ q) = lenQ q := by
  simp only [lenQ, negQ]; omega

/-- Subtraction `x - y = x + (-y)`: one tick for the swap, then an addition. -/
def subQT (x y : BQ) : TimeM ℕ BQ := do
  TimeM.tick 1
  addQT x (negQ y)

theorem subQT_qval {x y : BQ} (hx : Pos x) (hy : Pos y) :
    qval (subQT x y).ret = qval x - qval y := by
  simp only [subQT, TimeM.ret_bind, addQT_qval hx (pos_negQ hy), qval_negQ]; ring

theorem subQT_pos {x y : BQ} (hx : Pos x) (hy : Pos y) : Pos (subQT x y).ret :=
  addQT_pos hx (pos_negQ hy)

theorem subQT_len (x y : BQ) : lenQ (subQT x y).ret ≤ 2 * lenQ x + lenQ y + 1 := by
  have := addQT_len x (negQ y)
  rw [lenQ_negQ] at this
  simpa [subQT] using this

theorem subQT_time_le (x y : BQ) (L : ℕ) (hx : lenQ x ≤ L) (hy : lenQ y ≤ L) :
    (subQT x y).time ≤ opBound L + 1 := by
  have := addQT_time_le x (negQ y) L hx (by rw [lenQ_negQ]; exact hy)
  simp only [subQT, TimeM.time_bind, TimeM.time_tick]; omega

/-- Equality of binary rationals: two comparisons. -/
def eqQT (x y : BQ) : TimeM ℕ Bool := do
  let a ← leQT x y
  let b ← leQT y x
  pure (a && b)

theorem eqQT_ret {x y : BQ} (hx : Pos x) (hy : Pos y) :
    (eqQT x y).ret = decide (qval x = qval y) := by
  simp only [eqQT, TimeM.ret_bind, TimeM.ret_pure, leQT_ret hx hy, leQT_ret hy hx]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem eqQT_time_le (x y : BQ) (L : ℕ) (hx : lenQ x ≤ L) (hy : lenQ y ≤ L) :
    (eqQT x y).time ≤ 2 * opBound L := by
  have := leQT_time_le x y L hx hy
  have := leQT_time_le y x L hy hx
  simp only [eqQT, TimeM.time_bind, TimeM.time_pure]; omega

theorem qval_zeroQ : qval zeroQ = 0 := by simp [qval, zval, zeroQ]

theorem bitsQ_le_lenQ (q : BQ) : bitsQ q ≤ 3 * lenQ q + 1 := by
  have := len_pos_le q; have := len_neg_le q; have := len_den_le q
  unfold bitsQ; omega

/-! ### Loops with a constant state -/

/-- Conjoin `k` counted tests, in index order, into a Boolean accumulator, one tick per test.
No table of answers is formed. -/
def allLoopT : {k : ℕ} → Bool → (Fin k → TimeM ℕ Bool) → TimeM ℕ Bool
  | 0, acc, _ => pure acc
  | _ + 1, acc, f => do
    let b ← f 0
    TimeM.tick 1
    allLoopT (acc && b) fun i => f i.succ

theorem allLoopT_ret : ∀ {k : ℕ} (acc : Bool) (f : Fin k → TimeM ℕ Bool),
    (allLoopT acc f).ret = true ↔ acc = true ∧ ∀ i, (f i).ret = true
  | 0, acc, f => by simp [allLoopT]
  | k + 1, acc, f => by
    simp only [allLoopT, TimeM.ret_bind, allLoopT_ret, Bool.and_eq_true, Fin.forall_fin_succ]
    tauto

theorem allLoopT_time : ∀ {k : ℕ} (acc : Bool) (f : Fin k → TimeM ℕ Bool),
    (allLoopT acc f).time = ∑ i, (f i).time + k
  | 0, _, _ => by simp [allLoopT]
  | k + 1, acc, f => by
    simp only [allLoopT, TimeM.time_bind, TimeM.time_tick, allLoopT_time, Fin.sum_univ_succ]
    ring

/-- Accumulate `acc + ∑ i, p i * w i` in index order, where the weight `p i` and the value
`w i` are computed by counted programs inside the loop; the new term is the first operand of
each addition. The state between iterations is the accumulator. -/
def wsumLoopT : {k : ℕ} → BQ → (Fin k → TimeM ℕ BQ) → (Fin k → TimeM ℕ BQ) → TimeM ℕ BQ
  | 0, acc, _, _ => pure acc
  | _ + 1, acc, fp, fw => do
    let p ← fp 0
    let w ← fw 0
    let t ← mulQT p w
    let acc' ← addQT t acc
    wsumLoopT acc' (fun i => fp i.succ) (fun i => fw i.succ)

theorem wsumLoopT_spec : ∀ {k : ℕ} (acc : BQ) (fp fw : Fin k → TimeM ℕ BQ), Pos acc →
    (∀ i, Pos (fp i).ret) → (∀ i, Pos (fw i).ret) →
      Pos (wsumLoopT acc fp fw).ret ∧
        qval (wsumLoopT acc fp fw).ret = qval acc + ∑ i, qval (fp i).ret * qval (fw i).ret
  | 0, acc, _, _, ha, _, _ => by simp [wsumLoopT, ha]
  | k + 1, acc, fp, fw, ha, hp, hw => by
    have ht := mulQT_pos (hp 0) (hw 0)
    have ha' := addQT_pos ht ha
    obtain ⟨h1, h2⟩ := wsumLoopT_spec _ (fun i => fp i.succ) (fun i => fw i.succ) ha'
      (fun i => hp _) (fun i => hw _)
    simp only [wsumLoopT, TimeM.ret_bind]
    refine ⟨h1, ?_⟩
    rw [h2, addQT_qval ht ha, mulQT_qval, Fin.sum_univ_succ]
    ring

theorem wsumLoopT_bound : ∀ {k : ℕ} (acc : BQ) (fp fw : Fin k → TimeM ℕ BQ) (A L : ℕ),
    lenQ acc ≤ L → (∀ i, lenQ (fp i).ret ≤ A) → (∀ i, lenQ (fw i).ret ≤ A) →
      lenQ (wsumLoopT acc fp fw).ret ≤ L + k * (6 * A + 3) ∧
        (wsumLoopT acc fp fw).time ≤ ∑ i, ((fp i).time + (fw i).time) +
          k * (opBound A + opBound (L + k * (6 * A + 3)))
  | 0, acc, _, _, _, _, ha, _, _ => by simp [wsumLoopT, ha]
  | k + 1, acc, fp, fw, A, L, ha, hp, hw => by
    have lt := mulQT_len (fp 0).ret (fw 0).ret
    have tt := mulQT_time_le (fp 0).ret (fw 0).ret A (hp 0) (hw 0)
    have la := addQT_len (mulQT (fp 0).ret (fw 0).ret).ret acc
    have hp0 := hp 0
    have hw0 := hw 0
    have hD : L + (k + 1) * (6 * A + 3) = L + (6 * A + 3) + k * (6 * A + 3) := by ring
    have ta := addQT_time_le (mulQT (fp 0).ret (fw 0).ret).ret acc
      (L + (6 * A + 3) + k * (6 * A + 3)) (by nlinarith) (by nlinarith)
    obtain ⟨l1, t1⟩ := wsumLoopT_bound (addQT (mulQT (fp 0).ret (fw 0).ret).ret acc).ret
      (fun i => fp i.succ) (fun i => fw i.succ) A (L + (6 * A + 3)) (by omega)
      (fun i => hp _) (fun i => hw _)
    simp only [wsumLoopT, TimeM.time_bind, TimeM.ret_bind, Fin.sum_univ_succ]
    rw [hD]
    refine ⟨l1, ?_⟩
    nlinarith

/-! ### Writing the output -/

/-- Write the bits of `c` onto an output kept in reverse, one tick per bit. -/
def pushT : List Bool → List Bool → TimeM ℕ (List Bool)
  | [], acc => pure acc
  | b :: c, acc => do
    TimeM.tick 1
    pushT c (b :: acc)

@[simp] theorem pushT_ret : ∀ (c acc : List Bool), (pushT c acc).ret = c.reverse ++ acc
  | [], _ => rfl
  | b :: c, acc => by simp [pushT, pushT_ret c]

@[simp] theorem pushT_time : ∀ (c acc : List Bool), (pushT c acc).time = c.length
  | [], _ => rfl
  | b :: c, acc => by simp [pushT, pushT_time c]; omega

/-- Write the code of a bit list while reading it, two ticks per symbol pair. -/
def pushEncBitsT : Bits → List Bool → TimeM ℕ (List Bool)
  | [], acc => do
    TimeM.tick 2
    pure (true :: true :: acc)
  | b :: bs, acc => do
    TimeM.tick 2
    pushEncBitsT bs (b :: false :: acc)

@[simp] theorem pushEncBitsT_ret : ∀ (x : Bits) (acc : List Bool),
    (pushEncBitsT x acc).ret = (encBits x).reverse ++ acc
  | [], _ => by simp [pushEncBitsT, encBits]
  | b :: bs, acc => by simp [pushEncBitsT, pushEncBitsT_ret bs, encBits]

@[simp] theorem pushEncBitsT_time : ∀ (x : Bits) (acc : List Bool),
    (pushEncBitsT x acc).time = (encBits x).length
  | [], _ => by simp [pushEncBitsT]
  | b :: bs, acc => by simp [pushEncBitsT, pushEncBitsT_time bs]; ring

/-- Write the code of a binary rational. -/
def pushQT (q : BQ) (acc : List Bool) : TimeM ℕ (List Bool) := do
  let a ← pushEncBitsT q.1.1 acc
  let b ← pushEncBitsT q.1.2 a
  pushEncBitsT q.2 b

@[simp] theorem pushQT_ret (q : BQ) (acc : List Bool) :
    (pushQT q acc).ret = (encQ q).reverse ++ acc := by
  simp [pushQT, encQ]

@[simp] theorem pushQT_time (q : BQ) (acc : List Bool) : (pushQT q acc).time = (encQ q).length := by
  simp [pushQT, encQ]

theorem replicate_true_append_cons : ∀ (o : ℕ) (acc : List Bool),
    List.replicate o true ++ true :: acc = true :: (List.replicate o true ++ acc)
  | 0, _ => rfl
  | o + 1, acc => by simp [List.replicate_succ, replicate_true_append_cons o]

/-- Write a unary number, one tick per symbol. -/
def pushUnaryT : ℕ → List Bool → TimeM ℕ (List Bool)
  | 0, acc => do
    TimeM.tick 1
    pure (false :: acc)
  | o + 1, acc => do
    TimeM.tick 1
    pushUnaryT o (true :: acc)

@[simp] theorem pushUnaryT_ret : ∀ (o : ℕ) (acc : List Bool),
    (pushUnaryT o acc).ret = (encUnary o).reverse ++ acc
  | 0, _ => by simp [pushUnaryT, encUnary]
  | o + 1, acc => by
    simp [pushUnaryT, pushUnaryT_ret o, encUnary, List.replicate_succ', replicate_true_append_cons]

@[simp] theorem pushUnaryT_time : ∀ (o : ℕ) (acc : List Bool), (pushUnaryT o acc).time = o + 1
  | 0, _ => rfl
  | o + 1, acc => by simp [pushUnaryT, pushUnaryT_time o]; omega

/-- Output code of one type: the chosen outcome in unary, then the transfer. -/
def outChunk (o : ℕ) (p : BQ) : List Bool := encUnary o ++ encQ p

/-- Output code of `k` types, in order. -/
def outCode : {k : ℕ} → (Fin k → ℕ × BQ) → List Bool
  | 0, _ => []
  | _ + 1, f => outChunk (f 0).1 (f 0).2 ++ outCode fun i => f i.succ

/-- Decode `k` output codes. -/
def decOutT : ℕ → Dec (List (ℕ × BQ))
  | 0 => retD []
  | k + 1 => seqT decUnaryT fun o => seqT decQT fun q => seqT (decOutT k) fun l =>
      retD ((o, q) :: l)

/-- **Record decoding.** Given the number `k` of records, and when every transfer has a positive
denominator, `decOutT k` reads the code of the `k` outcomes and transfers back and leaves any
following suffix unread. The output carries no record count: the one-record code `c` is a proper
prefix of the two-record code `c ++ c`. -/
theorem decOutT_enc : ∀ {k : ℕ} (f : Fin k → ℕ × BQ), (∀ i, Pos (f i).2) →
    ∀ rest : List Bool, (decOutT k (outCode f ++ rest)).ret = some (List.ofFn f, rest)
  | 0, _, _, rest => by simp [decOutT, outCode, retD]
  | k + 1, f, hf, rest => by
    have e : outCode f ++ rest =
        encUnary (f 0).1 ++ (encQ (f 0).2 ++ ((outCode fun i => f i.succ) ++ rest)) := by
      simp [outCode, outChunk]
    rw [e, decOutT, seqT_ret_of (decUnaryT_enc _ _), seqT_ret_of (decQT_enc _ (hf 0) _),
      seqT_ret_of (decOutT_enc (fun i => f i.succ) (fun i => hf _) rest)]
    simp [retD, List.ofFn_succ]

/-! ### Instances given by the tables `u` and `g` -/

/-- An explicit single-agent instance as Conitzer and Sandholm supply it: the utility table
`u` and the objective table `g` as lists of rows, the type weights and the threshold. -/
structure SInstance where
  /-- Utility table, one row per type. -/
  u : List (List BQ)
  /-- Objective table, one row per type. -/
  g : List (List BQ)
  /-- Type weights, one per type; a prior when nonnegative with sum one. -/
  prior : List BQ
  /-- Threshold. -/
  threshold : BQ

/-- Every entry has a positive denominator. -/
def SInstance.WellFormed (I : SInstance) : Prop :=
  (∀ r ∈ I.u, ∀ q ∈ r, Pos q) ∧ (∀ r ∈ I.g, ∀ q ∈ r, Pos q) ∧ (∀ q ∈ I.prior, Pos q) ∧
    Pos I.threshold

/-- The instance has `n + 1` types and `m + 1` outcomes. -/
def SInstance.Shape (I : SInstance) (n m : ℕ) : Prop :=
  I.u.length = n + 1 ∧ I.g.length = n + 1 ∧ I.prior.length = n + 1 ∧
    (∀ r ∈ I.u, r.length = m + 1) ∧ (∀ r ∈ I.g, r.length = m + 1)

/-- Structural size of an instance: `bitsQ` of every entry plus one per table row. This is not the
length of a code: `SerialBits.inputBits_le_length` and `SerialBits.length_le_inputBits` compare
the two in the declared shape only. -/
def SInstance.inputBits (I : SInstance) : ℕ :=
  tableBits I.u + tableBits I.g + listBits I.prior + bitsQ I.threshold

/-- The rational instance with `n + 1` types and `m + 1` outcomes denoted by the tables
(entries beyond the lists read as `0`; under `Shape` there are none). -/
def SInstance.toGInstance (I : SInstance) (n m : ℕ) : GInstance ℚ (n + 1) m :=
  ⟨fun θ o => qval (getQ2 I.u θ o), fun θ o => qval (getQ2 I.g θ o),
    fun θ => qval (I.prior.getD θ zeroQ), qval I.threshold⟩

/-! ### The serial algorithm -/

/-- Promise check at entry `(θ, o)`: `g θ o - u θ o = g 0 o - u 0 o`, with four serial reads. -/
def checkEntryT (I : SInstance) (θ o : ℕ) : TimeM ℕ Bool := do
  TimeM.tick 1
  let g ← read2T I.g θ o
  let u ← read2T I.u θ o
  let g₀ ← read2T I.g 0 o
  let u₀ ← read2T I.u 0 o
  let d ← subQT g u
  let d₀ ← subQT g₀ u₀
  eqQT d d₀

/-- The promise check over the whole table: nested loops with a Boolean accumulator. -/
def checkT (I : SInstance) (n m : ℕ) : TimeM ℕ Bool :=
  allLoopT (k := n + 1) true fun θ => allLoopT (k := m + 1) true fun o => checkEntryT I θ o

/-- Counted comparison of entries `i` and `j` of a row in working memory: two serial reads
and a strict comparison. -/
def ltAtT (row : List BQ) (i j : ℕ) : TimeM ℕ Bool := do
  let x ← readT row i
  let y ← readT row j
  ltQT x y

/-- Row `θ`: copy the objective row serially, scan it by index (every access to an entry is a
serial read of the copied row), and read out the chosen value. -/
def chosenValueT (I : SInstance) (m θ : ℕ) : TimeM ℕ (Fin (m + 1) × BQ) := do
  TimeM.tick 1
  let row ← rowT I.g θ
  let o ← firstArgmaxByT (fun i j : Fin (m + 1) => ltAtT row i j) fun o => o
  let v ← readT row o
  pure (o, v)

/-- The chosen objective value of type `θ`. -/
def chosenValT (I : SInstance) (m θ : ℕ) : TimeM ℕ BQ := do
  let r ← chosenValueT I m θ
  pure r.2

@[simp] theorem chosenValT_ret (I : SInstance) (m θ : ℕ) :
    (chosenValT I m θ).ret = (chosenValueT I m θ).ret.2 := rfl

@[simp] theorem chosenValT_time (I : SInstance) (m θ : ℕ) :
    (chosenValT I m θ).time = (chosenValueT I m θ).time := by simp [chosenValT]

/-- The serial decision procedure: the check, then one pass over the types accumulating the
weighted objective, then the threshold comparison. -/
def serialDecideT (I : SInstance) (n m : ℕ) : TimeM ℕ Bool := do
  let ok ← checkT I n m
  let e ← wsumLoopT (k := n + 1) zeroQ (fun θ => readT I.prior θ) (fun θ => chosenValT I m θ)
  let G ← copyQT I.threshold
  let b ← leQT G e
  TimeM.tick 1
  pure (ok && b)

/-- One pass over the types `idx 0, idx 1, …`: compute the chosen outcome and the transfer
`g - u`, and write their codes onto the reversed output. -/
def mechLoopT (I : SInstance) (m : ℕ) :
    {k : ℕ} → (Fin k → ℕ) → List Bool → TimeM ℕ (List Bool)
  | 0, _, acc => pure acc
  | _ + 1, idx, acc => do
    let r ← chosenValueT I m (idx 0)
    let uv ← read2T I.u (idx 0) r.1
    let p ← subQT r.2 uv
    let acc ← pushUnaryT r.1 acc
    let acc ← pushQT p acc
    mechLoopT I m (fun i => idx i.succ) acc

/-- The serial construction of the mechanism, emitted as the bit string `outCode`. -/
def serialMechanismT (I : SInstance) (n m : ℕ) : TimeM ℕ (List Bool) := do
  let out ← mechLoopT I m (k := n + 1) (fun θ => θ.val) []
  pushT out []

/-- The transfer computed for type `θ`: the binary-rational difference `g θ o - u θ o` at the
chosen outcome `o`. Its denominator is the product of the two input denominators, so its value is
the rational difference when both are positive. -/
def transferQ (I : SInstance) (m θ : ℕ) : BQ :=
  (subQT (chosenValueT I m θ).ret.2 (read2T I.u θ (chosenValueT I m θ).ret.1).ret).ret

theorem mechLoopT_ret (I : SInstance) (m : ℕ) : ∀ {k : ℕ} (idx : Fin k → ℕ) (acc : List Bool),
    (mechLoopT I m idx acc).ret =
      (outCode fun i => (((chosenValueT I m (idx i)).ret.1 : ℕ), transferQ I m (idx i))).reverse ++
        acc
  | 0, _, acc => by simp [mechLoopT, outCode]
  | k + 1, idx, acc => by
    simp only [mechLoopT, TimeM.ret_bind, pushUnaryT_ret, pushQT_ret, mechLoopT_ret]
    simp [outCode, outChunk, transferQ]

/-! ### Correctness -/

variable {I : SInstance} {n m : ℕ}

theorem checkEntryT_ret (hI : I.WellFormed) (θ o : ℕ) :
    (checkEntryT I θ o).ret = decide (qval (getQ2 I.g θ o) - qval (getQ2 I.u θ o) =
      qval (getQ2 I.g 0 o) - qval (getQ2 I.u 0 o)) := by
  obtain ⟨hu, hg, -, -⟩ := hI
  have pu := pos_getQ2 I.u hu
  have pg := pos_getQ2 I.g hg
  simp only [checkEntryT, TimeM.ret_bind, read2T_ret]
  rw [eqQT_ret (subQT_pos (pg θ o) (pu θ o)) (subQT_pos (pg 0 o) (pu 0 o)),
    subQT_qval (pg θ o) (pu θ o), subQT_qval (pg 0 o) (pu 0 o)]

/-- When every input denominator is positive, the serial check decides the promise exactly. -/
theorem checkT_ret (hI : I.WellFormed) :
    (checkT I n m).ret = checkGeneralizedWelfare (I.toGInstance n m).u (I.toGInstance n m).g 0 := by
  rw [Bool.eq_iff_iff, checkGeneralizedWelfare, decide_eq_true_iff]
  simp only [checkT, allLoopT_ret, checkEntryT_ret hI, decide_eq_true_eq, true_and]
  simp only [SInstance.toGInstance, recoverV, Fin.val_zero]
  refine forall_congr' fun θ => forall_congr' fun o => ?_
  constructor <;> intro h <;> linarith

theorem chosenValueT_ret (hI : I.WellFormed) (θ : Fin (n + 1)) :
    (chosenValueT I m θ).ret.1 = gChosen (I.toGInstance n m) θ ∧
      (chosenValueT I m θ).ret.2 = getQ2 I.g θ (gChosen (I.toGInstance n m) θ) := by
  obtain ⟨-, hg, -, -⟩ := hI
  have hrow := pos_mem_getD I.g hg θ
  have h := firstArgmaxByT_ret (fun i : Fin (m + 1) => qval ((I.g.getD θ []).getD i zeroQ))
    (fun _ => True) (fun i j : Fin (m + 1) => ltAtT (I.g.getD θ []) i j)
    (fun i j _ _ => by
      simp only [ltAtT, TimeM.ret_bind, readT_ret]
      exact ltQT_ret (pos_getD _ hrow i) (pos_getD _ hrow j))
    (fun o => o) (fun _ => trivial)
  simp only [chosenValueT, TimeM.ret_bind, TimeM.ret_pure, rowT_ret, readT_ret]
  exact ⟨h, by rw [h]; rfl⟩

/-- **Decision correctness.** When every input denominator is positive, the serial procedure
computes the table-read decision, equal to `samdDecideG` of the denoted rational instance. -/
theorem serialDecideT_ret (hI : I.WellFormed) :
    (serialDecideT I n m).ret = samdDecideG (I.toGInstance n m) 0 := by
  have hc := checkT_ret (n := n) (m := m) hI
  have hv := fun θ => chosenValueT_ret (n := n) (m := m) hI θ
  obtain ⟨-, hg, hp, ht⟩ := hI
  have hps : ∀ θ : Fin (n + 1), Pos (readT I.prior θ).ret := fun θ => by
    rw [readT_ret]; exact pos_getD _ hp θ
  have hvs : ∀ θ : Fin (n + 1), Pos (chosenValT I m θ).ret := fun θ => by
    rw [chosenValT_ret, (hv θ).2]; exact pos_getQ2 I.g hg _ _
  obtain ⟨he, hq⟩ := wsumLoopT_spec zeroQ (fun θ : Fin (n + 1) => readT I.prior θ)
    (fun θ => chosenValT I m θ) pos_zeroQ hps hvs
  have hs : qval zeroQ +
      (∑ θ : Fin (n + 1), qval (readT I.prior θ).ret * qval (chosenValT I m θ).ret) =
      expectedValue (I.toGInstance n m).prior (I.toGInstance n m).g
        (gChosen (I.toGInstance n m)) := by
    simp only [qval_zeroQ, zero_add, expectedValue, chosenValT_ret, (hv _).2, readT_ret]
    rfl
  simp only [serialDecideT, TimeM.ret_bind, TimeM.ret_pure, copyQT_ret]
  rw [leQT_ret ht he, hq, hc, hs, samdDecideG]
  cases hcheck : checkGeneralizedWelfare (I.toGInstance n m).u (I.toGInstance n m).g 0
  · simp
  · have hgw := (checkGeneralizedWelfare_iff _ _ 0).mp hcheck
    simp only [Bool.true_and, samdDecide,
      GInstance.objective_toInstance (I.toGInstance n m) 0 hgw,
      chosen_toInstance (I.toGInstance n m) 0 hgw]
    rfl

/-- When every input denominator is positive and the type weights are nonnegative, the serial
procedure answers `true` exactly when `g` is a welfare function for `u` and some nonmanipulable
mechanism reaches the weighted threshold. The weights need not sum to one. -/
theorem serialDecideT_eq_true_iff (hI : I.WellFormed)
    (hp : ∀ θ : Fin (n + 1), 0 ≤ (I.toGInstance n m).prior θ) :
    (serialDecideT I n m).ret = true ↔
      IsGeneralizedWelfare (I.toGInstance n m).u (I.toGInstance n m).g ∧
        (I.toGInstance n m).SAMDYes := by
  rw [serialDecideT_ret hI]
  exact samdDecideG_eq_true_iff _ 0 hp

/-- **Construction correctness.** When every input denominator is positive, the serial
construction emits the code of the outcomes and transfers of `gMechanism`, and every emitted
transfer has a positive denominator; under the promise these are the mechanism of Theorem 3
(`gMechanism_eq_mechanism`). -/
theorem serialMechanismT_ret (hI : I.WellFormed) :
    (serialMechanismT I n m).ret = outCode (fun θ : Fin (n + 1) =>
      (((gMechanism (I.toGInstance n m)).outcome θ : ℕ), transferQ I m θ)) ∧
    ∀ θ : Fin (n + 1), Pos (transferQ I m θ) ∧
      qval (transferQ I m θ) = (gMechanism (I.toGInstance n m)).pay θ := by
  have hv := fun θ => chosenValueT_ret (n := n) (m := m) hI θ
  obtain ⟨hu, hg, -, -⟩ := hI
  refine ⟨?_, fun θ => ?_⟩
  · simp only [serialMechanismT, TimeM.ret_bind, pushT_ret, mechLoopT_ret, List.append_nil,
      List.reverse_reverse]
    congr 1
    funext θ
    rw [(hv θ).1]
    rfl
  · have hp1 : Pos (chosenValueT I m θ).ret.2 := by
      rw [(hv θ).2]; exact pos_getQ2 I.g hg _ _
    have hp2 := pos_getQ2 I.u hu θ (chosenValueT I m θ).ret.1
    unfold transferQ
    rw [← read2T_ret] at hp2
    refine ⟨subQT_pos hp1 hp2, ?_⟩
    rw [subQT_qval hp1 hp2, read2T_ret, (hv θ).2, (hv θ).1]
    rfl

/-! ### Cost -/

theorem lenQ_read2T_le (t : List (List BQ)) (θ o : ℕ) :
    lenQ (read2T t θ o).ret ≤ tableBits t + 1 := by
  rw [read2T_ret]; exact lenQ_getQ2_le t θ o

theorem lenQ_readT_le (l : List BQ) (i : ℕ) : lenQ (readT l i).ret ≤ listBits l + 1 := by
  rw [readT_ret]; exact lenQ_getD_le l i

/-- Per-entry cost bound of the promise check, for tables of structural size at most `S`. -/
def entryBound (S : ℕ) : ℕ := 4 * S + 7 + 2 * opBound (S + 1) + 2 * opBound (3 * (S + 1) + 1)

theorem checkEntryT_time_le (I : SInstance) (S : ℕ) (hu : tableBits I.u ≤ S)
    (hg : tableBits I.g ≤ S) (θ o : ℕ) : (checkEntryT I θ o).time ≤ entryBound S := by
  have r1 := read2T_time_le I.g θ o
  have r2 := read2T_time_le I.u θ o
  have r3 := read2T_time_le I.g 0 o
  have r4 := read2T_time_le I.u 0 o
  have l1 := lenQ_read2T_le I.g θ o
  have l2 := lenQ_read2T_le I.u θ o
  have l3 := lenQ_read2T_le I.g 0 o
  have l4 := lenQ_read2T_le I.u 0 o
  have s1 := subQT_time_le (read2T I.g θ o).ret (read2T I.u θ o).ret (S + 1) (by omega) (by omega)
  have s2 := subQT_time_le (read2T I.g 0 o).ret (read2T I.u 0 o).ret (S + 1) (by omega) (by omega)
  have d1 := subQT_len (read2T I.g θ o).ret (read2T I.u θ o).ret
  have d2 := subQT_len (read2T I.g 0 o).ret (read2T I.u 0 o).ret
  have e := eqQT_time_le (subQT (read2T I.g θ o).ret (read2T I.u θ o).ret).ret
    (subQT (read2T I.g 0 o).ret (read2T I.u 0 o).ret).ret (3 * (S + 1) + 1) (by omega) (by omega)
  simp only [checkEntryT, TimeM.time_bind, TimeM.time_tick, entryBound]
  omega

theorem checkT_time_le (I : SInstance) (S : ℕ) (hu : tableBits I.u ≤ S)
    (hg : tableBits I.g ≤ S) :
    (checkT I n m).time ≤ (n + 1) * ((m + 1) * entryBound S + (m + 1)) + (n + 1) := by
  simp only [checkT, allLoopT_time]
  have : ∑ θ : Fin (n + 1), (∑ o : Fin (m + 1), (checkEntryT I θ o).time + (m + 1)) ≤
      ∑ _θ : Fin (n + 1), ((m + 1) * entryBound S + (m + 1)) := by
    refine Finset.sum_le_sum fun θ _ => ?_
    have : ∑ o : Fin (m + 1), (checkEntryT I θ o).time ≤ ∑ _o : Fin (m + 1), entryBound S :=
      Finset.sum_le_sum fun o _ => checkEntryT_time_le I S hu hg θ o
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

theorem ltAtT_time_le (row : List BQ) (S : ℕ) (h : listBits row ≤ S) (i j : ℕ) :
    (ltAtT row i j).time ≤ 2 * (S + 1) + opBound (S + 1) := by
  have := readT_time_le row i
  have := readT_time_le row j
  have := ltQT_time_le (readT row i).ret (readT row j).ret (S + 1)
    ((lenQ_readT_le row i).trans (by omega)) ((lenQ_readT_le row j).trans (by omega))
  simp only [ltAtT, TimeM.time_bind]; omega

theorem lenQ_chosenValueT_le (I : SInstance) (S : ℕ) (hg : tableBits I.g ≤ S) (θ : ℕ) :
    lenQ (chosenValueT I m θ).ret.2 ≤ S + 1 := by
  simp only [chosenValueT, TimeM.ret_bind, TimeM.ret_pure]
  refine (lenQ_readT_le _ _).trans ?_
  have := listBits_getD_le I.g θ
  rw [rowT_ret]; omega

theorem chosenValueT_time_le (I : SInstance) (S : ℕ) (hg : tableBits I.g ≤ S) (θ : ℕ) :
    (chosenValueT I m θ).time ≤
      1 + (S + 1) + m * (2 * (S + 1) + opBound (S + 1)) + (S + 1) := by
  have hrow : listBits (rowT I.g θ).ret ≤ S := by
    rw [rowT_ret]; exact (listBits_getD_le I.g θ).trans hg
  have h1 := rowT_time_le I.g θ
  have h2 := firstArgmaxByT_time_le (fun _ : Fin (m + 1) => True)
    (fun i j : Fin (m + 1) => ltAtT (rowT I.g θ).ret i j) (2 * (S + 1) + opBound (S + 1))
    (fun i j _ _ => ltAtT_time_le _ S hrow i j) (fun o => o) (fun _ => trivial)
  have h3 := readT_time_le (rowT I.g θ).ret
    (firstArgmaxByT (fun i j : Fin (m + 1) => ltAtT (rowT I.g θ).ret i j) fun o => o).ret
  simp only [chosenValueT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  omega

/-- **Serial cost, explicit form.** For every instance and declared dimensions `n`, `m`, with
structural size `S = inputBits` and `L = 1 + (n + 1)(6(S + 1) + 3)` bounding the length of the
accumulator, the serial procedure takes at most `C + R + W + A + S + opBound L + 1` ticks, where
`C = (n + 1)((m + 1) entryBound S + (m + 1)) + (n + 1)` bounds the promise check,
`R = (n + 1)(S + 2 + m (2(S + 1) + opBound (S + 1)) + S + 1)` the row scans,
`W = (n + 1)(S + 1)` the weight reads, and `A = (n + 1)(opBound (S + 1) + opBound L)` the
multiplications and additions of the accumulator; `S + opBound L + 1` pays for copying the
threshold, the final comparison and the answer. No shape hypothesis is needed. -/
theorem serialDecideT_time_le_explicit (I : SInstance) :
    (serialDecideT I n m).time ≤
      ((n + 1) * ((m + 1) * entryBound I.inputBits + (m + 1)) + (n + 1)) +
        (n + 1) * (1 + (I.inputBits + 1) +
          m * (2 * (I.inputBits + 1) + opBound (I.inputBits + 1)) + (I.inputBits + 1)) +
        (n + 1) * (I.inputBits + 1) +
        (n + 1) * (opBound (I.inputBits + 1) +
          opBound (1 + (n + 1) * (6 * (I.inputBits + 1) + 3))) +
        I.inputBits + opBound (1 + (n + 1) * (6 * (I.inputBits + 1) + 3)) + 1 := by
  set S := I.inputBits with hS
  have hu : tableBits I.u ≤ S := by rw [hS, SInstance.inputBits]; omega
  have hg : tableBits I.g ≤ S := by rw [hS, SInstance.inputBits]; omega
  have hp : listBits I.prior ≤ S := by rw [hS, SInstance.inputBits]; omega
  have ht : bitsQ I.threshold ≤ S := by rw [hS, SInstance.inputBits]; omega
  have hc := checkT_time_le (n := n) (m := m) I S hu hg
  have hv : ∑ θ : Fin (n + 1), (chosenValT I m θ).time ≤
      ∑ _θ : Fin (n + 1), (1 + (S + 1) + m * (2 * (S + 1) + opBound (S + 1)) + (S + 1)) :=
    Finset.sum_le_sum fun θ _ => by rw [chosenValT_time]; exact chosenValueT_time_le I S hg θ
  have hr : ∑ θ : Fin (n + 1), (readT I.prior θ).time ≤ ∑ _θ : Fin (n + 1), (S + 1) :=
    Finset.sum_le_sum fun θ _ => (readT_time_le I.prior θ).trans (by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hv hr
  obtain ⟨lw, tw⟩ := wsumLoopT_bound zeroQ (fun θ : Fin (n + 1) => readT I.prior θ)
    (fun θ => chosenValT I m θ) (S + 1) 1 (by simp [lenQ_zeroQ])
    (fun θ => (lenQ_readT_le I.prior θ).trans (by omega))
    (fun θ => by rw [chosenValT_ret]; exact lenQ_chosenValueT_le I S hg θ)
  rw [Finset.sum_add_distrib] at tw
  have hle := leQT_time_le I.threshold
    (wsumLoopT zeroQ (fun θ : Fin (n + 1) => readT I.prior θ) (fun θ => chosenValT I m θ)).ret
    (1 + (n + 1) * (6 * (S + 1) + 3))
    (by have := lenQ_le_bitsQ I.threshold; nlinarith) lw
  simp only [serialDecideT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, copyQT_ret,
    copyQT_time]
  omega

/-- **Serial cost, polynomial form.** For an instance in the declared shape (`n + 1` types and
`m + 1` outcomes) with structural size `S = inputBits`, the serial procedure, which reads `u`,
`g`, the type weights and the threshold serially under the module's charges, takes at most
`3000 (S + 2)^5` ticks. -/
theorem serialDecideT_time_le (I : SInstance) (hS : I.Shape n m) :
    (serialDecideT I n m).time ≤ 3000 * (I.inputBits + 2) ^ 5 := by
  obtain ⟨-, hgl, hpl, -, hgr⟩ := hS
  have h := serialDecideT_time_le_explicit (n := n) (m := m) I
  set S := I.inputBits with hSdef
  have hn : n + 1 ≤ S := by
    have := length_le_listBits I.prior
    rw [hSdef, SInstance.inputBits]; omega
  have hm : m + 1 ≤ S := by
    obtain ⟨r, t, hrt⟩ : ∃ r t, I.g = r :: t := by
      cases hI : I.g with
      | nil => rw [hI] at hgl; simp at hgl
      | cons r t => exact ⟨r, t, rfl⟩
    have hr := hgr r (by rw [hrt]; simp)
    have := length_le_listBits r
    have : tableBits I.g = listBits r + 1 + tableBits t := by rw [hrt, tableBits_cons]
    rw [hSdef, SInstance.inputBits]; omega
  set T := S + 2 with hT
  have hT2 : 2 ≤ T := by omega
  have e1 : opBound (S + 1) = 17 * T ^ 2 := by rw [opBound, hT]
  have e2 : opBound (3 * (S + 1) + 1) ≤ 153 * T ^ 2 := by
    unfold opBound; nlinarith
  have eE : entryBound S ≤ 344 * T ^ 2 := by
    unfold entryBound; rw [e1]; nlinarith
  have eL : opBound (1 + (n + 1) * (6 * (S + 1) + 3)) ≤ 833 * T ^ 4 := by
    have h6 : 6 * (S + 1) + 3 ≤ 6 * T := by omega
    have : 1 + (n + 1) * (6 * (S + 1) + 3) + 1 ≤ 7 * T ^ 2 := by nlinarith
    unfold opBound
    calc 17 * (1 + (n + 1) * (6 * (S + 1) + 3) + 1) ^ 2 ≤ 17 * (7 * T ^ 2) ^ 2 := by gcongr
      _ = 833 * T ^ 4 := by ring
  have hnT : n + 1 ≤ T := by omega
  have hmT : m + 1 ≤ T := by omega
  have hmT' : m ≤ T := by omega
  have hST : S + 1 ≤ T := by omega
  have hS' : S ≤ T := by omega
  calc (serialDecideT I n m).time
      ≤ (T * (T * (344 * T ^ 2) + T) + T) + T * (1 + T + T * (2 * T + 17 * T ^ 2) + T) + T * T +
          T * (17 * T ^ 2 + 833 * T ^ 4) + T + 833 * T ^ 4 + 1 := by
        refine h.trans ?_
        rw [e1]
        gcongr
    _ ≤ 3000 * T ^ 5 := by
        have h1 : 1 ≤ T ^ 5 := Nat.one_le_pow _ _ (by omega)
        have h2 : T ≤ T ^ 5 := by
          calc T = T ^ 1 := (pow_one T).symm
            _ ≤ T ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : T ^ 2 ≤ T ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        have h5 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith

/-- A bound on the length of the code of one transfer, for input tables of structural size at
most `S`. -/
def transferCodeBound (S : ℕ) : ℕ := 2 * (3 * (3 * (S + 1) + 1) + 1) + 4

/-- A bound on the ticks of one type in the construction of the mechanism. -/
def mechStepBound (m S : ℕ) : ℕ :=
  (1 + (S + 1) + m * (2 * (S + 1) + opBound (S + 1)) + (S + 1)) + (S + 1) +
    (opBound (S + 1) + 1) + (m + 1) + transferCodeBound S

theorem mechLoopT_bound (I : SInstance) (m S : ℕ) (hu : tableBits I.u ≤ S)
    (hg : tableBits I.g ≤ S) : ∀ {k : ℕ} (idx : Fin k → ℕ) (acc : List Bool),
      (mechLoopT I m idx acc).time ≤ k * mechStepBound m S ∧
        (mechLoopT I m idx acc).ret.length ≤ acc.length + k * (m + 1 + transferCodeBound S)
  | 0, _, acc => by simp [mechLoopT]
  | k + 1, idx, acc => by
    simp only [mechLoopT, TimeM.time_bind, TimeM.ret_bind, pushUnaryT_time, pushQT_time]
    set r := (chosenValueT I m (idx 0)).ret
    set p := (subQT r.2 (read2T I.u (idx 0) r.1).ret).ret
    have h1 := chosenValueT_time_le (m := m) I S hg (idx 0)
    have h2 := read2T_time_le I.u (idx 0) r.1
    have l1 : lenQ r.2 ≤ S + 1 := lenQ_chosenValueT_le I S hg (idx 0)
    have l2 := (lenQ_read2T_le I.u (idx 0) r.1).trans (show tableBits I.u + 1 ≤ S + 1 by omega)
    have h3 := subQT_time_le r.2 (read2T I.u (idx 0) r.1).ret (S + 1) l1 l2
    have l3 : lenQ p ≤ 2 * lenQ r.2 + lenQ (read2T I.u (idx 0) r.1).ret + 1 := subQT_len _ _
    have b3 := bitsQ_le_lenQ p
    have hq : (encQ p).length ≤ transferCodeBound S := by
      rw [encQ_length]; unfold transferCodeBound; omega
    have ho : (r.1 : ℕ) ≤ m := Nat.lt_succ_iff.mp r.1.isLt
    obtain ⟨t4, l4⟩ := mechLoopT_bound I m S hu hg (fun i => idx i.succ)
      (pushQT p (pushUnaryT r.1 acc).ret).ret
    simp only [pushQT_ret, pushUnaryT_ret, List.length_append, List.length_reverse,
      encUnary_length] at t4 l4 ⊢
    have hstep : (chosenValueT I m (idx 0)).time + (read2T I.u (idx 0) r.1).time +
        (subQT r.2 (read2T I.u (idx 0) r.1).ret).time + ((r.1 : ℕ) + 1) + (encQ p).length ≤
          mechStepBound m S := by
      unfold mechStepBound; omega
    rw [Nat.succ_mul, Nat.succ_mul]
    constructor <;> omega

/-- **Construction cost, explicit form.** For every instance and declared dimensions `n`, `m`,
with structural size `S = inputBits`, the emission of the mechanism takes at most
`(n + 1) mechStepBound m S + (n + 1)(m + 1 + transferCodeBound S)` ticks: the first term bounds
the row scans, reads, subtractions and writes of the `n + 1` types, the second the final
reversal of the output. No shape hypothesis is needed. -/
theorem serialMechanismT_time_le_explicit (I : SInstance) :
    (serialMechanismT I n m).time ≤ (n + 1) * mechStepBound m I.inputBits +
      (n + 1) * (m + 1 + transferCodeBound I.inputBits) := by
  have hu : tableBits I.u ≤ I.inputBits := by rw [SInstance.inputBits]; omega
  have hg : tableBits I.g ≤ I.inputBits := by rw [SInstance.inputBits]; omega
  obtain ⟨t, l⟩ := mechLoopT_bound I m I.inputBits hu hg (k := n + 1) (fun θ => θ.val) []
  simp only [serialMechanismT, TimeM.time_bind, pushT_time]
  simp only [List.length_nil, zero_add] at l
  omega

/-- **Construction cost, polynomial form.** In the declared shape, the emission of the
mechanism takes at most `200 (S + 2)^4` ticks, for the structural size `S = inputBits`. -/
theorem serialMechanismT_time_le (I : SInstance) (hS : I.Shape n m) :
    (serialMechanismT I n m).time ≤ 200 * (I.inputBits + 2) ^ 4 := by
  obtain ⟨-, hgl, hpl, -, hgr⟩ := hS
  have h := serialMechanismT_time_le_explicit (n := n) (m := m) I
  set S := I.inputBits with hSdef
  have hn : n + 1 ≤ S := by
    have := length_le_listBits I.prior
    rw [hSdef, SInstance.inputBits]; omega
  have hm : m + 1 ≤ S := by
    obtain ⟨r, t, hrt⟩ : ∃ r t, I.g = r :: t := by
      cases hI : I.g with
      | nil => rw [hI] at hgl; simp at hgl
      | cons r t => exact ⟨r, t, rfl⟩
    have hr := hgr r (by rw [hrt]; simp)
    have := length_le_listBits r
    have : tableBits I.g = listBits r + 1 + tableBits t := by rw [hrt, tableBits_cons]
    rw [hSdef, SInstance.inputBits]; omega
  set T := S + 2 with hT
  have hT2 : 2 ≤ T := by omega
  have e1 : opBound (S + 1) = 17 * T ^ 2 := by rw [opBound, hT]
  have eq : transferCodeBound S ≤ 18 * T := by unfold transferCodeBound; omega
  have hnT : n + 1 ≤ T := by omega
  have hmT : m + 1 ≤ T := by omega
  have hmT' : m ≤ T := by omega
  have hST : S + 1 ≤ T := by omega
  have eB : mechStepBound m S ≤ 1 + T + T * (2 * T + 17 * T ^ 2) + T + T + (17 * T ^ 2 + 1) +
      T + 18 * T := by
    unfold mechStepBound
    rw [e1]
    gcongr
  calc (serialMechanismT I n m).time
      ≤ T * (1 + T + T * (2 * T + 17 * T ^ 2) + T + T + (17 * T ^ 2 + 1) + T + 18 * T) +
          T * (T + 18 * T) := by
        refine h.trans ?_
        gcongr
    _ ≤ 200 * T ^ 4 := by
        have h2 : T ^ 2 ≤ T ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : T ≤ T ^ 4 := by
          calc T = T ^ 1 := (pow_one T).symm
            _ ≤ T ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith

end CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead
