/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Merged enumeration of coin tapes for an early-stopping program

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52. Vadhan gives exhaustive deterministic simulation with a factor
exponential in the bit budget. The compressed finite-state count, early-stop accounting and
resource comparison are proved here for a supplied bounded-width transition system; no general
polynomial-width representation is claimed.
-/

@[expose] public section
open Finset

namespace MergedTapeEnumeration

variable {w v m : ℕ}

/-- **A configuration before the coin bound expires.** Halt now with the supplied verdict or
read one fair bit and select the corresponding state of a next layer of width `v`. Both edges
may have the same target; they are distinct coin outcomes nevertheless.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52, assumes a random-bit budget. The explicit branch-or-halt input
model and merging of targets are specified here. -/
inductive Node (v : ℕ)
  | halt (answer : Bool)
  | ask (zero one : Fin v)
  deriving DecidableEq

/-- **Layered coin program.** A program of width `w` at its current layer and remaining budget
`m` ends with a table of terminal answers when `m=0`. A preceding layer contains one instruction
per state and a single shared tail program. Widths may change; all edges are well typed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52, gives unrestricted full-tape simulation. The table input and
operation bounds here require an already available configuration graph. -/
inductive Program : ℕ → ℕ → Type
  | last {w : ℕ} (answers : Vector Bool w) : Program w 0
  | layer {w v m : ℕ} (row : Vector (Node v) w) (tail : Program v m) : Program w (m + 1)

/-- **One adaptive run.** Starting at state `q`, read bits of a fixed tape from the beginning.
Return the decision and the number of bits actually examined: a halt reads none of the suffix;
a branch consumes its first bit even when the two successor indices coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52, uses the output on a fixed tape. This semantics explicitly records
how much of that tape affects the path. -/
def Program.run : {w m : ℕ} → Program w m → Fin w → (Fin m → Bool) → Bool × ℕ
  | _, _, .last a, q, _ => (a[q], 0)
  | _, _, .layer row tail, q, t => match row[q] with
    | .halt b => (b, 0)
    | .ask lo hi => let res := tail.run (if t 0 then hi else lo) (fun i => t i.succ)
                    (res.1, res.2 + 1)

/-- **Backward computation at one node.** Given `mass` completions of the current layer and
an array of successor counts, a terminal answer contributes all or none of those completions;
a coin branch adds both successor counts. Flag a branch addition by one, a halt by zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52, averages decisions over complete tapes. The per-node recurrence and
addition charge are derived here. -/
def Node.step (mass : ℕ) (prev : Vector ℕ v) : Node v → ℕ × ℕ
  | .halt b => (if b then mass else 0, 0)
  | .ask i j => (prev[i] + prev[j], 1)

/-- **Scan one row bottom-up.** Append each node's computed counter to the current array and
accumulate its addition charge. Every transition reads only the already materialized successor
array. No recursive call is made when reading either of the two counters at a branch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, p. 52, discusses evaluating complete tapes. This row scan is the separate dynamic program
used here. -/
def scan (mass : ℕ) (prev : Vector ℕ v) (row : List (Node v)) (init : Array ℕ × ℕ) : Array ℕ × ℕ :=
  row.foldl (fun acc node => let p := node.step mass prev
                             (acc.1.push p.1, acc.2 + p.2)) init

private def asks : Node v → Bool
  | .halt _ => false
  | .ask _ _ => true

private theorem scan_spec (mass : ℕ) (prev : Vector ℕ v) (row : List (Node v))
    (init : Array ℕ × ℕ) : (scan mass prev row init).1.toList =
      init.1.toList ++ row.map (fun q => (q.step mass prev).1) ∧
    (scan mass prev row init).2 = init.2 + (row.filter asks).length := by
  induction row generalizing init with
  | nil => simp [scan]
  | cons q qs ih =>
    obtain ⟨he, ha⟩ := ih (init.1.push (q.step mass prev).1, init.2 + (q.step mass prev).2)
    cases q <;> simp_all [scan, Node.step, List.filter_cons, asks, Nat.add_assoc]; omega

/-- **Result and resource counters of a backward sweep.** `cells` contains the entire current
layer. `mass` counts full tapes from here; `writes` counts state counters filled, `adds` the
branch additions, and `peak` the maximum number of frontier counter slots (old row plus current
row during a scan). This omits read-only graph storage, administrative scalars and control stack.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52. These resource fields describe the finite shared-state evaluator
here, not a space claim from the book. -/
structure Result (w : ℕ) where
  cells : Vector ℕ w
  mass : ℕ
  writes : ℕ
  adds : ℕ
  peak : ℕ

/-- **Compute a complete frontier once.** A final state stores 0 or 1. Compute the shared tail
once, double its common tape mass once per layer, then scan the instruction row. A new counter
buffer grows from empty to its final size while its predecessor stays available. The peak is
in logical entries, not allocator bytes or bit-operation time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52, gives time $O(t2^m)$ by enumeration. The actual bottom-up evaluator
for an explicit DAG is implemented here. -/
def Program.sweep : {w m : ℕ} → Program w m → Result w
  | w, _, .last a => ⟨a.map Bool.toNat, 1, w, 0, w⟩
  | _, _, .layer row tail =>
    let p := tail.sweep
    let mass := p.mass + p.mass
    let cur := scan mass p.cells row.toList (#[], 0)
    let out : Vector ℕ _ := ⟨cur.1, by
      have h := congrArg List.length (scan_spec mass p.cells row.toList (#[], 0)).1
      simpa [cur] using h⟩
    ⟨out, mass, p.writes + out.toArray.size, p.adds + cur.2,
      max p.peak (p.cells.toArray.size + out.toArray.size)⟩

private theorem row_size (mass : ℕ) (prev : Vector ℕ v) (row : Vector (Node v) w) :
    (scan mass prev row.toList (#[], 0)).1.size = w := by
  simpa using congrArg List.length (scan_spec mass prev row.toList (#[], 0)).1

private theorem entry (row : Vector (Node v) w) (tail : Program v m) (q : Fin w) :
    (Program.layer row tail).sweep.cells[q] =
      (row[q].step (tail.sweep.mass + tail.sweep.mass) tail.sweep.cells).1 := by
  have he := (scan_spec (tail.sweep.mass + tail.sweep.mass) tail.sweep.cells row.toList (#[], 0)).1
  simp only [List.nil_append] at he
  apply_fun (fun l => l[q.val]?) at he
  have hq : q.val < (scan (tail.sweep.mass + tail.sweep.mass) tail.sweep.cells row.toList
      (#[], 0)).1.size := by rw [row_size]; exact q.isLt
  simpa [Program.sweep, Fin.getElem_fin, List.getElem?_map, Array.getElem?_eq_getElem hq] using he

/-- **Exact transition and accounting equations.** For any nonfinal row, the materialized
counter of state `q` is obtained by one `step` on the stored successor row. A width-`w` scan
writes exactly `w` additional state counters and adds once per branch instruction, including
parallel edges, but not for halts. Its two frontier sizes are `w` and `v`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52, counts complete random strings. This local work certificate is
specific to the explicit layered evaluator here. -/
theorem layer_spec (row : Vector (Node v) w) (tail : Program v m) :
    let p := (Program.layer row tail).sweep
    let t := tail.sweep
    (∀ q : Fin w, p.cells[q] = (row[q].step (t.mass + t.mass) t.cells).1) ∧
      p.writes = t.writes + w ∧ p.adds = t.adds +
        (row.toList.filter fun node => match node with
          | .halt _ => false | .ask _ _ => true).length ∧
      p.peak = max t.peak (v + w) := by
  refine ⟨entry row tail, ?_⟩
  simp only [Program.sweep, Vector.size_toArray, row_size, (scan_spec _ _ _ _).2, Nat.zero_add]
  exact ⟨trivial, rfl, trivial⟩

private theorem mass_eq (P : Program w m) : P.sweep.mass = 2 ^ m := by
  induction P with
  | last => rfl
  | layer row tail ih => simp [Program.sweep, ih, pow_succ, Nat.mul_two]

private theorem split_count {m : ℕ} (F : (Fin (m + 1) → Bool) → Bool) :
    #{z | F z = true} = #{z | F (Fin.cons false z) = true} + #{z | F (Fin.cons true z) = true} := by
  let E := Fin.consEquiv fun _ : Fin (m + 1) => Bool
  simp only [card_filter]
  rw [← E.sum_comp (fun z => if F z = true then 1 else 0), Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [E, Fin.consEquiv_apply]
  exact Nat.add_comm _ _

/-- **Exact accepting-tape count.** In every state of any layer with `m` bits remaining the
stored numerator equals the number of full `m`-bit words on which the early-stopping semantics
accepts. Its denominator is exactly $2^m$. Thus halting early counts all unread completions,
not just one terminal visit. Duplicate successor edges each contribute their own multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52, uses exact uniform-tape averaging. Here the shared-state recurrence
is proved equal to that direct count. -/
theorem count_spec (P : Program w m) (q : Fin w) :
    P.sweep.mass = 2 ^ m ∧ P.sweep.cells[q] = #{r | (P.run q r).1 = true} := by
  refine ⟨mass_eq P, ?_⟩
  induction P with
  | last a => cases h : a[q.val] <;> simp [Program.sweep, Program.run, Fin.getElem_fin, h]
  | layer row tail ih =>
    rw [entry, split_count]
    cases h : row[q] with
    | halt b => cases b <;> simp [Program.run, h, Node.step, mass_eq]
    | ask lo hi => simp [Program.run, h, Node.step, ih, Fin.cons_succ]

/-- **Counter capacity, probability and a tie-safe decision.** With `m` fair-bit positions,
every state counter occupies at most `m+1` binary digits, including the all-accept value $2^m$.
The exact dyadic acceptance is its ratio to the shared mass. A strict-majority decision is true
exactly when that probability exceeds `1/2`; the convention at equality is rejection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52, computes the rational acceptance by full enumeration. The counter
capacity and comparison using this evaluator are shown here. -/
theorem decision (P : Program w m) (q : Fin w) : P.sweep.cells[q] < 2 ^ (m + 1) ∧
    (P.sweep.cells[q] : ℚ) / P.sweep.mass = (#{r | (P.run q r).1 = true} : ℚ) / 2 ^ m ∧
    (decide (P.sweep.mass < 2 * P.sweep.cells[q]) = true ↔
      (1 / 2 : ℚ) < (#{r | (P.run q r).1 = true} : ℚ) / 2 ^ m) := by
  obtain ⟨hm, he⟩ := count_spec P q
  have hc : #{r | (P.run q r).1 = true} ≤ 2 ^ m := by simpa using
    (card_le_univ (univ.filter fun r => (P.run q r).1 = true))
  have pos := Nat.two_pow_pos m
  rw [hm, he]
  push_cast
  refine ⟨by rw [pow_succ]; omega, rfl, ?_⟩
  rw [decide_eq_true_eq, lt_div_iff₀ (by positivity)]
  have cast : (2 ^ m < 2 * #{r | (P.run q r).1 = true}) ↔
      (2 : ℚ) ^ m < 2 * (#{r | (P.run q r).1 = true} : ℚ) := by norm_cast
  rw [cast]; constructor <;> intro h <;> linarith

/-- **Unread tape bits do not affect the path.** If a run from the given state consumes `k`
bits, then `k≤m`, and every other full tape agreeing on those first `k` positions returns the
same decision *and* consumes exactly `k` bits. Thus the stopping prefix, not a distinguished
padding value, determines the result.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52, counts full coin strings. This prefix invariance is proved for the
adaptive early-stop semantics defined here. -/
theorem prefix_spec (P : Program w m) (q : Fin w) (t : Fin m → Bool) :
    (P.run q t).2 ≤ m ∧ ∀ u, (∀ i : Fin m, i.val < (P.run q t).2 → u i = t i) →
      P.run q u = P.run q t := by
  induction P with
  | last a => simp [Program.run]
  | layer row tail ih =>
    cases h : row[q] with
    | halt b => simp [Program.run, h]
    | ask lo hi =>
      let s := if t 0 then hi else lo
      let rest := fun i => t (Fin.succ i)
      have ht := ih s rest
      simp only [Program.run, h]
      refine ⟨Nat.succ_le_succ ht.1, fun u hu => ?_⟩
      have hfirst := hu 0 (Nat.zero_lt_succ _)
      rw [hfirst]
      have he := ht.2 (fun i => u i.succ) (fun i hi => hu i.succ (Nat.succ_lt_succ hi))
      change ((tail.run s (fun i => u i.succ)).1, (tail.run s (fun i => u i.succ)).2 + 1) = _
      rw [he]

/-- **Width bound on the supplied DAG.** Every materialized layer, including the final layer,
contains at most `W` entries. Width refers to distinct configurations, not incoming tape paths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, p. 52, bounds random bits and time but not configuration width. This additional hypothesis
is used only for the dynamic program's resources here. -/
def Program.Bounded (W : ℕ) : {w m : ℕ} → Program w m → Prop
  | w, _, .last _ => w ≤ W
  | w, _, .layer _ tail => w ≤ W ∧ tail.Bounded W

/-- **Work and frontier bound.** With width at most `W` and `m` nonfinal layers, the evaluator
writes at most `(m+1)W` state counters and performs at most `mW` branch additions (two successor
counter reads apiece), plus `m` shared mass doublings. At most `2W` frontier counters coexist,
so `2W(m+1)` bits suffice for their payloads. Table access and arithmetic here are charged as
operations; graph construction, recursive control and allocator overhead are excluded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.1, Proposition 3.3, p. 52. This width-sensitive bound is derived for the explicit DAG, not for
arbitrary BPP machines without a small available configuration graph. -/
theorem resources (P : Program w m) (W : ℕ) (hw : P.Bounded W) :
    P.sweep.writes ≤ (m + 1) * W ∧ P.sweep.adds ≤ m * W ∧ P.sweep.peak ≤ 2 * W := by
  have head {a k} (Q : Program a k) (h : Q.Bounded W) : a ≤ W := by
    cases Q <;> simp_all [Program.Bounded]
  induction P with
  | last a =>
    have h := head (.last a) hw
    simp only [Program.sweep, Nat.zero_add, Nat.one_mul, Nat.zero_mul]; omega
  | @layer w v m row tail ih =>
    obtain ⟨writes, adds, peak⟩ := ih hw.2
    have hprev := head tail hw.2
    have hf := List.length_filter_le asks row.toList
    simp only [Vector.length_toList] at hf
    simp only [Program.sweep, Vector.size_toArray, (scan_spec _ _ _ _).2, Nat.zero_add]
    rw [row_size]
    have hnew := hw.1
    rw [Nat.succ_mul, Nat.succ_mul] at *
    omega

end MergedTapeEnumeration
