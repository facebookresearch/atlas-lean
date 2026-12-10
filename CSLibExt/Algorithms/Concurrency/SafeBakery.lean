/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Concurrency.BakeryNProcesses
public import CSLibExt.Foundations.Semantics.LTS.FairProgress
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Lamport's bakery algorithm over safe registers

The bakery algorithm of L. Lamport, *A New Solution of Dijkstra's Concurrent Programming
Problem*, Comm. ACM 17(8), 1974, 453–455, for `N` processes whose single-writer registers
`choosing[i]` and `number[i]` are only *safe*: a read that overlaps a write of the same register
may return any value. Processes may fail and recover. The model is a CSLib labelled transition
system (`safeBakeryLTS`). The algorithm guarantees mutual exclusion, serves processes first come,
first served, and, under weak fairness with finitely many failures, lets every trying process that
does not fail enter its critical section; the module
`CSLibExt.Algorithms.Concurrency.SafeBakeryCorrectness` collects the three properties
(`Cslib.Algorithms.Concurrency.SafeBakery.safeBakery_correctness`).

## Main definitions

* `SafeBakeryPC`, `SafeBakeryState`: program counters and states, with the stored value of each
  register and the number of writes of it started so far.
* `SafeBakeryLabel`: a step is a request of process `i` to leave its noncritical section, another
  step of `i`, or a failure of `i`.
* `SafeBakeryStep`, `safeBakeryLTS`, `safeBakeryInit`: the steps, the transition system and its
  initial state.
* `Waiting`, `IsTrying`: the process waits in its loop L2–L3; the process has left its
  noncritical section and not yet entered its critical section.

## Implementation notes

* *Results:* the three properties are undocumented, as the page theorem `safeBakery_correctness`
  collects them: `safeBakery_mutualExclusion` (in every reachable state, at most one process is in
  its critical section), `safeBakery_firstComeFirstServed` (first come, first served, unless the
  waiting process fails) and `safeBakery_starvationFree` (starvation freedom under weak fairness
  with finitely many failures).
* *Registers:* process `i` writes only `choosing[i]` and `number[i]`. A write has a start event
  and an end event; the stored value changes at the end. Whether a register is being written is
  determined by the program counter of its writer (`writingChoosing`, `writingNumber`).
* *Reads:* a read has a start event, which records the number of writes of the register started
  so far and whether one is in progress, and an end event. If no write was in progress at the
  start and none started since, the read returns the stored value; otherwise it may return any
  value. Busy-waiting re-reads are steps.
* *Failures:* a failure of `i` may happen at any time (`SafeBakeryStep.fail`). Following Lamport,
  the failed process goes to its noncritical section and halts, there may be a period during
  which reads of its memory return arbitrary values, and its registers then hold zero: in the
  model the failure starts writes of zero to both registers, and `SafeBakeryStep.recover` ends
  them and returns the process to its noncritical section.
* *Program of process `i`* (Lamport's statements in brackets):
  `ncs` → `raise` (writing `choosing[i] := 1`) [L1] → `doorway U m` (reading `number[k]` for the
  unread `k ∈ U`, in any order, with running maximum `m`) → `writeTicket (m + 1)` (writing
  `number[i] := 1 + m`) → `afterTicket` → `lower` (writing `choosing[i] := 0`) → `l2 j` (reading
  `choosing[j]` until it is `0`) [L2] → `l3 j` (reading `number[j]`, which is read once, until
  not `number[j] ≠ 0 ∧ (number[j], j) < (number[i], i)`) [L3] → … → `l2 N` → `cs` → `release`
  (writing `number[i] := 0`) → `ncs`. A process knows its own `number[i]`. Lamport's doorway,
  while `choosing[i] = 1`, runs from `raise` to `lower`.
* The registers hold natural numbers, as the written values are; a read overlapping a write
  returns an arbitrary natural number.
* *Schedules:* every step is a step of one process. Weak fairness is main's
  `Cslib.LTS.OmegaExecution.WeaklyFair`, for the class of the steps `step k` of each process `k`:
  a process may stay in its noncritical section forever, and a process outside it keeps moving.
* *Mutual exclusion* (`safeBakery_mutualExclusion`) is Lamport's Assertion 2, as an invariant
  (`SafeBakeryInv`, `inv_of_canReach`): a waiting process is *ahead of* (`AheadOf`) the processes
  whose indices its loop has passed. A read of `choosing[k]` that overlaps a write of it and
  returns `0` leaves `k` either behind the reader or holding a ticket that L3 then compares, which
  is Lamport's remark that `choosing[k]` "has essentially just two values".
* *First come, first served* (`safeBakery_firstComeFirstServed`) is Lamport's Assertion 1 with
  Assertion 2: once `k` is in its noncritical section while `i` waits, `i` stays ahead of `k`
  until `i` enters its critical section or fails (`aheadOf_of_waiting`).
* *Starvation freedom* (`safeBakery_starvationFree`) follows Lamport's Assertion 3. If a trying
  process `i` that does not fail never entered its critical section, then `i` would finish its
  loop-free doorway and wait forever, and, after the last failure, every other process would
  eventually stay in its noncritical section or wait forever: once it is in its noncritical
  section while `i` waits, first come, first served keeps it out of its critical section. Then no
  register is written any more, every later read is clean, and the waiting process with the least
  (ticket, name) pair passes its loop (`loopMeasure` decreases) and enters its critical section.
  Progress under weak fairness is `Cslib.LTS.OmegaExecution.WeaklyFair.exists_of_variant`; a
  process outside its noncritical section can always take a step (`enabled_of_ne_ncs`).
* `Before`, Lamport's order on (ticket, name) pairs, is main's
  `Cslib.Algorithms.Concurrency.BakeryNProcesses.Before`.

## References

* L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8),
  1974, 453–455: the algorithm, the failure model and first come, first served (p. 454),
  Assertions 1–3 and the paragraph after them (pp. 454–455).
-/

@[expose] public section

namespace Cslib.Algorithms.Concurrency.SafeBakery

open BakeryNProcesses (Before before_asymm before_of_not)

variable {N : ℕ}

/-! ### The model -/

/-- **Program counter of a bakery process over safe registers.** For process $i$, `raise`,
`writeTicket n`, `lower` and `release`: writing $\mathit{choosing}[i]\gets 1$,
$\mathit{number}[i]\gets n$, $\mathit{choosing}[i]\gets 0$ and $\mathit{number}[i]\gets 0$;
`doorway U m`: choosing, with the entries $U$ still to read and running maximum $m$;
`readNumber U m r c w`, `readChoosing j c w` and `readL3 j c w`: reading $\mathit{number}[r]$ in the
doorway, $\mathit{choosing}[j]$ at L2 and $\mathit{number}[j]$ at L3, the read having started after
$c$ writes of the register had begun, with a write in progress at that instant if $w$ is true;
`afterTicket`: between the ticket and resetting $\mathit{choosing}[i]$; `l2 j`, `l3 j`: at L2 and L3
for index `j`; `crashed`: failed, with the reset of its registers in progress.

Source: introduced here, for the program of processor $i$ of L. Lamport, *A New Solution of
Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8), 1974, 453–455, p. 454, which is
stated there for reads that may return any value when they overlap a write, and for failures. -/
inductive SafeBakeryPC (N : ℕ)
  | ncs
  | raise
  | doorway (U : Finset (Fin N)) (m : ℕ)
  | readNumber (U : Finset (Fin N)) (m : ℕ) (r : Fin N) (c : ℕ) (w : Bool)
  | writeTicket (n : ℕ)
  | afterTicket
  | lower
  | l2 (j : ℕ)
  | readChoosing (j : ℕ) (c : ℕ) (w : Bool)
  | l3 (j : ℕ)
  | readL3 (j : ℕ) (c : ℕ) (w : Bool)
  | cs
  | release
  | crashed

/-- **State of the bakery algorithm over safe registers**: program counters, the stored values of
the registers, and the number of writes of each register started so far.

Source: introduced here, for the common store $\mathit{choosing}[1:N]$, $\mathit{number}[1:N]$ of L.
Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8), 1974,
453–455, p. 454, which is stated there with the entries of processor $i$ in its own memory. -/
structure SafeBakeryState (N : ℕ) where
  /-- The program counter of each process. -/
  pc : Fin N → SafeBakeryPC N
  /-- The stored value of `choosing[i]` (`true` for Lamport's `1`). -/
  choosing : Fin N → Bool
  /-- The stored value of `number[i]`. -/
  number : Fin N → ℕ
  /-- The number of writes of `choosing[i]` started so far. -/
  choosingWrites : Fin N → ℕ
  /-- The number of writes of `number[i]` started so far. -/
  numberWrites : Fin N → ℕ

-- The part of a state that a step of one process changes.
structure SafeBakeryLocal (N : ℕ) where
  /-- The program counter. -/
  pc : SafeBakeryPC N
  /-- The stored value of `choosing`. -/
  choosing : Bool
  /-- The stored value of `number`. -/
  number : ℕ
  /-- The number of writes of `choosing` started so far. -/
  choosingWrites : ℕ
  /-- The number of writes of `number` started so far. -/
  numberWrites : ℕ

/-- **Label of a step of the bakery algorithm over safe registers**: process $i$ leaving its
noncritical section (`request i`), another step of $i$ (`step i`), or a failure of $i$
(`fail i`).

Source: introduced here, for the steps of the processors of L. Lamport, *A New Solution of
Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8), 1974, 453–455, p. 454, which is
stated there for processors that may fail at any time. -/
inductive SafeBakeryLabel (N : ℕ)
  | request (i : Fin N)
  | step (i : Fin N)
  | fail (i : Fin N)

-- The process taking a step.
def SafeBakeryLabel.proc : SafeBakeryLabel N → Fin N
  | .request i | .step i | .fail i => i

-- `choosing[i]` is being written.
def writingChoosing : SafeBakeryPC N → Bool
  | .raise | .lower | .crashed => true
  | _ => false

-- `number[i]` is being written.
def writingNumber : SafeBakeryPC N → Bool
  | .writeTicket _ | .release | .crashed => true
  | _ => false

namespace SafeBakeryState

-- The part of `s` that belongs to process `p`.
def loc (s : SafeBakeryState N) (p : Fin N) : SafeBakeryLocal N :=
  ⟨s.pc p, s.choosing p, s.number p, s.choosingWrites p, s.numberWrites p⟩

-- `s` with the part of process `p` replaced by `l`.
def setLocal (s : SafeBakeryState N) (p : Fin N) (l : SafeBakeryLocal N) : SafeBakeryState N :=
  ⟨Function.update s.pc p l.pc, Function.update s.choosing p l.choosing,
    Function.update s.number p l.number, Function.update s.choosingWrites p l.choosingWrites,
    Function.update s.numberWrites p l.numberWrites⟩

end SafeBakeryState

open SafeBakeryState

/-- **One step of the bakery algorithm over safe registers**: in state $s$, the step with label
$\ell$ gives the process `ℓ.proc` the new local part. The read steps `readEnd`, `l2Busy`,
`l2Free`, `l3Wait` and `l3Pass` return the stored value when the read overlapped no write, and any
value otherwise. A failure (`fail`) starts writes of zero to both registers of the process, and
its recovery (`recover`) ends them and returns the process to its noncritical section.

Source: introduced here, for the program and the failures of L. Lamport, *A New Solution of
Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8), 1974, 453–455, p. 454, which are
stated there for reads that may return any value when they overlap a write, and for a failed
processor that goes to its noncritical section, whose memory may return arbitrary values for a
period and then zero. -/
inductive SafeBakeryStep (s : SafeBakeryState N) : SafeBakeryLabel N → SafeBakeryLocal N → Prop
  | request (p : Fin N) : s.pc p = .ncs →
      SafeBakeryStep s (.request p)
        { s.loc p with pc := .raise, choosingWrites := s.choosingWrites p + 1 }
  | raiseEnd (p : Fin N) : s.pc p = .raise →
      SafeBakeryStep s (.step p) { s.loc p with pc := .doorway Finset.univ 0, choosing := true }
  | readStart (p : Fin N) (U : Finset (Fin N)) (m : ℕ) (r : Fin N) : s.pc p = .doorway U m →
      r ∈ U →
      SafeBakeryStep s (.step p)
        { s.loc p with
          pc := .readNumber (U.erase r) m r (s.numberWrites r) (writingNumber (s.pc r)) }
  | readEnd (p : Fin N) (U : Finset (Fin N)) (m : ℕ) (r : Fin N) (c : ℕ) (w : Bool) (v : ℕ) :
      s.pc p = .readNumber U m r c w → (w = false → s.numberWrites r = c → v = s.number r) →
      SafeBakeryStep s (.step p) { s.loc p with pc := .doorway U (max m v) }
  | ticketStart (p : Fin N) (m : ℕ) : s.pc p = .doorway ∅ m →
      SafeBakeryStep s (.step p)
        { s.loc p with pc := .writeTicket (m + 1), numberWrites := s.numberWrites p + 1 }
  | ticketEnd (p : Fin N) (n : ℕ) : s.pc p = .writeTicket n →
      SafeBakeryStep s (.step p) { s.loc p with pc := .afterTicket, number := n }
  | lowerStart (p : Fin N) : s.pc p = .afterTicket →
      SafeBakeryStep s (.step p)
        { s.loc p with pc := .lower, choosingWrites := s.choosingWrites p + 1 }
  | lowerEnd (p : Fin N) : s.pc p = .lower →
      SafeBakeryStep s (.step p) { s.loc p with pc := .l2 0, choosing := false }
  | l2Start (p : Fin N) (j : ℕ) (hj : j < N) : s.pc p = .l2 j →
      SafeBakeryStep s (.step p)
        { s.loc p with
          pc := .readChoosing j (s.choosingWrites ⟨j, hj⟩) (writingChoosing (s.pc ⟨j, hj⟩)) }
  | l2Busy (p : Fin N) (j : ℕ) (hj : j < N) (c : ℕ) (w : Bool) : s.pc p = .readChoosing j c w →
      (w = false → s.choosingWrites ⟨j, hj⟩ = c → s.choosing ⟨j, hj⟩ = true) →
      SafeBakeryStep s (.step p) { s.loc p with pc := .l2 j }
  | l2Free (p : Fin N) (j : ℕ) (hj : j < N) (c : ℕ) (w : Bool) : s.pc p = .readChoosing j c w →
      (w = false → s.choosingWrites ⟨j, hj⟩ = c → s.choosing ⟨j, hj⟩ = false) →
      SafeBakeryStep s (.step p) { s.loc p with pc := .l3 j }
  | l3Start (p : Fin N) (j : ℕ) (hj : j < N) : s.pc p = .l3 j →
      SafeBakeryStep s (.step p)
        { s.loc p with
          pc := .readL3 j (s.numberWrites ⟨j, hj⟩) (writingNumber (s.pc ⟨j, hj⟩)) }
  | l3Wait (p : Fin N) (j : ℕ) (hj : j < N) (c : ℕ) (w : Bool) (v : ℕ) :
      s.pc p = .readL3 j c w → (w = false → s.numberWrites ⟨j, hj⟩ = c → v = s.number ⟨j, hj⟩) →
      v ≠ 0 ∧ Before v ⟨j, hj⟩ (s.number p) p →
      SafeBakeryStep s (.step p) { s.loc p with pc := .l3 j }
  | l3Pass (p : Fin N) (j : ℕ) (hj : j < N) (c : ℕ) (w : Bool) (v : ℕ) :
      s.pc p = .readL3 j c w → (w = false → s.numberWrites ⟨j, hj⟩ = c → v = s.number ⟨j, hj⟩) →
      ¬ (v ≠ 0 ∧ Before v ⟨j, hj⟩ (s.number p) p) →
      SafeBakeryStep s (.step p) { s.loc p with pc := .l2 (j + 1) }
  | enter (p : Fin N) : s.pc p = .l2 N → SafeBakeryStep s (.step p) { s.loc p with pc := .cs }
  | releaseStart (p : Fin N) : s.pc p = .cs →
      SafeBakeryStep s (.step p)
        { s.loc p with pc := .release, numberWrites := s.numberWrites p + 1 }
  | releaseEnd (p : Fin N) : s.pc p = .release →
      SafeBakeryStep s (.step p) { s.loc p with pc := .ncs, number := 0 }
  | fail (p : Fin N) :
      SafeBakeryStep s (.fail p)
        { s.loc p with
          pc := .crashed
          choosingWrites := s.choosingWrites p + 1
          numberWrites := s.numberWrites p + 1 }
  | recover (p : Fin N) : s.pc p = .crashed →
      SafeBakeryStep s (.step p) { s.loc p with pc := .ncs, choosing := false, number := 0 }

/-- **The bakery algorithm over safe registers as a CSLib labelled transition system.**

A transition has a source state, a label and a target state. It exists exactly when a local
bakery step from the source with that label produces a new local state for the process named by
the label, and the target replaces just that process's local state with the result.

Source: introduced here, for the algorithm of L. Lamport, *A New Solution of Dijkstra's
Concurrent Programming Problem*, Comm. ACM 17(8), 1974, 453–455, p. 454, which is stated there
for $N$ asynchronous processors communicating only through shared memory. -/
def safeBakeryLTS : Cslib.LTS (SafeBakeryState N) (SafeBakeryLabel N) :=
  ⟨fun s ℓ s' => ∃ l, SafeBakeryStep s ℓ l ∧ s' = s.setLocal ℓ.proc l⟩

/-- **Initial state of the bakery algorithm over safe registers**: every process in its
noncritical section, every register zero and never written.

Source: introduced here, for the initial conditions of L. Lamport, *A New Solution of Dijkstra's
Concurrent Programming Problem*, Comm. ACM 17(8), 1974, 453–455, p. 454, which are stated there
as execution beginning inside the noncritical section with the registers initially zero. -/
def safeBakeryInit : SafeBakeryState N :=
  ⟨fun _ => .ncs, fun _ => false, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-! ### Basic facts about steps -/

section Steps

variable {s : SafeBakeryState N} {ℓ : SafeBakeryLabel N} {l : SafeBakeryLocal N}

@[simp] theorem setLocal_pc_self (p : Fin N) : (s.setLocal p l).pc p = l.pc := by
  simp [setLocal]

@[simp] theorem setLocal_choosing_self (p : Fin N) :
    (s.setLocal p l).choosing p = l.choosing := by simp [setLocal]

@[simp] theorem setLocal_number_self (p : Fin N) : (s.setLocal p l).number p = l.number := by
  simp [setLocal]

@[simp] theorem setLocal_choosingWrites_self (p : Fin N) :
    (s.setLocal p l).choosingWrites p = l.choosingWrites := by simp [setLocal]

@[simp] theorem setLocal_numberWrites_self (p : Fin N) :
    (s.setLocal p l).numberWrites p = l.numberWrites := by simp [setLocal]

theorem setLocal_pc_of_ne {p i : Fin N} (h : i ≠ p) : (s.setLocal p l).pc i = s.pc i := by
  simp [setLocal, Function.update_of_ne h]

theorem setLocal_choosing_of_ne {p i : Fin N} (h : i ≠ p) :
    (s.setLocal p l).choosing i = s.choosing i := by simp [setLocal, Function.update_of_ne h]

theorem setLocal_number_of_ne {p i : Fin N} (h : i ≠ p) :
    (s.setLocal p l).number i = s.number i := by simp [setLocal, Function.update_of_ne h]

theorem setLocal_choosingWrites_of_ne {p i : Fin N} (h : i ≠ p) :
    (s.setLocal p l).choosingWrites i = s.choosingWrites i := by
  simp [setLocal, Function.update_of_ne h]

theorem setLocal_numberWrites_of_ne {p i : Fin N} (h : i ≠ p) :
    (s.setLocal p l).numberWrites i = s.numberWrites i := by
  simp [setLocal, Function.update_of_ne h]

-- The write counters never decrease.
theorem SafeBakeryStep.choosingWrites_le (h : SafeBakeryStep s ℓ l) :
    s.choosingWrites ℓ.proc ≤ l.choosingWrites := by
  cases h <;> simp [SafeBakeryLabel.proc, loc]

theorem SafeBakeryStep.numberWrites_le (h : SafeBakeryStep s ℓ l) :
    s.numberWrites ℓ.proc ≤ l.numberWrites := by
  cases h <;> simp [SafeBakeryLabel.proc, loc]

-- A step that starts no write of `choosing` does not start writing it.
theorem SafeBakeryStep.writingChoosing_eq_false (h : SafeBakeryStep s ℓ l)
    (hc : l.choosingWrites = s.choosingWrites ℓ.proc)
    (hw : writingChoosing (s.pc ℓ.proc) = false) : writingChoosing l.pc = false := by
  cases h <;> simp_all [SafeBakeryLabel.proc, loc, writingChoosing]

theorem SafeBakeryStep.writingNumber_eq_false (h : SafeBakeryStep s ℓ l)
    (hc : l.numberWrites = s.numberWrites ℓ.proc)
    (hw : writingNumber (s.pc ℓ.proc) = false) : writingNumber l.pc = false := by
  cases h <;> simp_all [SafeBakeryLabel.proc, loc, writingNumber]

-- The steps that start a write of `choosing`.
theorem SafeBakeryStep.pc_of_choosingWrites_ne (h : SafeBakeryStep s ℓ l)
    (hc : l.choosingWrites ≠ s.choosingWrites ℓ.proc) :
    l.pc = .raise ∨ l.pc = .lower ∨ l.pc = .crashed := by
  cases h <;> simp_all [SafeBakeryLabel.proc, loc]

-- The steps that start a write of `number`.
theorem SafeBakeryStep.pc_of_numberWrites_ne (h : SafeBakeryStep s ℓ l)
    (hc : l.numberWrites ≠ s.numberWrites ℓ.proc) :
    (∃ m, s.pc ℓ.proc = .doorway ∅ m ∧ l.pc = .writeTicket (m + 1)) ∨ l.pc = .release ∨
      l.pc = .crashed := by
  cases h <;> simp_all [SafeBakeryLabel.proc, loc]

end Steps

/-! ### The invariant -/

-- The process holds a written ticket that it is not rewriting.
def StableTicket : SafeBakeryPC N → Prop
  | .afterTicket | .lower | .l2 _ | .readChoosing _ _ _ | .l3 _ | .readL3 _ _ _ | .cs => True
  | _ => False

-- The process has written its ticket and not yet finished resetting it.
def HasTicket : SafeBakeryPC N → Prop
  | .afterTicket | .lower | .l2 _ | .readChoosing _ _ _ | .l3 _ | .readL3 _ _ _ | .cs
  | .release => True
  | _ => False

-- The process has finished setting `choosing[i]` and not yet finished resetting it.
def Choosing : SafeBakeryPC N → Prop
  | .doorway _ _ | .readNumber _ _ _ _ _ | .writeTicket _ | .afterTicket | .lower => True
  | _ => False

/-- **Waiting process of the bakery algorithm over safe registers**: the process is in its loop
L2–L3.

Source: introduced here, for a processor in the bakery and not in its critical section of L.
Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8), 1974,
453–455, p. 454, which is stated there from the time the processor resets $\mathit{choosing}[i]$ to
zero until it fails or leaves its critical section. -/
def Waiting : SafeBakeryPC N → Prop
  | .l2 _ | .readChoosing _ _ _ | .l3 _ | .readL3 _ _ _ => True
  | _ => False

-- A process with ticket `ni`, name `i` and `ci` writes of `number[i]` is ahead of a process with
-- program counter `pc`, ticket `nk` and name `k`.
def AheadOfPC (ni ci : ℕ) (i : Fin N) : SafeBakeryPC N → ℕ → Fin N → Prop
  | .doorway U m, _, _ => i ∈ U ∨ ni ≤ m
  | .readNumber U m r c w, _, _ => i ∈ U ∨ (r = i ∧ w = false ∧ ci = c) ∨ ni ≤ m
  | .writeTicket n, _, _ => ni < n
  | .afterTicket, nk, k | .lower, nk, k | .l2 _, nk, k | .readChoosing _ _ _, nk, k
  | .l3 _, nk, k | .readL3 _ _ _, nk, k | .cs, nk, k => Before ni i nk k
  | _, _, _ => True

-- Process `i` is ahead of process `k`: whatever `k` does next, it does not overtake `i` while `i`
-- keeps its ticket.
def AheadOf (s : SafeBakeryState N) (i k : Fin N) : Prop :=
  AheadOfPC (s.number i) (s.numberWrites i) i (s.pc k) (s.number k) k

-- The per-process invariant of the bakery algorithm over safe registers.
structure SafeBakeryInv (s : SafeBakeryState N) (i : Fin N) : Prop where
  number_pos : s.pc i ≠ .crashed → (0 < s.number i ↔ HasTicket (s.pc i))
  choosing_eq : s.pc i ≠ .crashed → (s.choosing i = true ↔ Choosing (s.pc i))
  ticket_pos : ∀ n, s.pc i = .writeTicket n → 0 < n
  readNumber : ∀ U m r c w, s.pc i = .readNumber U m r c w →
    c ≤ s.numberWrites r ∧ (w = false → s.numberWrites r = c → writingNumber (s.pc r) = false)
  l2 : ∀ j, s.pc i = .l2 j → j ≤ N ∧ ∀ k : Fin N, k.val < j → k ≠ i → AheadOf s i k
  readChoosing : ∀ j c w, s.pc i = .readChoosing j c w → ∃ hj : j < N,
    (∀ k : Fin N, k.val < j → k ≠ i → AheadOf s i k) ∧
    c ≤ s.choosingWrites ⟨j, hj⟩ ∧
    (w = false → s.choosingWrites ⟨j, hj⟩ = c → writingChoosing (s.pc ⟨j, hj⟩) = false) ∧
    (⟨j, hj⟩ = i → w = false ∧ s.choosingWrites i = c) ∧
    (⟨j, hj⟩ ≠ i → ¬ (w = false ∧ s.choosingWrites ⟨j, hj⟩ = c) →
      AheadOf s i ⟨j, hj⟩ ∨ StableTicket (s.pc ⟨j, hj⟩))
  l3 : ∀ j, s.pc i = .l3 j → ∃ hj : j < N,
    (∀ k : Fin N, k.val < j → k ≠ i → AheadOf s i k) ∧
    (⟨j, hj⟩ ≠ i → AheadOf s i ⟨j, hj⟩ ∨ StableTicket (s.pc ⟨j, hj⟩))
  readL3 : ∀ j c w, s.pc i = .readL3 j c w → ∃ hj : j < N,
    (∀ k : Fin N, k.val < j → k ≠ i → AheadOf s i k) ∧
    c ≤ s.numberWrites ⟨j, hj⟩ ∧
    (w = false → s.numberWrites ⟨j, hj⟩ = c → writingNumber (s.pc ⟨j, hj⟩) = false) ∧
    (⟨j, hj⟩ = i → w = false ∧ s.numberWrites i = c) ∧
    (⟨j, hj⟩ ≠ i → (AheadOf s i ⟨j, hj⟩ ∨ StableTicket (s.pc ⟨j, hj⟩)) ∧
      (¬ (w = false ∧ s.numberWrites ⟨j, hj⟩ = c) → AheadOf s i ⟨j, hj⟩))
  cs : s.pc i = .cs → ∀ k, k ≠ i → AheadOf s i k


/-! ### Preservation of the invariant -/

section Preservation

variable {s : SafeBakeryState N} {ℓ : SafeBakeryLabel N} {l : SafeBakeryLocal N}

theorem aheadOf_setLocal_of_ne {p i k : Fin N} (hi : i ≠ p) (hk : k ≠ p) :
    AheadOf (s.setLocal p l) i k ↔ AheadOf s i k := by
  simp only [AheadOf, setLocal_pc_of_ne hk, setLocal_number_of_ne hk, setLocal_number_of_ne hi,
    setLocal_numberWrites_of_ne hi]

theorem aheadOf_setLocal_self {i k : Fin N} (hk : k ≠ i) (hn : l.number = s.number i)
    (hc : l.numberWrites = s.numberWrites i) :
    AheadOf (s.setLocal i l) i k ↔ AheadOf s i k := by
  simp only [AheadOf, setLocal_pc_of_ne hk, setLocal_number_of_ne hk, setLocal_number_self,
    setLocal_numberWrites_self, hn, hc]

theorem stableTicket_aheadOfPC {ni ci : ℕ} {i k : Fin N} {pc : SafeBakeryPC N} {nk : ℕ}
    (hpc : StableTicket pc) : AheadOfPC ni ci i pc nk k ↔ Before ni i nk k := by
  cases pc <;> simp_all [StableTicket, AheadOfPC]

-- **A step of another process keeps `i` ahead of it**, while `i` is not writing its ticket.
theorem aheadOf_step_other {i : Fin N} (h : SafeBakeryStep s ℓ l) (hi : i ≠ ℓ.proc)
    (hw : writingNumber (s.pc i) = false) (hb : AheadOf s i ℓ.proc) :
    AheadOf (s.setLocal ℓ.proc l) i ℓ.proc := by
  unfold AheadOf at hb ⊢
  rw [setLocal_number_of_ne hi, setLocal_numberWrites_of_ne hi, setLocal_pc_self,
    setLocal_number_self]
  cases h with
  | request p hp => simp [AheadOfPC]
  | raiseEnd p hp => simp [AheadOfPC]
  | readStart p U m r hp hr =>
    simp only [SafeBakeryLabel.proc, hp, AheadOfPC] at hb hi ⊢
    by_cases hri : r = i
    · subst hri; exact Or.inr (Or.inl ⟨rfl, hw, rfl⟩)
    · rcases hb with hU | hle
      · exact Or.inl (Finset.mem_erase.mpr ⟨Ne.symm hri, hU⟩)
      · exact Or.inr (Or.inr hle)
  | readEnd p U m r c w v hp hv =>
    simp only [SafeBakeryLabel.proc, hp, AheadOfPC] at hb hi ⊢
    rcases hb with hU | ⟨rfl, hw', hc⟩ | hle
    · exact Or.inl hU
    · exact Or.inr (by rw [hv hw' hc]; exact le_max_right _ _)
    · exact Or.inr (le_max_of_le_left hle)
  | ticketStart p m hp =>
    simp only [SafeBakeryLabel.proc, hp, AheadOfPC] at hb hi ⊢
    simp only [Finset.notMem_empty, false_or] at hb
    omega
  | ticketEnd p n hp =>
    simp only [SafeBakeryLabel.proc, hp, AheadOfPC] at hb hi ⊢
    exact Or.inl hb
  | lowerStart p hp => simpa [SafeBakeryLabel.proc, hp, AheadOfPC, loc] using hb
  | lowerEnd p hp => simpa [SafeBakeryLabel.proc, hp, AheadOfPC, loc] using hb
  | l2Start p j hj hp => simpa [SafeBakeryLabel.proc, hp, AheadOfPC, loc] using hb
  | l2Busy p j hj c w hp _ => simpa [SafeBakeryLabel.proc, hp, AheadOfPC, loc] using hb
  | l2Free p j hj c w hp _ => simpa [SafeBakeryLabel.proc, hp, AheadOfPC, loc] using hb
  | l3Start p j hj hp => simpa [SafeBakeryLabel.proc, hp, AheadOfPC, loc] using hb
  | l3Wait p j hj c w v hp _ _ => simpa [SafeBakeryLabel.proc, hp, AheadOfPC, loc] using hb
  | l3Pass p j hj c w v hp _ _ => simpa [SafeBakeryLabel.proc, hp, AheadOfPC, loc] using hb
  | enter p hp => simpa [SafeBakeryLabel.proc, hp, AheadOfPC, loc] using hb
  | releaseStart p hp => simp [AheadOfPC]
  | releaseEnd p hp => simp [AheadOfPC]
  | fail p => simp [AheadOfPC]
  | recover p hp => simp [AheadOfPC]

-- A step of another process keeps it behind `i` or holding a stable ticket.
theorem aheadOf_or_stable_step_other {i : Fin N} (h : SafeBakeryStep s ℓ l) (hi : i ≠ ℓ.proc)
    (hw : writingNumber (s.pc i) = false)
    (hb : AheadOf s i ℓ.proc ∨ StableTicket (s.pc ℓ.proc)) :
    AheadOf (s.setLocal ℓ.proc l) i ℓ.proc ∨ StableTicket ((s.setLocal ℓ.proc l).pc ℓ.proc) := by
  rcases hb with hb | hst
  · exact Or.inl (aheadOf_step_other h hi hw hb)
  · rw [setLocal_pc_self]
    unfold AheadOf
    rw [setLocal_pc_self]
    cases h <;> simp_all [SafeBakeryLabel.proc, StableTicket, AheadOfPC, loc]

-- After a step of `p` that starts a write of `choosing[p]`, `p` is behind `i` or holds a stable
-- ticket.
theorem aheadOf_or_stable_of_choosingWrites_ne {i : Fin N} (h : SafeBakeryStep s ℓ l)
    (hc : l.choosingWrites ≠ s.choosingWrites ℓ.proc) :
    AheadOf (s.setLocal ℓ.proc l) i ℓ.proc ∨ StableTicket ((s.setLocal ℓ.proc l).pc ℓ.proc) := by
  unfold AheadOf
  rw [setLocal_pc_self]
  rcases h.pc_of_choosingWrites_ne hc with hpc | hpc | hpc <;> simp [hpc, AheadOfPC, StableTicket]

-- **A step of another process preserves the invariant of process `i`.**
theorem inv_step_other {i : Fin N} (h : SafeBakeryStep s ℓ l) (hi : i ≠ ℓ.proc)
    (hs : SafeBakeryInv s i) : SafeBakeryInv (s.setLocal ℓ.proc l) i := by
  set p := ℓ.proc with hpdef
  have hpc : (s.setLocal p l).pc i = s.pc i := setLocal_pc_of_ne hi
  have hch : (s.setLocal p l).choosing i = s.choosing i := setLocal_choosing_of_ne hi
  have hnum : (s.setLocal p l).number i = s.number i := setLocal_number_of_ne hi
  have hcw : (s.setLocal p l).choosingWrites i = s.choosingWrites i :=
    setLocal_choosingWrites_of_ne hi
  have hnw : (s.setLocal p l).numberWrites i = s.numberWrites i := setLocal_numberWrites_of_ne hi
  -- `AheadOf` and the stable-ticket alternative survive the step
  have hahead : writingNumber (s.pc i) = false → ∀ k, AheadOf s i k →
      AheadOf (s.setLocal p l) i k := by
    intro hw k hk
    by_cases hkp : k = p
    · subst hkp; exact aheadOf_step_other h hi hw hk
    · exact (aheadOf_setLocal_of_ne hi hkp).mpr hk
  have hor : writingNumber (s.pc i) = false → ∀ k, AheadOf s i k ∨ StableTicket (s.pc k) →
      AheadOf (s.setLocal p l) i k ∨ StableTicket ((s.setLocal p l).pc k) := by
    intro hw k hk
    by_cases hkp : k = p
    · subst hkp; exact aheadOf_or_stable_step_other h hi hw hk
    · rw [aheadOf_setLocal_of_ne hi hkp, setLocal_pc_of_ne hkp]; exact hk
  -- the bookkeeping of reads in progress survives the step
  have hcwle : ∀ k, s.choosingWrites k ≤ (s.setLocal p l).choosingWrites k := by
    intro k
    by_cases hkp : k = p
    · subst hkp; rw [setLocal_choosingWrites_self]; exact h.choosingWrites_le
    · rw [setLocal_choosingWrites_of_ne hkp]
  have hnwle : ∀ k, s.numberWrites k ≤ (s.setLocal p l).numberWrites k := by
    intro k
    by_cases hkp : k = p
    · subst hkp; rw [setLocal_numberWrites_self]; exact h.numberWrites_le
    · rw [setLocal_numberWrites_of_ne hkp]
  have hcwclean : ∀ k c, c ≤ s.choosingWrites k →
      (false = false → s.choosingWrites k = c → writingChoosing (s.pc k) = false) →
      (s.setLocal p l).choosingWrites k = c → writingChoosing ((s.setLocal p l).pc k) = false := by
    intro k c hle hcl heq
    by_cases hkp : k = p
    · subst hkp
      rw [setLocal_choosingWrites_self] at heq
      rw [setLocal_pc_self]
      have h1 : s.choosingWrites p ≤ l.choosingWrites := h.choosingWrites_le
      have hsame : l.choosingWrites = s.choosingWrites p := by omega
      exact h.writingChoosing_eq_false hsame (hcl rfl (by omega))
    · rw [setLocal_choosingWrites_of_ne hkp] at heq
      rw [setLocal_pc_of_ne hkp]
      exact hcl rfl heq
  have hnwclean : ∀ k c, c ≤ s.numberWrites k →
      (false = false → s.numberWrites k = c → writingNumber (s.pc k) = false) →
      (s.setLocal p l).numberWrites k = c → writingNumber ((s.setLocal p l).pc k) = false := by
    intro k c hle hcl heq
    by_cases hkp : k = p
    · subst hkp
      rw [setLocal_numberWrites_self] at heq
      rw [setLocal_pc_self]
      have h1 : s.numberWrites p ≤ l.numberWrites := h.numberWrites_le
      have hsame : l.numberWrites = s.numberWrites p := by omega
      exact h.writingNumber_eq_false hsame (hcl rfl (by omega))
    · rw [setLocal_numberWrites_of_ne hkp] at heq
      rw [setLocal_pc_of_ne hkp]
      exact hcl rfl heq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc, hnum]; exact hs.number_pos
  · rw [hpc, hch]; exact hs.choosing_eq
  · rw [hpc]; exact hs.ticket_pos
  · intro U m r c w hr
    rw [hpc] at hr
    obtain ⟨hle, hcl⟩ := hs.readNumber U m r c w hr
    refine ⟨hle.trans (hnwle r), fun hw heq => ?_⟩
    subst hw
    exact hnwclean r c hle hcl heq
  · intro j hj
    rw [hpc] at hj
    obtain ⟨hjN, hlt⟩ := hs.l2 j hj
    have hw : writingNumber (s.pc i) = false := by simp [hj, writingNumber]
    exact ⟨hjN, fun k hk hki => hahead hw k (hlt k hk hki)⟩
  · intro j c w hj
    rw [hpc] at hj
    obtain ⟨hjN, hlt, hle, hcl, hown, hdirty⟩ := hs.readChoosing j c w hj
    have hw : writingNumber (s.pc i) = false := by simp [hj, writingNumber]
    refine ⟨hjN, fun k hk hki => hahead hw k (hlt k hk hki), hle.trans (hcwle _), ?_, ?_, ?_⟩
    · intro hw' heq; subst hw'; exact hcwclean _ c hle hcl heq
    · intro hki
      obtain ⟨hw', hc'⟩ := hown hki
      subst hki
      exact ⟨hw', by rw [hcw]; exact hc'⟩
    · intro hki hnot
      by_cases hclean : w = false ∧ s.choosingWrites ⟨j, hjN⟩ = c
      · -- the read was clean before the step: the step started a write of `choosing[j]`
        obtain ⟨hw', hc'⟩ := hclean
        have hkp : (⟨j, hjN⟩ : Fin N) = p := by
          by_contra hkp
          exact hnot ⟨hw', by rw [setLocal_choosingWrites_of_ne hkp]; exact hc'⟩
        rw [hkp]
        refine aheadOf_or_stable_of_choosingWrites_ne h ?_
        intro heq
        have heq' : l.choosingWrites = s.choosingWrites p := heq
        apply hnot
        refine ⟨hw', ?_⟩
        rw [hkp, setLocal_choosingWrites_self, heq', ← hkp, hc']
      · exact hor hw _ (hdirty hki hclean)
  · intro j hj
    rw [hpc] at hj
    obtain ⟨hjN, hlt, hcur⟩ := hs.l3 j hj
    have hw : writingNumber (s.pc i) = false := by simp [hj, writingNumber]
    exact ⟨hjN, fun k hk hki => hahead hw k (hlt k hk hki), fun hki => hor hw _ (hcur hki)⟩
  · intro j c w hj
    rw [hpc] at hj
    obtain ⟨hjN, hlt, hle, hcl, hown, hcur⟩ := hs.readL3 j c w hj
    have hw : writingNumber (s.pc i) = false := by simp [hj, writingNumber]
    refine ⟨hjN, fun k hk hki => hahead hw k (hlt k hk hki), hle.trans (hnwle _), ?_, ?_, ?_⟩
    · intro hw' heq; subst hw'; exact hnwclean _ c hle hcl heq
    · intro hki
      obtain ⟨hw', hc'⟩ := hown hki
      subst hki
      exact ⟨hw', by rw [hnw]; exact hc'⟩
    · intro hki
      obtain ⟨hor0, hdirty⟩ := hcur hki
      refine ⟨hor hw _ hor0, fun hnot => ?_⟩
      by_cases hclean : w = false ∧ s.numberWrites ⟨j, hjN⟩ = c
      · -- the read was clean before the step: the step started a write of `number[j]`
        obtain ⟨hw', hc'⟩ := hclean
        have hkp : (⟨j, hjN⟩ : Fin N) = p := by
          by_contra hkp
          exact hnot ⟨hw', by rw [setLocal_numberWrites_of_ne hkp]; exact hc'⟩
        have hne : l.numberWrites ≠ s.numberWrites ℓ.proc := by
          intro heq
          have heq' : l.numberWrites = s.numberWrites p := heq
          apply hnot
          refine ⟨hw', ?_⟩
          rw [hkp, setLocal_numberWrites_self, heq', ← hkp, hc']
        rw [hkp] at hor0 ⊢
        rcases h.pc_of_numberWrites_ne hne with ⟨m, hpm, _⟩ | hrel | hcr
        · -- a ticket write starts: `p` was choosing, hence behind `i`
          rcases hor0 with hb | hst
          · exact aheadOf_step_other h hi hw hb
          · rw [hpdef, hpm] at hst; exact absurd hst (by simp [StableTicket])
        · unfold AheadOf; rw [setLocal_pc_self, hrel]; simp [AheadOfPC]
        · unfold AheadOf; rw [setLocal_pc_self, hcr]; simp [AheadOfPC]
      · exact hahead hw _ (hdirty hclean)
  · intro hcs k hki
    rw [hpc] at hcs
    have hw : writingNumber (s.pc i) = false := by simp [hcs, writingNumber]
    exact hahead hw k (hs.cs hcs k hki)

-- From a read of `choosing[k]` that returns `0` without overlapping a write: `k` is behind `i` or
-- holds a stable ticket.
theorem aheadOf_or_stable_of_choosing_false {i k : Fin N} (hk : SafeBakeryInv s k)
    (hw : writingChoosing (s.pc k) = false) (hch : s.choosing k = false) :
    AheadOf s i k ∨ StableTicket (s.pc k) := by
  have hcr : s.pc k ≠ .crashed := by intro h; simp [h, writingChoosing] at hw
  have hnc : ¬ Choosing (s.pc k) := by
    intro h; have := (hk.choosing_eq hcr).mpr h; simp [hch] at this
  unfold AheadOf
  cases hpk : s.pc k <;> simp_all [Choosing, StableTicket, AheadOfPC, writingChoosing]

-- **A step of process `i` preserves its own invariant**, given the invariants of all
-- processes.
theorem inv_step_self {i : Fin N} (h : SafeBakeryStep s ℓ l) (hi : ℓ.proc = i)
    (hs : ∀ k, SafeBakeryInv s k) : SafeBakeryInv (s.setLocal i l) i := by
  subst hi
  cases h with
  | request p hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h0 : s.number p = 0 := by
      have := hii.number_pos (by simp [hp]); rw [hp] at this; simp [HasTicket] at this; omega
    have hc0 : s.choosing p = false := by
      have := hii.choosing_eq (by simp [hp]); rw [hp] at this; simpa [Choosing] using this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [loc, HasTicket, Choosing, h0, hc0]
  | raiseEnd p hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h0 : s.number p = 0 := by
      have := hii.number_pos (by simp [hp]); rw [hp] at this; simp [HasTicket] at this; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [loc, HasTicket, Choosing, h0]
  | readStart p U m r hp hr =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨by simpa [loc, HasTicket] using h1, by simpa [loc, Choosing] using h2,
      by simp [loc], ?_, by simp [loc], by simp [loc], by simp [loc], by simp [loc],
      by simp [loc]⟩
    intro U' m' r' c' w' hr'
    simp only [setLocal_pc_self, loc, SafeBakeryPC.readNumber.injEq] at hr'
    obtain ⟨-, -, rfl, rfl, rfl⟩ := hr'
    refine ⟨?_, fun hw' _ => ?_⟩
    · by_cases hri : r = p
      · subst hri; simp [loc]
      · rw [setLocal_numberWrites_of_ne hri]
    · by_cases hri : r = p
      · subst hri; simp [loc, writingNumber]
      · rw [setLocal_pc_of_ne hri]; exact hw'
  | readEnd p U m r c w v hp hv =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [loc, HasTicket, Choosing]
  | ticketStart p m hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [loc, HasTicket, Choosing]
  | ticketEnd p n hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h2 := hii.choosing_eq (by simp [hp])
    have hn := hii.ticket_pos n hp
    rw [hp] at h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [loc, HasTicket, Choosing]
  | lowerStart p hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [loc, HasTicket, Choosing]
  | lowerEnd p hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h1 := hii.number_pos (by simp [hp])
    rw [hp] at h1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [loc, HasTicket, Choosing]
  | l2Start p j hj hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    obtain ⟨-, hlt⟩ := hii.l2 j hp
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨by simpa [loc, HasTicket] using h1, by simpa [loc, Choosing] using h2,
      by simp [loc], by simp [loc], by simp [loc], ?_, by simp [loc], by simp [loc],
      by simp [loc]⟩
    rintro j' c' w' hj'
    simp only [setLocal_pc_self, loc, SafeBakeryPC.readChoosing.injEq] at hj'
    obtain ⟨rfl, rfl, rfl⟩ := hj'
    refine ⟨hj, fun k hk hki => (aheadOf_setLocal_self hki rfl rfl).mpr (hlt k hk hki), ?_, ?_, ?_,
      ?_⟩
    · by_cases hkp : (⟨j, hj⟩ : Fin N) = p
      · rw [hkp, setLocal_choosingWrites_self]; simp [loc]
      · rw [setLocal_choosingWrites_of_ne hkp]
    · intro hw' heq
      by_cases hkp : (⟨j, hj⟩ : Fin N) = p
      · rw [hkp, setLocal_pc_self]; simp [writingChoosing]
      · rw [setLocal_pc_of_ne hkp]; exact hw'
    · intro hkp
      rw [hkp] at *
      simp [loc, hp, writingChoosing]
    · intro hkp hnot
      rw [setLocal_choosingWrites_of_ne hkp] at hnot
      have hwr : writingChoosing (s.pc ⟨j, hj⟩) = true := by
        by_contra hc; exact hnot ⟨by simpa using hc, rfl⟩
      rw [aheadOf_setLocal_self hkp rfl rfl, setLocal_pc_of_ne hkp]
      unfold AheadOf
      cases hpk : s.pc ⟨j, hj⟩ <;> simp_all [writingChoosing, AheadOfPC, StableTicket]
  | l2Busy p j hj c w hp _ =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    obtain ⟨hjN, hlt, -, -, -, -⟩ := hii.readChoosing j c w hp
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨by simpa [loc, HasTicket] using h1, by simpa [loc, Choosing] using h2,
      by simp [loc], by simp [loc], ?_, by simp [loc], by simp [loc], by simp [loc],
      by simp [loc]⟩
    rintro j' hj'
    simp only [setLocal_pc_self, loc, SafeBakeryPC.l2.injEq] at hj'
    subst hj'
    exact ⟨hjN.le, fun k hk hki => (aheadOf_setLocal_self hki rfl rfl).mpr (hlt k hk hki)⟩
  | l2Free p j hj c w hp hv =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    obtain ⟨hjN, hlt, hle, hcl, hown, hdirty⟩ := hii.readChoosing j c w hp
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨by simpa [loc, HasTicket] using h1, by simpa [loc, Choosing] using h2,
      by simp [loc], by simp [loc], by simp [loc], by simp [loc], ?_, by simp [loc],
      by simp [loc]⟩
    rintro j' hj'
    simp only [setLocal_pc_self, loc, SafeBakeryPC.l3.injEq] at hj'
    subst hj'
    refine ⟨hjN, fun k hk hki => (aheadOf_setLocal_self hki rfl rfl).mpr (hlt k hk hki),
      fun hki => ?_⟩
    rw [aheadOf_setLocal_self hki rfl rfl, setLocal_pc_of_ne hki]
    by_cases hclean : w = false ∧ s.choosingWrites ⟨j, hjN⟩ = c
    · exact aheadOf_or_stable_of_choosing_false (hs _) (hcl hclean.1 hclean.2)
        (hv hclean.1 hclean.2)
    · exact hdirty hki hclean
  | l3Start p j hj hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    obtain ⟨hjN, hlt, hcur⟩ := hii.l3 j hp
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨by simpa [loc, HasTicket] using h1, by simpa [loc, Choosing] using h2,
      by simp [loc], by simp [loc], by simp [loc], by simp [loc], by simp [loc], ?_,
      by simp [loc]⟩
    rintro j' c' w' hj'
    simp only [setLocal_pc_self, loc, SafeBakeryPC.readL3.injEq] at hj'
    obtain ⟨rfl, rfl, rfl⟩ := hj'
    refine ⟨hj, fun k hk hki => (aheadOf_setLocal_self hki rfl rfl).mpr (hlt k hk hki), ?_, ?_, ?_,
      ?_⟩
    · by_cases hkp : (⟨j, hj⟩ : Fin N) = p
      · rw [hkp, setLocal_numberWrites_self]; simp [loc]
      · rw [setLocal_numberWrites_of_ne hkp]
    · intro hw' heq
      by_cases hkp : (⟨j, hj⟩ : Fin N) = p
      · rw [hkp, setLocal_pc_self]; simp [writingNumber]
      · rw [setLocal_pc_of_ne hkp]; exact hw'
    · intro hkp
      rw [hkp] at *
      simp [loc, hp, writingNumber]
    · intro hkp
      have hor := hcur hkp
      rw [aheadOf_setLocal_self hkp rfl rfl, setLocal_pc_of_ne hkp, setLocal_numberWrites_of_ne hkp]
      refine ⟨hor, fun hnot => ?_⟩
      have hwr : writingNumber (s.pc ⟨j, hj⟩) = true := by
        by_contra hc; exact hnot ⟨by simpa using hc, rfl⟩
      unfold AheadOf at hor ⊢
      cases hpk : s.pc ⟨j, hj⟩ <;> simp_all [writingNumber, AheadOfPC, StableTicket]
  | l3Wait p j hj c w v hp _ _ =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    obtain ⟨hjN, hlt, -, -, -, hcur⟩ := hii.readL3 j c w hp
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨by simpa [loc, HasTicket] using h1, by simpa [loc, Choosing] using h2,
      by simp [loc], by simp [loc], by simp [loc], by simp [loc], ?_, by simp [loc],
      by simp [loc]⟩
    rintro j' hj'
    simp only [setLocal_pc_self, loc, SafeBakeryPC.l3.injEq] at hj'
    subst hj'
    refine ⟨hjN, fun k hk hki => (aheadOf_setLocal_self hki rfl rfl).mpr (hlt k hk hki),
      fun hki => ?_⟩
    rw [aheadOf_setLocal_self hki rfl rfl, setLocal_pc_of_ne hki]
    exact (hcur hki).1
  | l3Pass p j hj c w v hp hv hpass =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    obtain ⟨hjN, hlt, -, -, -, hcur⟩ := hii.readL3 j c w hp
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨by simpa [loc, HasTicket] using h1, by simpa [loc, Choosing] using h2,
      by simp [loc], by simp [loc], ?_, by simp [loc], by simp [loc], by simp [loc],
      by simp [loc]⟩
    rintro j' hj'
    simp only [setLocal_pc_self, loc, SafeBakeryPC.l2.injEq] at hj'
    subst hj'
    refine ⟨hjN, fun k hk hki => (aheadOf_setLocal_self hki rfl rfl).mpr ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact hlt k hk hki
    · have hk' : k = ⟨j, hjN⟩ := Fin.ext hk
      subst hk'
      obtain ⟨hor, hdirty⟩ := hcur hki
      by_cases hclean : w = false ∧ s.numberWrites ⟨j, hjN⟩ = c
      · rcases hor with hb | hst
        · exact hb
        · have hcr : s.pc ⟨j, hjN⟩ ≠ .crashed := by
            intro h; simp [h, StableTicket] at hst
          have hpos : 0 < s.number ⟨j, hjN⟩ := ((hs _).number_pos hcr).mpr (by
            cases hpk : s.pc ⟨j, hjN⟩ <;> simp_all [StableTicket, HasTicket])
          have hv' := hv hclean.1 hclean.2
          have hnb : ¬ Before (s.number ⟨j, hjN⟩) ⟨j, hjN⟩ (s.number p) p := by
            intro hb; exact hpass ⟨by omega, hv' ▸ hb⟩
          unfold AheadOf
          rw [stableTicket_aheadOfPC hst]
          exact before_of_not (Ne.symm hki) hnb
      · exact hdirty hclean
  | enter p hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    obtain ⟨-, hlt⟩ := hii.l2 N hp
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨by simpa [loc, HasTicket] using h1, by simpa [loc, Choosing] using h2,
      by simp [loc], by simp [loc], by simp [loc], by simp [loc], by simp [loc], by simp [loc],
      fun _ k hki => (aheadOf_setLocal_self hki rfl rfl).mpr (hlt k k.isLt hki)⟩
  | releaseStart p hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h1 := hii.number_pos (by simp [hp]); have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [loc, HasTicket, Choosing]
  | releaseEnd p hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    have h2 := hii.choosing_eq (by simp [hp])
    rw [hp] at h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [loc, HasTicket, Choosing]
  | fail p =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [loc]
  | recover p hp =>
    change SafeBakeryInv (s.setLocal p _) p
    have hii := hs p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [loc, HasTicket, Choosing]

-- The invariant holds initially.
theorem inv_init (i : Fin N) : SafeBakeryInv safeBakeryInit i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [safeBakeryInit, HasTicket, Choosing]

-- The invariant is preserved by every step.
theorem inv_step {s s' : SafeBakeryState N} {ℓ : SafeBakeryLabel N}
    (h : safeBakeryLTS.Tr s ℓ s') (hs : ∀ k, SafeBakeryInv s k) : ∀ k, SafeBakeryInv s' k := by
  obtain ⟨l, hl, rfl⟩ := h
  intro k
  by_cases hk : k = ℓ.proc
  · subst hk; exact inv_step_self hl rfl hs
  · exact inv_step_other hl hk (hs k)

-- **The invariant of the bakery algorithm over safe registers holds in every reachable
-- state.**
theorem inv_of_canReach {s : SafeBakeryState N} (h : safeBakeryLTS.CanReach safeBakeryInit s) :
    ∀ k, SafeBakeryInv s k := by
  obtain ⟨μs, hμs⟩ := h
  exact Cslib.LTS.mtrInv_of_trInv (lts := safeBakeryLTS) (p := fun s => ∀ k, SafeBakeryInv s k)
    (fun _ _ _ h hs => inv_step h hs) _ _ _ hμs inv_init

end Preservation

/-! ### Mutual exclusion -/

-- **Mutual exclusion for the bakery algorithm over safe registers** (Lamport 1974, condition 1
-- on p. 454, "At any time, at most one computer may be in its critical section", and Assertion 2).
-- In every reachable state, two processes in their critical sections are the same process: with
-- reads that overlap a write returning arbitrary values, and with failures and recoveries.
theorem safeBakery_mutualExclusion {s : SafeBakeryState N}
    (h : safeBakeryLTS.CanReach safeBakeryInit s) {i k : Fin N} (hi : s.pc i = .cs)
    (hk : s.pc k = .cs) : i = k := by
  by_contra hik
  have hinv := inv_of_canReach h
  have h1 := (hinv i).cs hi k (Ne.symm hik)
  have h2 := (hinv k).cs hk i hik
  unfold AheadOf at h1 h2
  rw [hk] at h1
  rw [hi] at h2
  exact before_asymm h1 h2

/-! ### First come, first served -/

-- Every state of a finite execution from the initial state is reachable.
theorem canReach_of_steps {states : ℕ → SafeBakeryState N} {labels : ℕ → SafeBakeryLabel N}
    {T : ℕ} (h0 : states 0 = safeBakeryInit)
    (hsteps : ∀ n < T, safeBakeryLTS.Tr (states n) (labels n) (states (n + 1))) :
    ∀ n ≤ T, safeBakeryLTS.CanReach safeBakeryInit (states n) := by
  intro n
  induction n with
  | zero => intro _; rw [h0]; exact Cslib.LTS.CanReach.refl (lts := safeBakeryLTS) _
  | succ n ih =>
    intro hn
    obtain ⟨μs, hμs⟩ := ih (by omega)
    exact ⟨μs ++ [labels n], Cslib.LTS.MTr.stepR (lts := safeBakeryLTS) hμs (hsteps n (by omega))⟩

-- A step of a waiting process that does not fail keeps its ticket and leads to its loop or its
-- critical section.
theorem SafeBakeryStep.of_waiting {s : SafeBakeryState N} {ℓ : SafeBakeryLabel N}
    {l : SafeBakeryLocal N} (h : SafeBakeryStep s ℓ l) (hw : Waiting (s.pc ℓ.proc))
    (hcr : l.pc ≠ .crashed) :
    l.number = s.number ℓ.proc ∧ l.numberWrites = s.numberWrites ℓ.proc ∧
      (Waiting l.pc ∨ l.pc = .cs) := by
  cases h <;> simp_all [SafeBakeryLabel.proc, Waiting, loc]

-- While `i` waits and `k` has been in its noncritical section since `i` finished its doorway,
-- `i` stays ahead of `k`.
theorem aheadOf_of_waiting {states : ℕ → SafeBakeryState N} {labels : ℕ → SafeBakeryLabel N}
    {T : ℕ} (hsteps : ∀ n < T, safeBakeryLTS.Tr (states n) (labels n) (states (n + 1)))
    {i k : Fin N} {t₂ t₃ : ℕ} (hik : i ≠ k) (h23 : t₂ ≤ t₃) (h3T : t₃ ≤ T)
    (hwait : ∀ t, t₂ ≤ t → t ≤ t₃ → Waiting ((states t).pc i))
    (hk : (states t₂).pc k = .ncs) : AheadOf (states t₃) i k := by
  induction t₃, h23 using Nat.le_induction with
  | base => unfold AheadOf; rw [hk]; simp [AheadOfPC]
  | succ t ht ih =>
    have hprev := ih (by omega) (fun t' h1 h2 => hwait t' h1 (by omega))
    obtain ⟨l, hl, heq⟩ := hsteps t (by omega)
    have hwt := hwait t ht (by omega)
    have hwt1 := hwait (t + 1) (by omega) le_rfl
    rw [heq] at hwt1 ⊢
    by_cases hq : (labels t).proc = k
    · have hwn : writingNumber ((states t).pc i) = false := by
        cases hpi : (states t).pc i <;> simp_all [Waiting, writingNumber]
      rw [← hq] at hprev ⊢
      exact aheadOf_step_other hl (by rw [hq]; exact hik) hwn hprev
    · by_cases hqi : (labels t).proc = i
      · rw [← hqi] at hwt hwt1 hik hprev ⊢
        rw [setLocal_pc_self] at hwt1
        have hcr : l.pc ≠ .crashed := by intro h; simp [h, Waiting] at hwt1
        obtain ⟨hn, hc, -⟩ := hl.of_waiting hwt hcr
        exact (aheadOf_setLocal_self (Ne.symm hik) hn hc).mpr hprev
      · exact (aheadOf_setLocal_of_ne (Ne.symm hqi) (Ne.symm hq)).mpr hprev

-- **First come, first served for the bakery algorithm over safe registers** (Lamport 1974,
-- p. 454: a processor "is then guaranteed to enter its critical section before any other processor
-- which later requests service"; Assertions 1 and 2). In a finite execution from the initial state,
-- let process `i` wait in its loop L2–L3 at time `t₁`, after finishing its doorway, and let process
-- `k` be in its noncritical section at a time `t₂ ≥ t₁`, so that `k` starts its next doorway later.
-- If `k` is in its critical section at a time `t₃ ≥ t₂`, then `i` has been in its critical section,
-- or has failed, at some time in `(t₁, t₃]`.
theorem safeBakery_firstComeFirstServed {states : ℕ → SafeBakeryState N}
    {labels : ℕ → SafeBakeryLabel N} {T : ℕ} (h0 : states 0 = safeBakeryInit)
    (hsteps : ∀ n < T, safeBakeryLTS.Tr (states n) (labels n) (states (n + 1)))
    {i k : Fin N} {t₁ t₂ t₃ : ℕ} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (h3T : t₃ ≤ T)
    (hwait : Waiting ((states t₁).pc i)) (hk : (states t₂).pc k = .ncs)
    (hcs : (states t₃).pc k = .cs) :
    ∃ t, t₁ < t ∧ t ≤ t₃ ∧ ((states t).pc i = .cs ∨ (states t).pc i = .crashed) := by
  by_contra hno
  push Not at hno
  -- `i` waits during the whole interval
  have hall : ∀ t, t₁ ≤ t → t ≤ t₃ → Waiting ((states t).pc i) := by
    intro t h1 h2
    induction t, h1 using Nat.le_induction with
    | base => exact hwait
    | succ t ht ih =>
      have hw := ih (by omega)
      obtain ⟨l, hl, heq⟩ := hsteps t (by omega)
      obtain ⟨hne1, hne2⟩ := hno (t + 1) (by omega) h2
      rw [heq] at hne1 hne2 ⊢
      by_cases hq : (labels t).proc = i
      · rw [← hq] at hw hne1 hne2 ⊢
        rw [setLocal_pc_self] at hne1 hne2 ⊢
        rcases (hl.of_waiting hw hne2).2.2 with h | h
        · exact h
        · exact absurd h hne1
      · rw [setLocal_pc_of_ne (Ne.symm hq)]; exact hw
  have hik : i ≠ k := by
    rintro rfl
    have := hall t₂ h12 h23
    rw [hk] at this
    exact this
  have hahead := aheadOf_of_waiting hsteps hik h23 h3T
    (fun t h1 h2 => hall t (h12.trans h1) h2) hk
  have hinv := inv_of_canReach (canReach_of_steps h0 hsteps t₃ h3T)
  have h1 := (hinv k).cs hcs i hik
  have hwi := hall t₃ (h12.trans h23) le_rfl
  have hst : StableTicket ((states t₃).pc i) := by
    cases hpi : (states t₃).pc i <;> simp_all [Waiting, StableTicket]
  unfold AheadOf at hahead h1
  rw [hcs] at hahead
  rw [stableTicket_aheadOfPC hst] at h1
  exact before_asymm hahead h1

/-! ## Starvation freedom -/

/-! ### Trying processes -/

-- The process is in its doorway: from setting `choosing[i]` to finishing resetting it.
def DoorwayPhase : SafeBakeryPC N → Prop
  | .raise | .doorway _ _ | .readNumber _ _ _ _ _ | .writeTicket _ | .afterTicket | .lower => True
  | _ => False

/-- **Trying process of the bakery algorithm over safe registers**: the process has left its
noncritical section and not yet entered its critical section, that is, it is in its doorway or
waits in its loop L2–L3.

Source: introduced here, for a processor that wants to enter its critical section of L. Lamport,
*A New Solution of Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8), 1974, 453–455,
p. 454, which is stated there for a processor that has entered its doorway and not yet its
critical section. -/
def IsTrying (pc : SafeBakeryPC N) : Prop := DoorwayPhase pc ∨ Waiting pc

-- The measure of the doorway, which decreases at every step of the doorway.
def doorwayMeasure (N : ℕ) : SafeBakeryPC N → ℕ
  | .raise => 2 * N + 4
  | .doorway U _ => 2 * U.card + 3
  | .readNumber U _ _ _ _ => 2 * U.card + 4
  | .writeTicket _ => 2
  | .afterTicket => 1
  | _ => 0

-- The measure of the position `pc` in the loop L2–L3, with the write counters of `s`: reads that
-- overlap a write count as more than any other position.
def loopMeasureOf (s : SafeBakeryState N) : SafeBakeryPC N → ℕ
  | .l2 j => 4 * (N - j) + 3
  | .readChoosing j c w =>
    if h : j < N then
      if w = false ∧ s.choosingWrites ⟨j, h⟩ = c then 4 * (N - j) + 2 else 4 * N + 8
    else 0
  | .l3 j => 4 * (N - j) + 1
  | .readL3 j c w =>
    if h : j < N then
      if w = false ∧ s.numberWrites ⟨j, h⟩ = c then 4 * (N - j) else 4 * N + 8
    else 0
  | _ => 0

-- The measure of the loop of process `p` in state `s`.
def loopMeasure (s : SafeBakeryState N) (p : Fin N) : ℕ := loopMeasureOf s (s.pc p)

-- The measure of leaving the critical section.
def releaseMeasure : SafeBakeryPC N → ℕ
  | .cs => 1
  | _ => 0

/-! ### Facts about steps -/

section Steps

variable {s : SafeBakeryState N} {ℓ : SafeBakeryLabel N} {l : SafeBakeryLocal N}

-- Only a failure leads to `crashed`.
theorem SafeBakeryStep.eq_fail_of_crashed (h : SafeBakeryStep s ℓ l) (hl : l.pc = .crashed) :
    ℓ = .fail ℓ.proc := by
  cases h <;> simp_all [SafeBakeryLabel.proc]

-- A request leaves the noncritical section; other steps of a process in its noncritical section
-- are failures.
theorem SafeBakeryStep.of_ncs (h : SafeBakeryStep s ℓ l) (hp : s.pc ℓ.proc = .ncs)
    (hf : ℓ ≠ .fail ℓ.proc) : ℓ = .request ℓ.proc ∧ l.pc = .raise := by
  cases h <;> simp_all [SafeBakeryLabel.proc]

-- A step of a trying process that does not fail keeps it trying or enters its critical section.
theorem SafeBakeryStep.of_trying (h : SafeBakeryStep s ℓ l) (hp : IsTrying (s.pc ℓ.proc))
    (hf : ℓ ≠ .fail ℓ.proc) : IsTrying l.pc ∨ l.pc = .cs := by
  cases h <;> simp_all [SafeBakeryLabel.proc, IsTrying, DoorwayPhase, Waiting]

-- A step between two waiting states changes nothing but the program counter.
theorem SafeBakeryStep.loc_of_waiting (h : SafeBakeryStep s ℓ l) (hp : Waiting (s.pc ℓ.proc))
    (hl : Waiting l.pc) :
    l.choosing = s.choosing ℓ.proc ∧ l.number = s.number ℓ.proc ∧
      l.choosingWrites = s.choosingWrites ℓ.proc ∧ l.numberWrites = s.numberWrites ℓ.proc := by
  cases h <;> simp_all [SafeBakeryLabel.proc, loc, Waiting]

-- A step of a process in its doorway that does not fail keeps it in its doorway with a smaller
-- measure, or lets it wait.
theorem SafeBakeryStep.of_doorway (h : SafeBakeryStep s ℓ l) (hp : DoorwayPhase (s.pc ℓ.proc))
    (hf : ℓ ≠ .fail ℓ.proc) :
    Waiting l.pc ∨
      (DoorwayPhase l.pc ∧ doorwayMeasure N l.pc < doorwayMeasure N (s.pc ℓ.proc)) := by
  cases h with
  | readStart p U m r hpc hr =>
    right
    simp only [SafeBakeryLabel.proc, hpc, doorwayMeasure, DoorwayPhase, true_and]
    have := Finset.card_erase_of_mem hr
    have : 0 < U.card := Finset.card_pos.mpr ⟨r, hr⟩
    omega
  | raiseEnd p hpc =>
    simp [SafeBakeryLabel.proc, hpc, doorwayMeasure, DoorwayPhase]
  | _ => simp_all [SafeBakeryLabel.proc, doorwayMeasure, DoorwayPhase, Waiting]

end Steps

/-! ### Enabledness -/

-- **A process outside its noncritical section can always take a step**, in every reachable
-- state: busy-waiting reads are steps.
theorem enabled_of_ne_ncs {s : SafeBakeryState N}
    (hs : safeBakeryLTS.CanReach safeBakeryInit s) {k : Fin N} (hk : s.pc k ≠ .ncs) :
    safeBakeryLTS.ActionClassEnabled {ℓ | ℓ = .step k} s := by
  have hinv := (inv_of_canReach hs) k
  have hstep : ∀ l, SafeBakeryStep s (.step k) l →
      safeBakeryLTS.ActionClassEnabled {ℓ | ℓ = .step k} s :=
    fun l hl => ⟨.step k, rfl, _, l, hl, rfl⟩
  cases hpc : s.pc k with
  | ncs => exact absurd hpc hk
  | raise => exact hstep _ (.raiseEnd k hpc)
  | doorway U m =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · exact hstep _ (.ticketStart k m hpc)
    · exact hstep _ (.readStart k U m r hpc hr)
  | readNumber U m r c w => exact hstep _ (.readEnd k U m r c w (s.number r) hpc fun _ _ => rfl)
  | writeTicket n => exact hstep _ (.ticketEnd k n hpc)
  | afterTicket => exact hstep _ (.lowerStart k hpc)
  | lower => exact hstep _ (.lowerEnd k hpc)
  | l2 j =>
    obtain ⟨hjN, -⟩ := hinv.l2 j hpc
    rcases Nat.lt_or_eq_of_le hjN with hj | rfl
    · exact hstep _ (.l2Start k j hj hpc)
    · exact hstep _ (.enter k hpc)
  | readChoosing j c w =>
    obtain ⟨hj, -⟩ := hinv.readChoosing j c w hpc
    by_cases hb : s.choosing ⟨j, hj⟩ = true
    · exact hstep _ (.l2Busy k j hj c w hpc fun _ _ => hb)
    · exact hstep _ (.l2Free k j hj c w hpc fun _ _ => by simpa using hb)
  | l3 j =>
    obtain ⟨hj, -⟩ := hinv.l3 j hpc
    exact hstep _ (.l3Start k j hj hpc)
  | readL3 j c w =>
    obtain ⟨hj, -⟩ := hinv.readL3 j c w hpc
    by_cases hw : s.number ⟨j, hj⟩ ≠ 0 ∧ Before (s.number ⟨j, hj⟩) ⟨j, hj⟩ (s.number k) k
    · exact hstep _ (.l3Wait k j hj c w _ hpc (fun _ _ => rfl) hw)
    · exact hstep _ (.l3Pass k j hj c w _ hpc (fun _ _ => rfl) hw)
  | cs => exact hstep _ (.releaseStart k hpc)
  | release => exact hstep _ (.releaseEnd k hpc)
  | crashed => exact hstep _ (.recover k hpc)

/-! ### Infinite executions -/

section Execution

variable {states : ωSequence (SafeBakeryState N)} {labels : ωSequence (SafeBakeryLabel N)}

-- Every state of an infinite execution from the initial state is reachable.
theorem canReach_of_execution (hex : safeBakeryLTS.OmegaExecution states labels)
    (h0 : states 0 = safeBakeryInit) (n : ℕ) :
    safeBakeryLTS.CanReach safeBakeryInit (states n) :=
  canReach_of_steps (labels := fun n => labels n) (T := n) h0 (fun m _ => hex m) n le_rfl

-- The local part of a process changes only by its own steps.
theorem loc_succ_of_ne (hex : safeBakeryLTS.OmegaExecution states labels) {n : ℕ} {k : Fin N}
    (hk : (labels n).proc ≠ k) : (states (n + 1)).loc k = (states n).loc k := by
  obtain ⟨l, -, heq⟩ := hex n
  rw [heq]
  simp only [loc, setLocal_pc_of_ne (Ne.symm hk), setLocal_choosing_of_ne (Ne.symm hk),
    setLocal_number_of_ne (Ne.symm hk), setLocal_choosingWrites_of_ne (Ne.symm hk),
    setLocal_numberWrites_of_ne (Ne.symm hk)]

theorem pc_succ_of_ne (hex : safeBakeryLTS.OmegaExecution states labels) {n : ℕ} {k : Fin N}
    (hk : (labels n).proc ≠ k) : (states (n + 1)).pc k = (states n).pc k :=
  congrArg SafeBakeryLocal.pc (loc_succ_of_ne hex hk)

-- The step of process `k` at time `n`, if it is the one taking it.
theorem step_succ_of_eq (hex : safeBakeryLTS.OmegaExecution states labels) {n : ℕ} {k : Fin N}
    (hk : (labels n).proc = k) :
    ∃ l, SafeBakeryStep (states n) (labels n) l ∧ (states (n + 1)).loc k = l := by
  obtain ⟨l, hl, heq⟩ := hex n
  refine ⟨l, hl, ?_⟩
  rw [heq, ← hk]
  simp [loc]

-- Progress of process `k` towards `Q` by a variant, under weak fairness for its steps.
theorem exists_of_variant_proc (hex : safeBakeryLTS.OmegaExecution states labels)
    (h0 : states 0 = safeBakeryInit) {k : Fin N} (hfair : hex.WeaklyFair {ℓ | ℓ = .step k})
    {P Q : ℕ → Prop} {μ : ℕ → ℕ} {t : ℕ} (hP : P t)
    (hncs : ∀ n ≥ t, P n → (states n).pc k ≠ .ncs)
    (hstep : ∀ n ≥ t, P n → Q (n + 1) ∨
      (P (n + 1) ∧ μ (n + 1) ≤ μ n ∧ (labels n = .step k → μ (n + 1) < μ n))) :
    ∃ n ≥ t, Q n :=
  hfair.exists_of_variant hP
    (fun n hn hPn => enabled_of_ne_ncs (canReach_of_execution hex h0 n) (hncs n hn hPn)) hstep

-- A process in its doorway that does not fail eventually waits.
theorem exists_waiting_of_doorway (hex : safeBakeryLTS.OmegaExecution states labels)
    (h0 : states 0 = safeBakeryInit) {k : Fin N} (hfair : hex.WeaklyFair {ℓ | ℓ = .step k})
    {t : ℕ} (hd : DoorwayPhase ((states t).pc k)) (hnf : ∀ n ≥ t, labels n ≠ .fail k) :
    ∃ n ≥ t, Waiting ((states n).pc k) := by
  refine exists_of_variant_proc hex h0 hfair (P := fun n => DoorwayPhase ((states n).pc k))
    (μ := fun n => doorwayMeasure N ((states n).pc k)) hd ?_ ?_
  · intro n _ hP hc; rw [hc] at hP; exact hP
  · intro n hn hP
    by_cases hq : (labels n).proc = k
    · obtain ⟨l, hl, hloc⟩ := step_succ_of_eq hex hq
      have hpc : (states (n + 1)).pc k = l.pc := congrArg SafeBakeryLocal.pc hloc
      rw [← hq] at hP
      have hf : labels n ≠ .fail (labels n).proc := by rw [hq]; exact hnf n hn
      rcases hl.of_doorway hP hf with hw | ⟨hd', hlt⟩
      · left; rw [hpc]; exact hw
      · right; rw [hpc]; rw [hq] at hlt; exact ⟨hd', hlt.le, fun _ => hlt⟩
    · rw [pc_succ_of_ne hex hq]
      refine Or.inr ⟨hP, le_rfl, fun hl => absurd (by rw [hl]; rfl) hq⟩

-- A process in its critical section or releasing it that does not fail eventually returns to its
-- noncritical section.
theorem exists_ncs_of_cs (hex : safeBakeryLTS.OmegaExecution states labels)
    (h0 : states 0 = safeBakeryInit) {k : Fin N} (hfair : hex.WeaklyFair {ℓ | ℓ = .step k})
    {t : ℕ} (hc : (states t).pc k = .cs ∨ (states t).pc k = .release)
    (hnf : ∀ n ≥ t, labels n ≠ .fail k) : ∃ n ≥ t, (states n).pc k = .ncs := by
  refine exists_of_variant_proc hex h0 hfair
    (P := fun n => (states n).pc k = .cs ∨ (states n).pc k = .release)
    (μ := fun n => releaseMeasure ((states n).pc k)) hc ?_ ?_
  · intro n _ hP hc'; rcases hP with h | h <;> simp [h] at hc'
  · intro n hn hP
    by_cases hq : (labels n).proc = k
    · obtain ⟨l, hl, hloc⟩ := step_succ_of_eq hex hq
      have hpc : (states (n + 1)).pc k = l.pc := congrArg SafeBakeryLocal.pc hloc
      have hf : labels n ≠ .fail (labels n).proc := by rw [hq]; exact hnf n hn
      rw [hpc]
      rw [← hq] at hP ⊢
      generalize labels n = ℓ at hl hf hP ⊢
      cases hl <;> simp_all [SafeBakeryLabel.proc, loc, releaseMeasure]
    · rw [pc_succ_of_ne hex hq]
      refine Or.inr ⟨hP, le_rfl, fun hl => absurd (by rw [hl]; rfl) hq⟩

-- A crashed process that does not fail again eventually returns to its noncritical section.
theorem exists_ncs_of_crashed (hex : safeBakeryLTS.OmegaExecution states labels)
    (h0 : states 0 = safeBakeryInit) {k : Fin N} (hfair : hex.WeaklyFair {ℓ | ℓ = .step k})
    {t : ℕ} (hc : (states t).pc k = .crashed) (hnf : ∀ n ≥ t, labels n ≠ .fail k) :
    ∃ n ≥ t, (states n).pc k = .ncs := by
  refine exists_of_variant_proc hex h0 hfair (P := fun n => (states n).pc k = .crashed)
    (μ := fun _ => 1) hc ?_ ?_
  · intro n _ hP hc'; rw [hP] at hc'; exact absurd hc' (by simp)
  · intro n hn hP
    by_cases hq : (labels n).proc = k
    · obtain ⟨l, hl, hloc⟩ := step_succ_of_eq hex hq
      have hpc : (states (n + 1)).pc k = l.pc := congrArg SafeBakeryLocal.pc hloc
      have hf : labels n ≠ .fail (labels n).proc := by rw [hq]; exact hnf n hn
      left
      rw [hpc]
      rw [← hq] at hP
      generalize labels n = ℓ at hl hf hP
      cases hl <;> simp_all [SafeBakeryLabel.proc, loc]
    · rw [pc_succ_of_ne hex hq]
      exact Or.inr ⟨hP, le_rfl, fun hl => absurd (by rw [hl]; rfl) hq⟩


-- A waiting process that neither fails nor enters its critical section waits forever.
theorem waiting_forever (hex : safeBakeryLTS.OmegaExecution states labels) {k : Fin N} {t : ℕ}
    (hw : Waiting ((states t).pc k)) (hnf : ∀ n ≥ t, labels n ≠ .fail k)
    (hnocs : ∀ n ≥ t, (states n).pc k ≠ .cs) : ∀ n ≥ t, Waiting ((states n).pc k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hw
  | succ n hn ih =>
    by_cases hq : (labels n).proc = k
    · obtain ⟨l, hl, hloc⟩ := step_succ_of_eq hex hq
      have hpc : (states (n + 1)).pc k = l.pc := congrArg SafeBakeryLocal.pc hloc
      rw [← hq] at ih
      have hcr : l.pc ≠ .crashed := by
        intro hc
        have := hl.eq_fail_of_crashed hc
        rw [hq] at this
        exact hnf n hn this
      rcases (hl.of_waiting ih hcr).2.2 with h | h
      · rw [hpc]; exact h
      · exact absurd (hpc.trans h) (hnocs (n + 1) (by omega))
    · rw [pc_succ_of_ne hex hq]; exact ih

-- A trying process that neither fails nor enters its critical section keeps trying.
theorem trying_forever (hex : safeBakeryLTS.OmegaExecution states labels) {k : Fin N} {t : ℕ}
    (hw : IsTrying ((states t).pc k)) (hnf : ∀ n ≥ t, labels n ≠ .fail k)
    (hnocs : ∀ n ≥ t, (states n).pc k ≠ .cs) : ∀ n ≥ t, IsTrying ((states n).pc k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hw
  | succ n hn ih =>
    by_cases hq : (labels n).proc = k
    · obtain ⟨l, hl, hloc⟩ := step_succ_of_eq hex hq
      have hpc : (states (n + 1)).pc k = l.pc := congrArg SafeBakeryLocal.pc hloc
      rw [← hq] at ih
      have hf : labels n ≠ .fail (labels n).proc := by rw [hq]; exact hnf n hn
      rcases hl.of_trying ih hf with h | h
      · rw [hpc]; exact h
      · exact absurd (hpc.trans h) (hnocs (n + 1) (by omega))
    · rw [pc_succ_of_ne hex hq]; exact ih

-- A process in its noncritical section or trying, that neither fails nor enters its critical
-- section, stays so.
theorem ncs_or_trying_forever (hex : safeBakeryLTS.OmegaExecution states labels) {k : Fin N}
    {t : ℕ} (hw : (states t).pc k = .ncs ∨ IsTrying ((states t).pc k))
    (hnf : ∀ n ≥ t, labels n ≠ .fail k) (hnocs : ∀ n ≥ t, (states n).pc k ≠ .cs) :
    ∀ n ≥ t, (states n).pc k = .ncs ∨ IsTrying ((states n).pc k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hw
  | succ n hn ih =>
    by_cases hq : (labels n).proc = k
    · obtain ⟨l, hl, hloc⟩ := step_succ_of_eq hex hq
      have hpc : (states (n + 1)).pc k = l.pc := congrArg SafeBakeryLocal.pc hloc
      rw [← hq] at ih
      have hf : labels n ≠ .fail (labels n).proc := by rw [hq]; exact hnf n hn
      rcases ih with h | h
      · right; rw [hpc, (hl.of_ncs h hf).2]; simp [IsTrying, DoorwayPhase]
      · rcases hl.of_trying h hf with h' | h'
        · right; rw [hpc]; exact h'
        · exact absurd (hpc.trans h') (hnocs (n + 1) (by omega))
    · rw [pc_succ_of_ne hex hq]; exact ih

-- A trying process that neither fails nor enters its critical section eventually waits forever.
theorem eventually_waiting (hex : safeBakeryLTS.OmegaExecution states labels)
    (h0 : states 0 = safeBakeryInit) {k : Fin N} (hfair : hex.WeaklyFair {ℓ | ℓ = .step k})
    {t : ℕ} (hw : IsTrying ((states t).pc k)) (hnf : ∀ n ≥ t, labels n ≠ .fail k)
    (hnocs : ∀ n ≥ t, (states n).pc k ≠ .cs) :
    ∃ t' ≥ t, ∀ n ≥ t', Waiting ((states n).pc k) := by
  rcases hw with hd | hw
  · obtain ⟨t', ht', hw'⟩ := exists_waiting_of_doorway hex h0 hfair hd hnf
    exact ⟨t', ht', waiting_forever hex hw' (fun n hn => hnf n (by omega))
      (fun n hn => hnocs n (by omega))⟩
  · exact ⟨t, le_rfl, waiting_forever hex hw hnf hnocs⟩

-- The loop measure depends only on the write counters.
theorem loopMeasureOf_congr {s s' : SafeBakeryState N} (pc : SafeBakeryPC N)
    (hcw : ∀ k, s'.choosingWrites k = s.choosingWrites k)
    (hnw : ∀ k, s'.numberWrites k = s.numberWrites k) :
    loopMeasureOf s' pc = loopMeasureOf s pc := by
  cases pc <;> simp [loopMeasureOf, hcw, hnw]

-- A step of a waiting process that does not fail starts no write.
theorem SafeBakeryStep.writes_of_waiting {s : SafeBakeryState N} {ℓ : SafeBakeryLabel N}
    {l : SafeBakeryLocal N} (h : SafeBakeryStep s ℓ l) (hw : Waiting (s.pc ℓ.proc))
    (hf : ℓ ≠ .fail ℓ.proc) :
    l.choosingWrites = s.choosingWrites ℓ.proc ∧ l.numberWrites = s.numberWrites ℓ.proc := by
  cases h <;> simp_all [SafeBakeryLabel.proc, loc, Waiting]

-- Once no register is being written, every `choosing` entry is `0`, and no ticket comes before
-- that of `p`, every step of `p` in its loop decreases its loop measure or enters its critical
-- section.
theorem loop_step {s : SafeBakeryState N} {ℓ : SafeBakeryLabel N} {l : SafeBakeryLocal N}
    (h : SafeBakeryStep s ℓ l) (hw : Waiting (s.pc ℓ.proc)) (hf : ℓ ≠ .fail ℓ.proc)
    (hquiet : ∀ k, writingChoosing (s.pc k) = false ∧ writingNumber (s.pc k) = false ∧
      s.choosing k = false)
    (hfirst : ∀ j : Fin N, s.number j ≠ 0 → ¬ Before (s.number j) j (s.number ℓ.proc) ℓ.proc) :
    l.pc = .cs ∨ loopMeasureOf s l.pc < loopMeasureOf s (s.pc ℓ.proc) := by
  cases h with
  | l2Start p j hj hpc =>
    right
    simp only [SafeBakeryLabel.proc, hpc, loopMeasureOf, hj, ↓reduceDIte,
      (hquiet ⟨j, hj⟩).1, true_and, ↓reduceIte]
    omega
  | enter p hpc => left; simp
  | l2Busy p j hj c w hpc hv =>
    right
    have hdirty : ¬ (w = false ∧ s.choosingWrites ⟨j, hj⟩ = c) := by
      rintro ⟨h1, h2⟩
      have := hv h1 h2
      rw [(hquiet ⟨j, hj⟩).2.2] at this
      exact absurd this (by simp)
    simp only [SafeBakeryLabel.proc, hpc, loopMeasureOf, hj, ↓reduceDIte, hdirty, ↓reduceIte]
    omega
  | l2Free p j hj c w hpc hv =>
    right
    simp only [SafeBakeryLabel.proc, hpc, loopMeasureOf, hj, ↓reduceDIte]
    split_ifs <;> omega
  | l3Start p j hj hpc =>
    right
    simp only [SafeBakeryLabel.proc, hpc, loopMeasureOf, hj, ↓reduceDIte,
      (hquiet ⟨j, hj⟩).2.1, true_and, ↓reduceIte]
    omega
  | l3Wait p j hj c w v hpc hv hcond =>
    right
    have hdirty : ¬ (w = false ∧ s.numberWrites ⟨j, hj⟩ = c) := by
      rintro ⟨h1, h2⟩
      have := hv h1 h2
      subst this
      exact hfirst ⟨j, hj⟩ hcond.1 hcond.2
    simp only [SafeBakeryLabel.proc, hpc, loopMeasureOf, hj, ↓reduceDIte, hdirty, ↓reduceIte]
    omega
  | l3Pass p j hj c w v hpc hv hcond =>
    right
    simp only [SafeBakeryLabel.proc, hpc, loopMeasureOf, hj, ↓reduceDIte]
    split_ifs <;> omega
  | _ => simp_all [SafeBakeryLabel.proc, Waiting]

end Execution

/-! ### Starvation freedom -/

-- A process in its noncritical section or waiting writes no register and is not choosing.
theorem quiet_of_ncs_or_waiting {pc : SafeBakeryPC N} (hpc : pc = .ncs ∨ Waiting pc) :
    writingChoosing pc = false ∧ writingNumber pc = false ∧ ¬ Choosing pc ∧ pc ≠ .crashed := by
  rcases hpc with rfl | hpc
  · simp [writingChoosing, writingNumber, Choosing]
  · cases pc <;> simp_all [Waiting, writingChoosing, writingNumber, Choosing]

theorem before_iff_toLex {n m : ℕ} {i k : Fin N} :
    Before n i m k ↔ toLex (n, i) < toLex (m, k) := by
  rw [Prod.Lex.toLex_lt_toLex]
  rfl

-- **Starvation freedom for the bakery algorithm over safe registers** (Lamport 1974,
-- Assertion 3 and the paragraph after it). In an infinite execution from the initial state that is
-- weakly fair for the steps of each process other than leaving its noncritical section and failing,
-- and that has finitely many failures, every process that is trying at some time and does not fail
-- afterwards is in its critical section at some later time.
theorem safeBakery_starvationFree {states : ωSequence (SafeBakeryState N)}
    {labels : ωSequence (SafeBakeryLabel N)} (hex : safeBakeryLTS.OmegaExecution states labels)
    (h0 : states 0 = safeBakeryInit) (hfair : ∀ k, hex.WeaklyFair {ℓ | ℓ = .step k})
    (hfin : {n | ∃ k, labels n = .fail k}.Finite) {i : Fin N} {t : ℕ}
    (htry : IsTrying ((states t).pc i)) (hnf : ∀ n ≥ t, labels n ≠ .fail i) :
    ∃ n ≥ t, (states n).pc i = .cs := by
  classical
  -- the last failure
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, ∀ n ≥ T₀, ∀ k, labels n ≠ .fail k := by
    obtain ⟨B, hB⟩ := hfin.bddAbove
    exact ⟨B + 1, fun n hn k hk => by have := hB ⟨k, hk⟩; omega⟩
  by_contra hno
  push Not at hno
  -- `i` waits forever
  obtain ⟨t₁, ht₁, hwi⟩ := eventually_waiting hex h0 (hfair i) htry hnf hno
  -- every process eventually stays in its noncritical section or waits forever
  have hstable : ∀ k, ∃ tk, (∀ n ≥ tk, (states n).pc k = .ncs) ∨
      (∀ n ≥ tk, Waiting ((states n).pc k)) := by
    intro k
    by_cases hki : k = i
    · subst hki; exact ⟨t₁, Or.inr hwi⟩
    have hnfk : ∀ n ≥ max t₁ T₀, labels n ≠ .fail k := fun n hn => hT₀ n (by omega) k
    by_cases hA : ∃ t₂ ≥ max t₁ T₀, (states t₂).pc k = .ncs
    · obtain ⟨t₂, ht₂, hk2⟩ := hA
      -- first come, first served keeps `k` out of its critical section
      have hnocs : ∀ n ≥ t₂, (states n).pc k ≠ .cs := by
        intro n hn hcs
        obtain ⟨t'', h1, h2, h3⟩ := safeBakery_firstComeFirstServed
          (states := fun n => states n) (labels := fun n => labels n) (T := n) h0
          (fun m _ => hex m) (i := i) (k := k) (t₁ := t₁) (t₂ := t₂) (t₃ := n) (by omega) hn
          le_rfl (hwi t₁ le_rfl) hk2 hcs
        have := hwi t'' (by omega)
        rcases h3 with h | h <;> simp [h, Waiting] at this
      by_cases hB : ∀ n ≥ t₂, (states n).pc k = .ncs
      · exact ⟨t₂, Or.inl hB⟩
      · push Not at hB
        obtain ⟨n₀, hn₀, hne⟩ := hB
        have hnt := ncs_or_trying_forever hex (Or.inl hk2) (fun n hn => hnfk n (by omega))
          hnocs n₀ hn₀
        obtain ⟨t₃, -, hw⟩ := eventually_waiting hex h0 (hfair k) (hnt.resolve_left hne)
          (fun n hn => hnfk n (by omega)) (fun n hn => hnocs n (by omega))
        exact ⟨t₃, Or.inr hw⟩
    · push Not at hA
      -- `k` never returns to its noncritical section, so never enters its critical section
      have hnocs : ∀ n ≥ max t₁ T₀, (states n).pc k ≠ .cs := by
        intro n hn hcs
        obtain ⟨m, hm, hmn⟩ := exists_ncs_of_cs hex h0 (hfair k) (Or.inl hcs)
          (fun m hm => hnfk m (by omega))
        exact hA m (by omega) hmn
      have htr : IsTrying ((states (max t₁ T₀)).pc k) := by
        cases hpc : (states (max t₁ T₀)).pc k with
        | ncs => exact absurd hpc (hA _ le_rfl)
        | cs => exact absurd hpc (hnocs _ le_rfl)
        | release =>
          obtain ⟨m, hm, hmn⟩ := exists_ncs_of_cs hex h0 (hfair k) (Or.inr hpc)
            (fun m hm => hnfk m (by omega))
          exact absurd hmn (hA m (by omega))
        | crashed =>
          obtain ⟨m, hm, hmn⟩ := exists_ncs_of_crashed hex h0 (hfair k) hpc
            (fun m hm => hnfk m (by omega))
          exact absurd hmn (hA m (by omega))
        | _ => simp [IsTrying, DoorwayPhase, Waiting]
      obtain ⟨t₃, -, hw⟩ := eventually_waiting hex h0 (hfair k) htr hnfk hnocs
      exact ⟨t₃, Or.inr hw⟩
  choose tk htk using hstable
  set t₃ := max (max t₁ T₀) (Finset.univ.sup tk) with ht₃
  have htk3 : ∀ k, tk k ≤ t₃ := fun k =>
    le_max_of_le_right (Finset.le_sup (f := tk) (Finset.mem_univ k))
  have hstable3 : ∀ k, (∀ n ≥ t₃, (states n).pc k = .ncs) ∨
      (∀ n ≥ t₃, Waiting ((states n).pc k)) := by
    intro k
    rcases htk k with h | h
    · exact Or.inl fun n hn => h n (le_trans (htk3 k) hn)
    · exact Or.inr fun n hn => h n (le_trans (htk3 k) hn)
  -- after `t₃`, steps change only program counters
  have hloc : ∀ n ≥ t₃, ∀ k, (states (n + 1)).choosing k = (states n).choosing k ∧
      (states (n + 1)).number k = (states n).number k ∧
      (states (n + 1)).choosingWrites k = (states n).choosingWrites k ∧
      (states (n + 1)).numberWrites k = (states n).numberWrites k := by
    intro n hn k
    by_cases hq : (labels n).proc = k
    · obtain ⟨l, hl, hl'⟩ := step_succ_of_eq hex hq
      have hpc : (states (n + 1)).pc k = l.pc := congrArg SafeBakeryLocal.pc hl'
      have hf : labels n ≠ .fail (labels n).proc := by rw [hq]; exact hT₀ n (by omega) k
      rcases hstable3 k with hn' | hw
      · exfalso
        have h1 := hn' n hn
        have h2 := hn' (n + 1) (by omega)
        rw [← hq] at h1
        rw [hpc, (hl.of_ncs h1 hf).2] at h2
        exact absurd h2 (by simp)
      · have hw1 := hw n hn
        have hw2 := hw (n + 1) (by omega)
        rw [hpc] at hw2
        rw [← hq] at hw1
        obtain ⟨e1, e2, e3, e4⟩ := hl.loc_of_waiting hw1 hw2
        rw [hq] at e1 e2 e3 e4
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← e1]; exact congrArg SafeBakeryLocal.choosing hl'
        · rw [← e2]; exact congrArg SafeBakeryLocal.number hl'
        · rw [← e3]; exact congrArg SafeBakeryLocal.choosingWrites hl'
        · rw [← e4]; exact congrArg SafeBakeryLocal.numberWrites hl'
    · have := loc_succ_of_ne hex hq
      exact ⟨congrArg SafeBakeryLocal.choosing this, congrArg SafeBakeryLocal.number this,
        congrArg SafeBakeryLocal.choosingWrites this, congrArg SafeBakeryLocal.numberWrites this⟩
  -- so tickets keep their values at `t₃`
  have hnum : ∀ n ≥ t₃, ∀ k, (states n).number k = (states t₃).number k := by
    intro n hn k
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(hloc n hn k).2.1, ih]
  -- no register is being written, and every `choosing` entry is `0`
  have hinv : ∀ n, ∀ k, SafeBakeryInv (states n) k :=
    fun n => inv_of_canReach (canReach_of_execution hex h0 n)
  have hquiet : ∀ n ≥ t₃, ∀ k, writingChoosing ((states n).pc k) = false ∧
      writingNumber ((states n).pc k) = false ∧ (states n).choosing k = false := by
    intro n hn k
    have hk : (states n).pc k = .ncs ∨ Waiting ((states n).pc k) := by
      rcases hstable3 k with h | h
      · exact Or.inl (h n hn)
      · exact Or.inr (h n hn)
    obtain ⟨a, b, c, d⟩ := quiet_of_ncs_or_waiting hk
    have hch := (hinv n k).choosing_eq d
    refine ⟨a, b, ?_⟩
    by_contra hc
    exact c (hch.mp (by simpa using hc))
  -- the waiting process with the least (ticket, name) pair
  let W := Finset.univ.filter (fun k => ∀ n ≥ t₃, Waiting ((states n).pc k))
  have hiW : i ∈ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun n hn => hwi n (by omega)
  obtain ⟨p, hpW, hpmin⟩ :=
    W.exists_min_image (fun k => toLex ((states t₃).number k, k)) ⟨i, hiW⟩
  have hpw : ∀ n ≥ t₃, Waiting ((states n).pc p) := by
    simpa [W] using hpW
  -- `p` passes every check of its loop
  have hfirst : ∀ n ≥ t₃, ∀ j : Fin N, (states n).number j ≠ 0 →
      ¬ Before ((states n).number j) j ((states n).number p) p := by
    intro n hn j hj hb
    rcases hstable3 j with h | h
    · have := (hinv n j).number_pos (by rw [h n hn]; simp)
      rw [h n hn] at this
      simp [HasTicket] at this
      omega
    · have hjW : j ∈ W := by simpa [W] using h
      rw [hnum n hn, hnum n hn] at hb
      by_cases hjp : j = p
      · subst hjp; unfold Before at hb; omega
      · have hle := hpmin j hjW
        have hlt : toLex ((states t₃).number p, p) < toLex ((states t₃).number j, j) := by
          refine lt_of_le_of_ne hle ?_
          intro heq
          exact hjp (congrArg Prod.snd (toLex.injective heq)).symm
        exact before_asymm (before_iff_toLex.mpr hlt) hb
  have hstep : ∀ n ≥ t₃, t₃ ≤ n ∧ Waiting ((states n).pc p) →
      (states (n + 1)).pc p = .cs ∨
        ((t₃ ≤ n + 1 ∧ Waiting ((states (n + 1)).pc p)) ∧
          loopMeasure (states (n + 1)) p ≤ loopMeasure (states n) p ∧
          (labels n = .step p → loopMeasure (states (n + 1)) p < loopMeasure (states n) p)) := by
    intro n hn' hP
    obtain ⟨hn, hw⟩ := hP
    have hcw : ∀ k, (states (n + 1)).choosingWrites k = (states n).choosingWrites k :=
      fun k => (hloc n hn k).2.2.1
    have hnw : ∀ k, (states (n + 1)).numberWrites k = (states n).numberWrites k :=
      fun k => (hloc n hn k).2.2.2
    by_cases hq : (labels n).proc = p
    · obtain ⟨l, hl, heq⟩ := hex n
      have hf : labels n ≠ .fail (labels n).proc := by rw [hq]; exact hT₀ n (by omega) p
      rw [← hq] at hw
      have hfirst' := hfirst n hn
      rw [← hq] at hfirst'
      obtain ⟨e1, e2⟩ := hl.writes_of_waiting hw hf
      have hcw' : ∀ k, ((states n).setLocal (labels n).proc l).choosingWrites k =
          (states n).choosingWrites k := by
        intro k
        by_cases hkp : k = (labels n).proc
        · subst hkp; rw [setLocal_choosingWrites_self, e1]
        · rw [setLocal_choosingWrites_of_ne hkp]
      have hnw' : ∀ k, ((states n).setLocal (labels n).proc l).numberWrites k =
          (states n).numberWrites k := by
        intro k
        by_cases hkp : k = (labels n).proc
        · subst hkp; rw [setLocal_numberWrites_self, e2]
        · rw [setLocal_numberWrites_of_ne hkp]
      have hμ : loopMeasure (states (n + 1)) p = loopMeasureOf (states n) l.pc := by
        unfold loopMeasure
        rw [heq, ← hq, setLocal_pc_self]
        exact loopMeasureOf_congr _ hcw' hnw'
      rcases loop_step hl hw hf (hquiet n hn) hfirst' with hc | hlt
      · left
        show (states (n + 1)).pc p = .cs
        rw [heq, ← hq, setLocal_pc_self]
        exact hc
      · right
        have hlt' : loopMeasure (states (n + 1)) p < loopMeasure (states n) p := by
          rw [hμ]; unfold loopMeasure; rw [← hq]; exact hlt
        exact ⟨⟨by omega, hpw (n + 1) (by omega)⟩, hlt'.le, fun _ => hlt'⟩
    · have hpc := pc_succ_of_ne hex hq
      refine Or.inr ⟨⟨by omega, hpc ▸ hw⟩, ?_, ?_⟩
      · show loopMeasure (states (n + 1)) p ≤ loopMeasure (states n) p
        unfold loopMeasure
        rw [hpc]
        exact le_of_eq (loopMeasureOf_congr _ hcw hnw)
      · intro hl
        exact absurd (by rw [hl]; rfl) hq
  obtain ⟨n, hn, hcs⟩ := exists_of_variant_proc hex h0 (hfair p)
    (P := fun n => t₃ ≤ n ∧ Waiting ((states n).pc p))
    (Q := fun n => (states n).pc p = .cs)
    (μ := fun n => loopMeasure (states n) p) (t := t₃) ⟨le_rfl, hpw t₃ le_rfl⟩
    (fun n _ hP hc => by have := hP.2; rw [hc] at this; exact this) hstep
  have := hpw n hn
  rw [hcs] at this
  exact this

end Cslib.Algorithms.Concurrency.SafeBakery
