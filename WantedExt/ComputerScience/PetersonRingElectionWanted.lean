/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.ChangRoberts
public import Mathlib.Data.Nat.Log

/-!
# Peterson's ring election (wanted)

Peterson's basic unidirectional algorithm elects the process with the largest value on an
asynchronous ring. It is modelled here in the style of `ChangRoberts`: a FIFO channel into each
process, and one labelled transition for each delivery. Its correctness, its termination, and its
phase, message and delivery bounds are stated as wanted.
-/

@[expose] public section

namespace Cslib.Distributed.PetersonElection

open ChangRoberts (succ pred)

/-- **Modes of a process in Peterson's ring election.** A process in mode `waitFirst tid` waits
for the first value of a phase and stores its temporary value `tid`. A process in mode
`waitSecond tid ntid` waits for the second value and stores both `tid` and the first value
received, `ntid`. The other two modes are `relay` and `elected`.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring. There a process that receives its own initial value considers itself elected, and
how the election ends is left to the standard assumptions of Chang and Roberts; that an elected
process stops is introduced here. -/
inductive Mode where
  | waitFirst (tid : ℕ)
  | waitSecond (tid ntid : ℕ)
  | relay
  | elected
  deriving DecidableEq

/-- **States of Peterson's ring election.** The ring has processes $0, \dots, n$, and each sends
to its successor, as in the Chang–Roberts model. A state records, for each process, the FIFO
channel of the values sent to it and not yet received, oldest first, its mode, and the number of
the last phase it has started; it also records the number of messages sent so far.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring; the phase numbers and the messages sent are what its analysis in Section 3
counts. -/
structure State (n : ℕ) where
  chan : Fin (n + 1) → List ℕ
  mode : Fin (n + 1) → Mode
  phase : Fin (n + 1) → ℕ
  sent : ℕ

/-- **A delivery in Peterson's ring election.** Let $v$ assign a natural-number initial value to
each process $0, \dots, n$. Delivering at a process $k$ that is not elected removes the oldest
value $x$ from the channel into $k$, if there is one, and $k$ acts as in Peterson's basic
algorithm:

* if $x = v(k)$, process $k$ is elected, whatever its mode, and sends nothing;
* if $x \ne v(k)$ and $k$ is in mode `waitFirst tid`, it sends $\max(\mathrm{tid}, x)$ and
  waits for a second value, keeping $x$ as `ntid`;
* if $x \ne v(k)$ and $k$ is in mode `waitSecond tid ntid`, it survives the phase when
  $\max(\mathrm{tid}, x) \le \mathrm{ntid}$: it takes `ntid` as its new `tid`, starts the next
  phase and sends the new `tid`; otherwise it becomes a relay;
* if $x \ne v(k)$ and $k$ is a relay, it forwards $x$ to its successor.

Each sending appends a value to the channel into the successor of $k$ and adds one to the number
of messages sent.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring. -/
def deliver {n : ℕ} (v : Fin (n + 1) → ℕ) (s : State n) (k : Fin (n + 1)) : Option (State n) :=
  match s.chan k, s.mode k with
  | [], _ => none
  | _, .elected => none
  | x :: rest, md =>
      let c := Function.update s.chan k rest
      let send := fun y : ℕ => Function.update c (succ k) (c (succ k) ++ [y])
      if x = v k then some { s with chan := c, mode := Function.update s.mode k .elected }
      else
        match md with
        | .waitFirst tid =>
            some
              { s with
                chan := send (max tid x)
                mode := Function.update s.mode k (.waitSecond tid x)
                sent := s.sent + 1 }
        | .waitSecond tid ntid =>
            if max tid x ≤ ntid then
              some
                { chan := send ntid
                  mode := Function.update s.mode k (.waitFirst ntid)
                  phase := Function.update s.phase k (s.phase k + 1)
                  sent := s.sent + 1 }
            else some { s with chan := c, mode := Function.update s.mode k .relay }
        | .relay => some { s with chan := send x, sent := s.sent + 1 }
        | .elected => none

/-- **Peterson's ring election as a labelled transition system.** For initial values $v$, the
transitions labelled by a process $k$ are the deliveries at $k$.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring. -/
def lts {n : ℕ} (v : Fin (n + 1) → ℕ) : LTS (State n) (Fin (n + 1)) where
  Tr s k t := deliver v s k = some t

/-- **Initial state of Peterson's ring election.** Every process is active in its first phase,
with its initial value as `tid`, and has sent that value to its successor: the channel into each
process $k$ holds the initial value of the predecessor of $k$, and $n + 1$ messages have been
sent.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, in which all processes are initially active and each starts by
sending its initial value. -/
def initial {n : ℕ} (v : Fin (n + 1) → ℕ) : State n :=
  ⟨fun k => [v (pred k)], fun k => .waitFirst (v k), fun _ => 1, n + 1⟩

/-- **Reachable states of Peterson's ring election.** A state is reachable for initial values $v$
when some finite sequence of deliveries leads to it from the initial state.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring. -/
def Reachable {n : ℕ} (v : Fin (n + 1) → ℕ) (s : State n) : Prop :=
  (lts v).CanReach (initial v) s

/-- **Message complexity of Peterson's ring election.** Let $v$ assign distinct natural-number
initial values to the processes $0, \dots, n$ of Peterson's ring, and let $N = n + 1$. In every
reachable state of Peterson's basic algorithm:

1. every elected process has the largest initial value;
2. if no delivery is possible, some process is elected;
3. for every phase $p \ge 1$, the processes that have started phase $p + 1$ are at most half of
   those that have started phase $p$;
4. every process has started at most $\lfloor \log_2 N \rfloor + 1$ phases;
5. at most $2N \lfloor \log_2 N \rfloor + N$ messages have been sent.

Moreover:

6. every execution, a sequence of deliveries from the initial state, has at most
   $2N \lfloor \log_2 N \rfloor + N$ deliveries.

So every run of deliveries stops within that many deliveries, in a state that admits none, and
there, by 2, 1 and the distinctness of the values, exactly the process with the largest initial
value is elected.

Source's version: Peterson argues phase by phase. An active process survives a phase only if the
active process to its left does not, so at most $\lfloor m/2 \rfloor$ of $m > 1$ active
processes survive a phase, and one active process remains after at most $\lfloor \log n \rfloor$
phases. During each of these phases every process sends two messages, and in the last phase the
one active process sends one message, which is relayed around to the maximum: at most
$2n \lfloor \log n \rfloor + n$ messages in all. No process except the maximum sees its own
initial value. Stated here for every reachable state of the asynchronous ring, with the
processes that have started each phase in place of the active processes of that phase. Added
here: the bound 6 on the deliveries of an execution, each of which receives a message sent before
it.

Source: G. L. Peterson, "An O(n log n) unidirectional algorithm for the circular extrema
problem", ACM Transactions on Programming Languages and Systems 4(4) (1982), 758–762: the basic
algorithm of Section 2 and its analysis in Section 3. -/
theorem_wanted peterson_message_complexity {n : ℕ} {v : Fin (n + 1) → ℕ}
    (hv : Function.Injective v) :
    (∀ s, Reachable v s → ∀ k, s.mode k = .elected → ∀ m, v m ≤ v k) ∧
    (∀ s, Reachable v s → (∀ k, deliver v s k = none) → ∃ k, s.mode k = .elected) ∧
    (∀ s, Reachable v s → ∀ p, 1 ≤ p →
      2 * (Finset.univ.filter fun k => p + 1 ≤ s.phase k).card ≤
        (Finset.univ.filter fun k => p ≤ s.phase k).card) ∧
    (∀ s, Reachable v s → ∀ k, s.phase k ≤ Nat.log 2 (n + 1) + 1) ∧
    (∀ s, Reachable v s → s.sent ≤ 2 * (n + 1) * Nat.log 2 (n + 1) + (n + 1)) ∧
    (∀ ks t, (lts v).MTr (initial v) ks t →
      ks.length ≤ 2 * (n + 1) * Nat.log 2 (n + 1) + (n + 1))

end Cslib.Distributed.PetersonElection
