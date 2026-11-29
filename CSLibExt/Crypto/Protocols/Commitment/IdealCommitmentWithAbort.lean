/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Oracle

/-!
# The ideal commitment-with-abort functionality

A single bit commitment starts in `State.empty`. The sender alone can commit, open, or abort
(`senderStep`). The first commit stores the bit, and an open releases that very bit. Opening before
committing stops the session without a value, represented here by the aborted state. An explicit
abort also stops an empty or committed session. Opening successfully or aborting makes the state
terminal for sender commands.

The receiver can only poll (`poll`). A poll does not change state, and the reply carries a bit only
in the opened state. `pollView` records the private coins, output, and query/reply transcript of an
adaptive poll-only computation. `pollView_committed_eq` proves equality of the entire law for the
two possible committed bits, for any common private coin law and receiver program.

## References

* Ran Canetti and Marc Fischlin, *Universally Composable Commitments*, Advances in Cryptology –
  CRYPTO 2001, LNCS 2139, pp. 19–40, §2.2, Figure 1 (`F_COM`),
  https://www.iacr.org/archive/crypto2001/21390019.pdf. Here the parties and session are fixed;
  the roadmap adds explicit abort and status polling in place of outgoing notifications.
-/

public section

namespace Cslib.Crypto.Protocols.Commitment.IdealCommitment

open Cslib.Crypto.Framework

/-- **Internal state of a bit commitment.** Initially empty, it stores the bit in the committed
and opened phases. The aborted phase does not retain a bit. -/
inductive State where
  | empty
  | committed (bit : Bool)
  | opened (bit : Bool)
  | aborted

/-- **Sender commands.** The sender can commit to a bit, request opening without supplying a bit,
or abort. These commands are not available to the polling receiver. -/
inductive SenderCommand where
  | commit (bit : Bool)
  | open
  | abort

/-- **Public poll replies.** There is one reply for each phase, and only the opened reply carries
a bit. -/
inductive Status where
  | empty
  | committed
  | opened (bit : Bool)
  | aborted

/-- **Sender transitions of ideal commitment with abort.** Committing from empty stores the bit;
subsequent commits do not replace it. Opening from committed releases the stored bit; opening from
empty aborts. Aborting from either empty or committed discards any bit. Once opened or aborted,
all sender commands leave the state unchanged. The commit and open rules follow Canetti and
Fischlin, *Universally Composable Commitments*, §2.2, Figure 1, with an explicit aborted state. -/
def senderStep (s : State) (cmd : SenderCommand) : State :=
  match s, cmd with
  | .empty, .commit b => .committed b
  | .empty, _ => .aborted
  | .committed b, .open => .opened b
  | .committed _, .abort => .aborted
  | _, _ => s

/-- **Sender transitions from empty.** A commit stores its bit; either opening or aborting ends
the session in the aborted state. -/
theorem senderStep_empty (cmd : SenderCommand) :
    senderStep .empty cmd = match cmd with
      | .commit b => .committed b
      | .open | .abort => .aborted := by
  cases cmd <;> rfl

/-- **Sender transitions from committed.** A second commit does not replace the bit, an open
reveals the original bit, and an abort discards it. -/
theorem senderStep_committed (b : Bool) (cmd : SenderCommand) :
    senderStep (.committed b) cmd = match cmd with
      | .commit _ => .committed b
      | .open => .opened b
      | .abort => .aborted := by
  cases cmd <;> rfl

/-- **Sender terminality after opening.** Every sender command preserves the opened value. -/
@[simp] theorem senderStep_opened (b : Bool) (cmd : SenderCommand) :
    senderStep (.opened b) cmd = .opened b := by
  cases cmd <;> rfl

/-- **Sender terminality after abort.** Every sender command preserves the aborted state. -/
@[simp] theorem senderStep_aborted (cmd : SenderCommand) :
    senderStep .aborted cmd = .aborted := by
  cases cmd <;> rfl

/-- **Receiver poll.** The reply reports the current phase, including the bit only if opened;
the returned internal state is unchanged. -/
def poll (s : State) : Status × State :=
  (match s with
    | .empty => .empty
    | .committed _ => .committed
    | .opened b => .opened b
    | .aborted => .aborted, s)

/-- **Poll replies by phase.** An empty, committed, opened, or aborted session reports that phase.
Only an opened session replies with its bit. In every case the internal state is preserved. -/
theorem poll_eq (s : State) :
    poll s = match s with
      | .empty => (.empty, .empty)
      | .committed b => (.committed, .committed b)
      | .opened b => (.opened b, .opened b)
      | .aborted => (.aborted, .aborted) := by
  cases s <;> rfl

/-- **Law of a poll-only receiver's view.** Sample the private coins from `coins` and run
`receiver` on that sample, with the reply to every poll taken from `poll s`. This is valid at
an unchanged state `s`, since the receiver has no sender commands and polls preserve state.
The view consists of the coins, the program's output and the ordered poll/reply transcript.
There is no uniformity or query-budget assumption. -/
noncomputable def pollView {R α : Type*} (coins : PMF R) (receiver : R → OracleComp Unit Status α)
    (s : State) : PMF (R × α × List (Unit × Status)) :=
  let reply : Unit → Status := fun _ => (poll s).1
  coins.map fun r =>
    let c := receiver r
    (r, c.run reply, (c.queries reply).map fun q => (q, reply q))

/-- **Oracle semantics of the poll view.** After drawing the receiver's coins, evaluating its
computation with a point-mass oracle at the current poll reply and tagging the result with those
coins gives the same joint law as `pollView`. -/
theorem pollView_eq_bind {R α : Type*} (coins : PMF R) (receiver : R → OracleComp Unit Status α)
    (s : State) :
    pollView coins receiver s = coins.bind fun r =>
      (OracleComp.evalLog (fun _ => PMF.pure (poll s).1) (receiver r)).map fun out =>
        (r, out.1, out.2) := by
  simp only [pollView, OracleComp.evalLog_pure_comp (fun _ => (poll s).1), PMF.pure_map]
  exact (PMF.bind_pure_comp _ _).symm

/-- **Perfect hiding before opening.** With the same arbitrary private coin law and the same
adaptive poll-only program, the joint law of the coins, output and ordered reply transcript is
identical for commitments to `b` and `b'`. No sender command takes place during this interaction. -/
theorem pollView_committed_eq {R α : Type*} (coins : PMF R)
    (receiver : R → OracleComp Unit Status α) (b b' : Bool) :
    pollView coins receiver (.committed b) = pollView coins receiver (.committed b') := by
  simp only [pollView_eq_bind, poll_eq]

end Cslib.Crypto.Protocols.Commitment.IdealCommitment
