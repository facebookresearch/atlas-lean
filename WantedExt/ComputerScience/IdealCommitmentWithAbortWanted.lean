/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Protocols.Commitment.Binding
public import CSLibExt.Crypto.Protocols.Commitment.IdealCommitmentWithAbort

public section

namespace Cslib.Crypto.Protocols.Commitment.IdealCommitment

open Cslib.Crypto.Framework

/-- **The ideal commitment-with-abort functionality.** For fixed sender, receiver and session,
start in `State.empty`. The private state is empty, committed to a bit, opened with that bit,
or aborted. Only the sender can commit, open or abort: the first commit fixes the bit,
opening reveals it through the public poll status, and aborting ends an unopened session.
Opening an empty session aborts; opened and aborted states are terminal.

The receiver can only poll. Polling reports the phase, carries the bit only after opening,
and preserves the private state. For any common private coin distribution and adaptive
terminating poll-only program, the joint law of the coins, output and ordered query/reply
transcript is independent of the committed bit. No sender command occurs during this
receiver-only interaction, and no uniformity or query-budget assumption is imposed.

Sources: Ran Canetti and Marc Fischlin, *Universally Composable Commitments*, CRYPTO 2001,
§2.2, Figure 1; Ronald Cramer, *Introduction to Secure Computation*, revised version of the
1998 Aarhus Summer School lecture, 2000. This specifies the page's fixed-session model with
explicit abort and status polling. The computational binding experiment is background. -/
theorem_wanted idealCommitmentWithAbort :
    (∀ cmd : SenderCommand,
      senderStep .empty cmd = match cmd with
        | .commit b => .committed b
        | .open | .abort => .aborted) ∧
    (∀ (b : Bool) (cmd : SenderCommand),
      senderStep (.committed b) cmd = match cmd with
        | .commit _ => .committed b
        | .open => .opened b
        | .abort => .aborted) ∧
    (∀ (b : Bool) (cmd : SenderCommand), senderStep (.opened b) cmd = .opened b) ∧
    (∀ cmd : SenderCommand, senderStep .aborted cmd = .aborted) ∧
    (∀ s : State,
      poll s = match s with
        | .empty => (.empty, .empty)
        | .committed b => (.committed, .committed b)
        | .opened b => (.opened b, .opened b)
        | .aborted => (.aborted, .aborted)) ∧
    (∀ (R α : Type*) (coins : PMF R) (receiver : R → OracleComp Unit Status α)
      (b b' : Bool),
      pollView coins receiver (.committed b) = pollView coins receiver (.committed b'))

end Cslib.Crypto.Protocols.Commitment.IdealCommitment
