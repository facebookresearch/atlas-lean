/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.OracleCompEvalLog
import CSLibExt.Crypto.Protocols.Commitment.IdealCommitmentWithAbort

/-!
# Tests for ideal bit commitment with abort

Check the state transitions and public replies, including premature opening, repeated commits,
and terminal states. Compute the law of a two-poll adaptive receiver from the transition and
oracle APIs, and separately exercise the perfect-hiding theorem.
-/

namespace Cslib.Crypto.Protocols.Commitment.IdealCommitment

open Cslib.Crypto.Framework Cslib.Probability.PMF

example : poll .empty = (.empty, .empty) := by
  rw [poll_eq]

example : poll (senderStep .empty (.commit true)) = (.committed, .committed true) := by
  rw [senderStep_empty, poll_eq]

example : poll (senderStep .empty .open) = (.aborted, .aborted) := by
  rw [senderStep_empty, poll_eq]

example : poll (senderStep (senderStep .empty .abort) (.commit true)) = (.aborted, .aborted) := by
  rw [senderStep_empty, senderStep_aborted, poll_eq]

example :
    poll (senderStep (senderStep (senderStep .empty (.commit false)) (.commit true)) .open) =
      (.opened false, .opened false) := by
  rw [senderStep_empty, senderStep_committed, senderStep_committed, poll_eq]

example : poll (senderStep (senderStep (State.committed true) .abort) .open) =
    (.aborted, .aborted) := by
  rw [senderStep_committed, senderStep_aborted, poll_eq]

example : poll (senderStep (senderStep (State.committed true) .open) .abort) =
    (.opened true, .opened true) := by
  rw [senderStep_committed, senderStep_opened, poll_eq]

-- The first reply controls whether to poll again. Only two committed replies return the coin.
private def adaptivePoll (coin : Bool) : OracleComp Unit Status Bool :=
  OracleComp.query () fun first =>
    match first with
    | .committed => OracleComp.query () fun second =>
        match second with
        | .committed => OracleComp.done coin
        | _ => OracleComp.done (!coin)
    | _ => OracleComp.done false

-- Either committed bit gives two committed replies and returns the original fair coin.
example (b : Bool) : pollView (uniformOfFintype Bool) adaptivePoll (.committed b) =
    (uniformOfFintype Bool).map (fun coin => (coin, coin, [((), .committed), ((), .committed)])) := by
  rw [pollView_eq_bind]
  trans (uniformOfFintype Bool).bind
    (fun coin => PMF.pure (coin, coin, [((), .committed), ((), .committed)]))
  · congr 1
    funext coin
    simp only [poll_eq, adaptivePoll, OracleComp.evalLog_query, OracleComp.evalLog_done,
      PMF.pure_bind, PMF.pure_map]
  · exact PMF.bind_pure_comp _ _

-- Once opened to true, the first reply contains true and the receiver stops without a second poll.
example : pollView (PMF.pure true) adaptivePoll (.opened true) =
    PMF.pure (true, false, [((), .opened true)]) := by
  simp only [pollView_eq_bind, PMF.pure_bind, poll_eq, adaptivePoll, OracleComp.evalLog_query,
    OracleComp.evalLog_done, PMF.pure_map]

-- With no queries, there is no transcript, even in the opened state.
example : pollView (PMF.pure ()) (fun _ => OracleComp.done 7) (.opened false) =
    PMF.pure ((), 7, []) := by
  simp only [pollView_eq_bind, PMF.pure_bind, OracleComp.evalLog_done, PMF.pure_map]

example : pollView (uniformOfFintype Bool) adaptivePoll (.committed false) =
    pollView (uniformOfFintype Bool) adaptivePoll (.committed true) :=
  pollView_committed_eq _ _ _ _

end Cslib.Crypto.Protocols.Commitment.IdealCommitment
