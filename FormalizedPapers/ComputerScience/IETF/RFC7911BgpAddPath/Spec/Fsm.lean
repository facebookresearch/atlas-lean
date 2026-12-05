/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 4271 §8.2.2: the BGP FSM after the TCP connection is up

The OpenSent, OpenConfirm and Established rows of the §8.2.2 state machine for the
message and Hold Timer events. Connection
setup (Idle, Connect, Active), the ConnectRetryTimer, collision detection (§6.8) and
the optional session attributes are not formalized; COVERAGE.md says where each is
handled. Of the actions, three are recorded: the NOTIFICATION sent (by Error Code),
whether an UPDATE is processed, and whether the Hold Timer restarts. Other actions, such
as the KEEPALIVE sent after a valid OPEN, are not.
-/

namespace Bgp2.Spec

/-- The FSM states this file covers. -/
inductive St where
  | openSent
  | openConfirm
  | established
  | idle
  deriving DecidableEq, Repr

/-- Events (RFC 4271 §8.1 numbering in the docstrings). -/
inductive Ev where
  /-- Event 19, BGPOpen: a valid OPEN, peer AS acceptable. -/
  | openOk
  /-- Event 22, BGPOpenMsgErr: OPEN checking found an error (§6.2, code 2). -/
  | openErr
  /-- Event 26, KeepAliveMsg. -/
  | keepalive
  /-- Event 27, UpdateMsg: a valid UPDATE. -/
  | update
  /-- Event 28, UpdateMsgErr: UPDATE checking found an error (§6.3, code 3). -/
  | updateErr
  /-- Event 25, NotifMsg: a NOTIFICATION without a version error. -/
  | notification
  /-- Event 24, NotifMsgVerErr: a NOTIFICATION with a version error. -/
  | notificationVersion
  /-- Event 10, HoldTimer_Expires. -/
  | holdExpires
  /-- Octets arrive that do not complete a message: no FSM event. -/
  | trickle
  deriving DecidableEq, Repr

/-- The observable outcome of one transition. -/
structure Out where
  /-- The next state. -/
  next : St
  /-- Error Code of the NOTIFICATION sent, if any. -/
  notify : Option Nat
  /-- The UPDATE is passed on for processing instead of being answered with an error and a
  close. -/
  process : Bool
  deriving DecidableEq, Repr

/-- RFC 4271 §8.2.2. `none` where the section leaves the action to collision detection
(§6.8): a second valid OPEN in OpenConfirm or Established. -/
def step : St → Ev → Option Out
  -- OpenSent: Event 19 → OpenConfirm (send KEEPALIVE, set timers); Event 22 →
  -- NOTIFICATION with the OPEN error; Event 10 → Hold Timer Expired (4); Event 24 →
  -- Idle; "any other event (Events 9, 11-13, 20, 25-28)" → Finite State Machine
  -- Error (5).
  | .openSent, .openOk => some ⟨.openConfirm, none, false⟩
  | .openSent, .openErr => some ⟨.idle, some 2, false⟩
  | .openSent, .holdExpires => some ⟨.idle, some 4, false⟩
  | .openSent, .notificationVersion => some ⟨.idle, none, false⟩
  | .openSent, .keepalive | .openSent, .update | .openSent, .updateErr
  | .openSent, .notification => some ⟨.idle, some 5, false⟩
  -- OpenConfirm: Event 26 → Established; Events 24-25 → Idle, no NOTIFICATION; Event 22 →
  -- OPEN error; Event 10 → Hold Timer Expired; "any other event (Events 9, 12-13, 20,
  -- 27-28)" → Finite State Machine Error.
  | .openConfirm, .openOk => none
  | .openConfirm, .keepalive => some ⟨.established, none, false⟩
  | .openConfirm, .notification | .openConfirm, .notificationVersion => some ⟨.idle, none, false⟩
  | .openConfirm, .openErr => some ⟨.idle, some 2, false⟩
  | .openConfirm, .holdExpires => some ⟨.idle, some 4, false⟩
  | .openConfirm, .update | .openConfirm, .updateErr => some ⟨.idle, some 5, false⟩
  -- Established: Event 26 stays; Event 27 is processed; Event 28 → UPDATE error (3);
  -- Events 24-25 → Idle; Event 10 → Hold Timer Expired; "any other event (Events 9,
  -- 12-13, 20-22)" → Finite State Machine Error.
  | .established, .openOk => none
  | .established, .keepalive => some ⟨.established, none, false⟩
  | .established, .update => some ⟨.established, none, true⟩
  | .established, .updateErr => some ⟨.idle, some 3, false⟩
  | .established, .notification | .established, .notificationVersion =>
    some ⟨.idle, none, false⟩
  | .established, .holdExpires => some ⟨.idle, some 4, false⟩
  | .established, .openErr => some ⟨.idle, some 5, false⟩
  -- Octets that do not complete a message change nothing.
  | s, .trickle => some ⟨s, none, false⟩
  -- Idle: the connection is gone; nothing is received.
  | .idle, _ => some ⟨.idle, none, false⟩

/-- RFC 4271 §8.2.2: with a negotiated Hold Time `hold`, the Hold Timer restarts on
KeepAliveMsg in OpenConfirm (which then moves to Established) and on KeepAliveMsg or
UpdateMsg in Established, and on no other received event. "If the negotiated hold time
value is zero, then the HoldTimer and KeepaliveTimer are not started." -/
def restartsHold (hold : Nat) : St → Ev → Bool
  | .openConfirm, .keepalive => hold != 0
  | .established, .keepalive => hold != 0
  | .established, .update => hold != 0
  | _, _ => false

end Bgp2.Spec
