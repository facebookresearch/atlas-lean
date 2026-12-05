/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Window

/-! Flow-control boundaries and the SETTINGS_INITIAL_WINDOW_SIZE divergence. -/

set_option autoImplicit false

namespace ProxygenH2Test

attribute [local instance] ProxygenH2.decEqExcept

open ProxygenH2

/-- A fresh 65535-octet window (RFC 9113 §6.9.2). -/
def w0 : Model.Window := ⟨0, 65535⟩

/-- §6.9.1: a WINDOW_UPDATE that reaches exactly `2^31 - 1` is accepted. -/
theorem update_to_max : (Model.Window.free w0 (2147483647 - 65535)).2 = true := by decide

/-- §6.9.1: one octet more is rejected (Proxygen then sends FLOW_CONTROL_ERROR). -/
theorem update_past_max : (Model.Window.free w0 (2147483647 - 65535 + 1)).2 = false := by decide

/-- §6.9.2: lowering the initial window can make the window negative; the change succeeds. -/
theorem negative_window :
    (Model.Window.setCapacity ⟨60000, 65535⟩ 16384).2 = true ∧
    (Model.Window.size (Model.Window.setCapacity ⟨60000, 65535⟩ 16384).1).toInt = -43616 := by decide

/-- §6.9.2: raising the initial window past `2^31 - 1` for an open window is rejected. -/
theorem raise_past_max : (Model.Window.setCapacity ⟨-2147418112, 65535⟩ 65536).2 = false := by decide

/-- A strict `reserve(1)` with `outstanding_ = -65536`, which a WINDOW_UPDATE can leave, succeeds:
Proxygen narrows `outstanding_ + amount` to `int32_t newOutstanding = -65535` (Window.cpp:50)
before the signed check `newOutstanding > capacity_` (line 51). -/
theorem reserve_negative_outstanding :
    Model.Window.reserve ⟨-65536, 65535⟩ 1 true = (⟨-65535, 65535⟩, true) := by decide

/-- A strict `reserve` past the capacity fails and leaves the window unchanged. -/
theorem reserve_past_capacity :
    Model.Window.reserve ⟨65535, 65535⟩ 1 true = (⟨65535, 65535⟩, false) := by decide

/-- Divergence (§6.5.2): SETTINGS_INITIAL_WINDOW_SIZE = 0 is valid, but Proxygen's
`handleSettings` treats it as a connection PROTOCOL_ERROR. -/
theorem initial_window_zero :
    Spec.initialWindowValid 0 = true ∧ Model.checkInitialWindow 0 = .protocolError := by decide

/-- Above `2^31 - 1` both reject; Proxygen's PROTOCOL_ERROR is a permitted generic code (§5.4). -/
theorem initial_window_too_large :
    Spec.initialWindowValid 2147483648 = false ∧ Model.checkInitialWindow 2147483648 = .protocolError := by
  decide

end ProxygenH2Test
