/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.QuotientTransitionRedirectionEnumerator
public meta import CSLibExt.Computability.Automata.QuotientTransitionRedirectionEnumerator

open QuotientRepair
example : ¬Admissible (fun _ : Bool => ()) id id := by
  intro h; have e := h false true rfl; contradiction
