/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ClockPhaseAccessDefectSpectrum
public meta import CSLibExt.Computability.Automata.ClockPhaseAccessDefectSpectrum

open PhaseProbe
example : period (fun (_ : Unit) (_ : Bool) => ()) (fun _ => [])=1 := by decide
