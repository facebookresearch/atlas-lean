/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.IntervalCarefulResetEndpointTest
public meta import CSLibExt.Computability.Automata.IntervalCarefulResetEndpointTest

open CarefulEnds
example : ¬Safe (fun q (_ : Unit) => q+1) (fun q _ => q<2) [(),(),()] 0 := by simp [Safe]
