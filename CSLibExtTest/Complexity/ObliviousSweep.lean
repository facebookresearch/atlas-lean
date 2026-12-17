/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ObliviousSweep
meta import CSLibExt.Complexity.ObliviousSweep

/-! # Equal head traces for different source motions, stopping times, and verdicts -/

open Cslib.Complexity.ObliviousSweep

-- A zero first bit rejects in one transition. A one writes a mark and moves right on work
-- track zero, but stays put on work track one. Next it goes back left to retrieve the mark.
private def decision : Machine (Fin 5) 2 where
  start := 0
  verdict q := if q = 3 then some true else if q = 4 then some false else none
  act q r := if q = 0 then
      (if r none == some true then 1 else 4,fun i => some (i == 0),fun t =>
        if t == some 1 then some false else some true)
    else if q = 1 then
      (if r (some 0) == none && r (some 1) == some false then 2 else 4,
       fun _ => r none,fun _ => some false)
    else (if r (some 0) == some true then 3 else 4,fun _ => none,fun _ => none)
private def good := [true,false]
private def bad := [false,true]
#guard (simulate decision 2 good).1 == none
#guard (simulate decision 3 good).1 == some true
#guard (simulate decision 3 bad).1 == some false
#guard (simulate decision 3 good).2 == (simulate decision 3 bad).2
#guard (simulate decision 3 good).2.length == 57
-- During four preload ticks input moves four times, work three, output never.
#guard positions 4 (simulate decision 3 good).2 == (4,3,0)
#guard positions 8 (simulate decision 3 good).2 == (4,0,0)
#guard positions 57 (simulate decision 3 bad).2 == (4,0,0)
#guard sourceVerdict decision 1 bad == some false
#guard (simulate decision 5 bad).1 == some false
#guard (simulate decision 0 good).2.length == 3
