/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graphs.CyclicTourListMultiplicity
public meta import MathlibExt.Combinatorics.Graphs.CyclicTourListMultiplicity

open TourLabels
example : listing (id : ZMod 4 → ZMod 4) (1,true) 2=3 := by decide
example : listing (id : ZMod 2 → ZMod 2) (0,true)=listing id (0,false) := by decide
