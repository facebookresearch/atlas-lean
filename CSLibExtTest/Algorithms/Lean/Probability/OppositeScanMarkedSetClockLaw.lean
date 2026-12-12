/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.OppositeScanMarkedSetClockLaw
public meta import CSLibExt.Algorithms.Lean.Probability.OppositeScanMarkedSetClockLaw

open ScanEnds
example : Ends (1 : Fin 5) 4 {1,3,4} := by unfold Ends; decide
example : Miss 1 0 ({1,3,4} : Finset (Fin 5)) := by unfold Miss; decide

open scoped Classical in
example : (((Finset.univ : Finset (Fin 7)).powersetCard 3).filter (Ends 1 5)).card=3 := by
  rw [(clocks 7 3).2.1]; decide

open scoped Classical in
example : (((Finset.univ : Finset (Fin 7)).powersetCard 3).filter (Miss 2 1)).card=4 := by
  exact (clocks 7 3).1 2 1 (by decide)
