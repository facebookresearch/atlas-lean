/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PeriodicWordPhaseAgreementHistograms
public meta import MathlibExt.Combinatorics.Words.PeriodicWordPhaseAgreementHistograms

open PeriodMatch
private def x (i : Fin 4) := i.val%2==0
private def y (i : Fin 6) := i.val%2==0
#guard hist x (by decide) 2 0 0 true == 2
#guard hist y (by decide) 2 1 0 true == 0
#guard ((Finset.range 12).filter (fun i => read x (by decide) i=read y (by decide) i)).card == 12
#guard hist y (by decide) 2 3 0 true == hist y (by decide) 2 0 1 true
#guard ((Finset.range 12).filter (fun i => read x (by decide) i=read y (by decide) (i+1))).card == 0
