/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.ComparisonKeyRankSpectrum
public meta import CSLibExt.Complexity.BooleanFunctions.ComparisonKeyRankSpectrum

open RankSpectrum
private def chain (a b : Fin 4) := a=0 ∧ b=2 ∨ a=2 ∧ b=3
private def score (a : Fin 4) : Nat := [0,3,1,2][a.val]!
example : Fits chain score := by unfold Fits Function.Injective chain; decide
#guard (Finset.univ.filter (fun a : Fin 4 => score a<score 2)).card == 1
example : Fits chain (fun a => a.val) := by
  unfold Fits; exact ⟨Fin.val_injective,by unfold chain; decide⟩
#guard (Finset.univ.filter (fun a : Fin 4 => a.val<2)).card == 2
