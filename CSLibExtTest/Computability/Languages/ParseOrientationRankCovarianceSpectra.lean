/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseOrientationRankCovarianceSpectra
public meta import CSLibExt.Computability.Languages.ParseOrientationRankCovarianceSpectra

import Mathlib.Tactic
open ForkSpectrum Finset
example : contrast ({0,1} : Finset (Fin 3)) {2} 2 = -2 := by norm_num [contrast]
example : contrast ({0,1} : Finset (Fin 3)) {2} 0 = 1 := by norm_num [contrast]

private def shift (_ : Unit) (b : Bool) : ℝ := if b then -1 else 1
example : cov (fun _ => 1/3) shift [()] (fun _ => 0) true false = -2/9 := by
  norm_num [cov,sample,shift]
example : cov (fun _ => 2/3) shift [()] (fun _ => 0) true false = -2/9 := by
  norm_num [cov,sample,shift]
