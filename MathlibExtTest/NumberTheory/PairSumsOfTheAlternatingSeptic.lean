/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PairSumsOfTheAlternatingSeptic

open Polynomial MetaMathlibExt

open Classical in
example :
    let K := AlgebraicClosure ℚ
    let A := ((X^7-56*X+48 : ℚ[X]).rootSet K).toFinite.toFinset.powersetCard 2
    Set.InjOn (fun s : Finset K ↦ s.sum id) A :=
  the_twenty_one_pair_sums_of_the_alternating_septic.1
