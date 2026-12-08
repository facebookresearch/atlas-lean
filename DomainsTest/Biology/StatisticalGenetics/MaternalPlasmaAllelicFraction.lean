/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MaternalPlasmaAllelicFraction

/-!
# Tests for the expected maternal-plasma allelic fraction

* With no fetal fraction, $f = 0$, the expected homolog-I fraction is $1/2$ for every vector of
  maternally inherited copies.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.MaternalPlasmaAllelicFraction

open Domains.Biology.StatisticalGenetics.MaternalPlasmaAllelicFraction
open WantedExt.Biology.StatisticalGenetics.LanderGreenWanted (InheritanceVector)

example {n : ℕ} (v : InheritanceVector n) : maternalPlasmaAllelicFraction 0 v = 1 / 2 := by
  norm_num [maternalPlasmaAllelicFraction]

end DomainsTest.Biology.StatisticalGenetics.MaternalPlasmaAllelicFraction
