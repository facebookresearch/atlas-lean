/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.IntrahostHeterozygosity
import Mathlib.Tactic.NormNum

/-!
# Tests for the normalized intrahost heterozygosity

Concrete values of the definitions and instances of `rH_superinfection`.
-/

open Domains.Biology.Epidemiology.IntrahostHeterozygosity

-- Six heterozygous sites among twenty-four non-missing sites.
example : observedHeterozygosity 6 24 = 1 / 4 := by
  norm_num [observedHeterozygosity]

-- Two pairs with heterozygosities `1/2` and `1/4` give the estimate `3/8`.
example : meanPairHeterozygosity ![(5, 10), (3, 12)] = 3 / 8 := by
  norm_num [meanPairHeterozygosity, pairHeterozygosity, Fin.sum_univ_two]

-- A sample as heterozygous as the reference has `R_H = 0`, and a less heterozygous one is
-- positive.
example : rH (1 / 4) (1 / 4) = 0 ∧ rH (1 / 8) (1 / 4) = 1 / 2 := by
  norm_num [rH]

-- Three unrelated strains at allele frequency `1/5`.
example : rH (unrelatedHeterozygosity 3 (1 / 5)) (unrelatedHeterozygosity 2 (1 / 5)) = -1 / 2 :=
  rH_superinfection.2.1 _ (by norm_num) (by norm_num)
