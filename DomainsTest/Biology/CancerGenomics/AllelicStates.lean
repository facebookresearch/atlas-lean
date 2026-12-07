/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.AllelicStates

open Domains.Biology.CancerGenomics.AllelicStates

-- Deletion, copy-neutral loss of heterozygosity, and the balanced diploid state.
example : genotypeClasses 0 0 = {0} := by decide
example : genotypeClasses 0 2 = {0, 2} := by decide
example : genotypeClasses 1 2 = {0, 1, 2} := by decide

-- Odd totals separate both parental orientations; the smaller count is not the floor
-- of half the total in every state.
example : genotypeClasses 1 3 = {0, 1, 2, 3} := by decide
example : (genotypeClasses 1 5).card = 4 := by decide
example : (genotypeClasses 2 5).card = 4 := by decide
example : (genotypeClasses 2 4).card = 3 := by decide
example : (statesUpTo 4).card = 9 := by decide
example : 2 ∉ minorCounts 3 := by decide
