/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PosteriorGeneticLiability

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted

-- The family vector has the offspring's two components, two parents and `n` siblings.
example (n : ℕ) : FamilySpace n = EuclideanSpace ℝ (Fin (n + 4)) :=
  rfl

-- A table entry is the mean of offspring genetics under the family law conditioned on the event.
example (n : ℕ) (h2 t : ℝ) (c : StatusConfiguration n) :
    posteriorTable n h2 t c = ∫ x, x 1 ∂cond (familyLaw n h2) (statusEvent n t c) :=
  rfl
