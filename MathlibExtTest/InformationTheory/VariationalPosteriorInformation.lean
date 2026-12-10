/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.VariationalPosteriorInformation

open InformationTheory
open scoped ENNReal

-- Arbitrary predictions cannot beat the posterior, even if their log loss is infinite.
example (p : PMF (Bool × Bool)) (K R : Bool → PMF Bool)
    (h : ∀ y x, p (y, x) = (p.map Prod.fst) y * K y x) :
    (shannonEntropy (p.map Prod.snd) : EReal) -
      ((∑ y, (p.map Prod.fst) y * crossEntropy (K y) (R y) : ℝ≥0∞) : EReal) ≤
      (finiteMutualInformation p : EReal) :=
  (finite_variational_posterior_information p K h).2.2 ⟨R, rfl⟩
