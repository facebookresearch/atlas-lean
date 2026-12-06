/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.AlonComplementaryListColoringRefutation

open SimpleGraph MathlibExt.GraphTheory.ErdosProblem753Wanted

-- The refutation supplies a counterexample at every proposed positive exponent increment.
example (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)),
      (listChromaticNumber G : ℝ) + (listChromaticNumber Gᶜ : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 + c) := by
  by_contra! h
  exact lowerBoundClaim_refuted ⟨c, hc, h⟩
