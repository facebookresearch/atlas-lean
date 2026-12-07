/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.DiagonalLeadingTerm

open ModularCurve Polynomial

/-- `-Φ_p(X, X)` is monic of degree `2p`. -/
example (p : ℕ) [Fact p.Prime] (data : ModularPolynomialData p) :
    (-(data.Φ.eval X)).Monic ∧ (-(data.Φ.eval X)).natDegree = 2 * p := by
  obtain ⟨hd, hl⟩ := data.natDegree_eval_X_and_leadingCoeff p
  refine ⟨?_, by rw [natDegree_neg, hd]⟩
  rw [Monic, leadingCoeff_neg, hl, neg_neg]
