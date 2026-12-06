/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ControlTheory.InputOutput.IncrementalSmallGain

open scoped NNReal

@[expose] public section

namespace MathlibExt.Analysis.IncrementalSmallGainWanted

/-- **Incremental small-gain theorem.** On a real Banach space, nonlinear maps `G` and `K`
with nonnegative Lipschitz gains `g` and `k` satisfying `g * k < 1` admit, for every reference
`r`, exactly one feedback solution `e = r - K y`, `y = G e`. The resulting maps `error` and
`output` have Lipschitz constants at most `1 / (1 - g * k)` and `g / (1 - g * k)`.
The distance inequalities below are the norm inequalities since `dist x y = ‖x - y‖`.

Causality passes to these same solution maps at every bounded idempotent projection `P`.
In particular, for a linearly indexed family of bounded truncations satisfying
`(P s).comp (P t) = P (min s t)`, instantiate this conclusion at each `P t`;
idempotence follows by taking `s = t`. No linearity of `G` or `K` is assumed.

Source: the ATLAS incremental small-gain page, deriving the incremental formulation by the
contraction principle from K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction
for Scientists and Engineers*, 2nd ed., Princeton University Press, 2021, electronic edition
v3.0i, §10.5, Theorem 10.4, p. 10-24 (https://fbsbook.org). The book states the input/output
small-gain principle. This formulation is already proved as
`ControlTheory.incremental_small_gain`; the declaration here records the planned statement. -/
theorem_wanted incremental_small_gain {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {G K : X → X} {g k : ℝ≥0}
    (hG : LipschitzWith g G) (hK : LipschitzWith k K) (hgain : g * k < 1) :
    ∃ error output : X → X,
      (∀ r e y, (e = r - K y ∧ y = G e) ↔ (e = error r ∧ y = output r)) ∧
      (∀ r s, dist (error r) (error s) ≤ dist r s / (1 - (g : ℝ) * k)) ∧
      (∀ r s, dist (output r) (output s) ≤ ((g : ℝ) / (1 - (g : ℝ) * k)) * dist r s) ∧
      (∀ P : X →L[ℝ] X, P.comp P = P →
        (∀ x, P (G x) = P (G (P x))) → (∀ x, P (K x) = P (K (P x))) →
        (∀ x, P (error x) = P (error (P x))) ∧ (∀ x, P (output x) = P (output (P x))))

end MathlibExt.Analysis.IncrementalSmallGainWanted
