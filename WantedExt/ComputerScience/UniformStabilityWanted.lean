/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.DeletionStability

@[expose] public section

open MeasureTheory Real

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Uniform deletion stability implies high-probability generalization.** For `m = n + 1`
i.i.d. examples with law `ν`, deletion stability `β` bounds the population risk by the empirical
risk plus `2β + (4mβ + M)√(log(1/δ)/(2m))`, with probability at least `1 - δ`. The leave-one-out
bound has offset `β` and the same concentration term. These are separate probability bounds.
The shorter learner accepts the empty sample when `n = 0`; its leave-one-out loss is evaluated
on the held-out example. The fitted loss profiles at both sizes are jointly measurable and
bounded in `[0, M]`, making explicit the bounded-loss and measurability assumptions. The
ordered-sample formulation also permits order-sensitive deterministic learners.

Source: O. Bousquet and A. Elisseeff, *Stability and Generalization*, JMLR 2 (2002),
Definition 6 (p. 504), Theorem 12, inequalities (11)–(12) (p. 507).
https://www.jmlr.org/papers/volume2/bousquet02a/bousquet02a.pdf -/
theorem_wanted uniformStability_highProbability_generalization
    {Z H : Type*} [MeasurableSpace Z] {n : ℕ} {L : H → Z → ℝ}
    {A : (Fin (n + 1) → Z) → H} {B : (Fin n → Z) → H} {β M : ℝ}
    (hstab : IsDeletionStable L A B β) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hmeas : Measurable fun p : (Fin (n + 1) → Z) × Z => L (A p.1) p.2)
    (hmeas' : Measurable fun p : (Fin n → Z) × Z => L (B p.1) p.2)
    (hbound : ∀ S z, L (A S) z ∈ Set.Icc 0 M)
    (hbound' : ∀ T z, L (B T) z ∈ Set.Icc 0 M)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let m : ℝ := (n + 1 : ℕ)
    let t := (4 * m * β + M) * √(log (1 / δ) / (2 * m))
    let P := Measure.pi fun _ : Fin (n + 1) => ν
    (1 - δ ≤ P.real {S | risk L ν (A S) ≤ empiricalRisk L S (A S) + 2 * β + t}) ∧
    (1 - δ ≤ P.real {S | risk L ν (A S) ≤ leaveOneOutRisk L B S + β + t})

end CSLibExt.MachineLearning.GeneralizationBounds
