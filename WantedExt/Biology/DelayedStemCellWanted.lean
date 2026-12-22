/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.DelayedStemCellStability

/-! # Analytic results for the delayed stem-cell model

The extinction claims include the critical equality. The first Hopf crossing
uses the least positive branch-zero delay and the corrected crossing expression.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Lemmas 2.1, 5.2,
Propositions 4.1–4.2 and Theorem 5.1.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace WantedExt.Biology.DelayedStemCellWanted

open Domains.Biology.Dynamics.DelayedStemCells

/-- Every continuous nonnegative history yields a unique nonnegative solution
on the history and forward-time domain. Uniqueness is not asserted for
arbitrary values outside this domain.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Lemma 2.1 and preceding paragraph. -/
theorem_wanted wellPosed (q : Recruitment) (d delay : ℝ) (hd : 0 < d) (ht : 0 ≤ delay)
    (φ : ℝ → ℝ × ℝ) (hc : ContinuousOn φ (Icc (-delay) 0))
    (hp : ∀ t ∈ Icc (-delay) 0, 0 ≤ (φ t).1 ∧ 0 ≤ (φ t).2) :
    ∃ u, Solves q d delay u ∧ EqOn u φ (Icc (-delay) 0) ∧
      ∀ v, Solves q d delay v → EqOn v φ (Icc (-delay) 0) → EqOn u v (Ici (-delay))

/-- Below or at the threshold, extinction attracts every nonnegative history
and is stable. The equality case is not implied by linear spectral stability.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 4.2, Eq. (18). -/
theorem_wanted extinction (q : Recruitment) (d delay : ℝ) (hd : 0 < d) (ht : 0 ≤ delay)
    (h : gain d delay * q.beta 0 ≤ d) :
    Stable q d delay (0, 0) ∧ ∀ u, Solves q d delay u → Tendsto u atTop (𝓝 (0, 0))

/-- Above the threshold, the trivial equilibrium is unstable. The right-hand
slope at zero suffices for the relative nonnegative phase space.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 4.1. -/
theorem_wanted extinction_unstable (q : Recruitment) (d delay : ℝ) (hd : 0 < d)
    (ht : 0 ≤ delay) (hβ : ContDiffOn ℝ 1 q.beta (Ici 0)) (h : d < gain d delay * q.beta 0) :
    ¬ Stable q d delay (0, 0)

/-- Under (H1)–(H2) the imaginary-root regime is exactly the initial interval
ending at its unique `B=−A` boundary. The delay-dependent coefficient uses
the recruitment derivative along the positive branch.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Lemma 5.2. -/
theorem_wanted crossing_regime (q : Recruitment) (d : ℝ) (hd : 0 < d) (h0 : d < q.beta 0)
    (hβ : ContDiffOn ℝ 1 q.beta (Ici 0)) (s N : ℝ → ℝ) (hE : IsEquilibriumBranch q d s N)
    (h1 : AntitoneOn (fun x => x * derivWithin q.beta (Ici 0) x) (Icc 0 (s 0)))
    (h2 : s 0 * derivWithin q.beta (Ici 0) (s 0) < -4 * d) :
    let upper := maxDelay d (q.beta 0)
    let A := fun t => damping q d (s t)
    let B := fun t => delayedCoeff q d t (s t) (N t) (derivWithin q.beta (Ici 0) (s t))
    ∃! cutoff : ℝ, cutoff ∈ Ioo 0 upper ∧ B cutoff = -A cutoff ∧
      ∀ t ∈ Ico 0 upper, B t < -A t ↔ t < cutoff

/-- If the principal branch has no root, the positive equilibrium is locally
asymptotically stable throughout its existence interval. At the smallest
positive principal root it is locally asymptotically stable at all earlier
delays, and the corrected nonzero crossing condition gives Hopf cycles.

Derived here with the first-root convention and Eq. (32)'s corrected mixed
term. The transversality premise uses actual derivatives in the delay, not
an inference that `B` is differentiable from `β ∈ C¹`.

Under (H1), `χ(0)=0` and antitonicity imply that `χ(s)=0` at any positive
`s` on the branch would force `χ=0` on `[0,s]`. The derivative of `β` would
then vanish on `(0,s)`, contradicting strict decrease. Thus `χ(S*)<0`, and
Eq. (21) gives `B<A` everywhere on the positive branch, excluding a zero
characteristic root. Strict decrease without (H1) can allow a zero linear
root; by itself this does not imply nonlinear instability.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Theorem 5.1, Eqs. (21), (32). -/
theorem_wanted stability_and_hopf (q : Recruitment) (d : ℝ) (hd : 0 < d) (h0 : d < q.beta 0)
    (hβ : ContDiffOn ℝ 1 q.beta (Ici 0)) (s N : ℝ → ℝ) (hE : IsEquilibriumBranch q d s N)
    (h1 : AntitoneOn (fun x => x * derivWithin q.beta (Ici 0) x) (Icc 0 (s 0)))
    (h2 : s 0 * derivWithin q.beta (Ici 0) (s 0) < -4 * d) :
    let upper := maxDelay d (q.beta 0)
    let A := fun t => damping q d (s t)
    let B := fun t => delayedCoeff q d t (s t) (N t) (derivWithin q.beta (Ici 0) (s t))
    let C := {t ∈ Ico 0 upper | B t < -A t ∧ t = branchDelay (A t) (B t) 0}
    (C = ∅ → ∀ t ∈ Ico 0 upper, LocallyAsymptoticallyStable q d t (s t, N t)) ∧
    ∀ t, IsLeast C t →
      (∀ u ∈ Ico 0 t, LocallyAsymptoticallyStable q d u (s u, N u)) ∧
      ∀ dA dB, HasDerivAt A dA t → HasDerivAt B dB t →
        crossingNumerator (A t) (B t) dA dB t ≠ 0 →
        HasHopfCycles q d t (frequency (A t) (B t)) (s t, N t)

end WantedExt.Biology.DelayedStemCellWanted
