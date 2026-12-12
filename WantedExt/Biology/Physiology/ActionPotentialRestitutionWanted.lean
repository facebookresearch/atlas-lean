/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Dynamics.FixedPointStability

namespace WantedExt.Biology.Physiology.ActionPotentialRestitutionWanted

open Set MathlibExt.Dynamics.FixedPointStability

/-- **Action-potential-duration restitution stability criterion.** Let `T > 0` be the pacing
cycle length, and let the restitution curve `f` be continuously differentiable and nondecreasing
on `[0, ∞)`, with values there in `(0, T)`. The beat-to-beat map `F` sends an action-potential
duration `A ∈ [0, T]` to `f (T - A)`. There is exactly one fixed point on `[0, T]`, and it lies
in `(0, T)`, with positive diastolic interval `D = T - A`.

The restitution slope at `D` is the derivative within `[0, ∞)`; at this interior point it
is the ordinary derivative. The derivative of `F` at the fixed point is the negative of this
nonnegative slope. If the slope is less than one, the fixed point is locally asymptotically
stable relative to `[0, T]`. If the slope exceeds one, the multiplier is less than `-1`,
which is linear instability. No claim is made at slope one or about existence of a two-cycle.

Source: J. B. Nolasco and R. W. Dahlen, “A graphic method for the study of alternation in
cardiac action potentials”, *J. Appl. Physiol.* 25 (1968), 191–196,
https://doi.org/10.1152/jappl.1968.25.2.191, for the restitution model and slope criterion,
as reported by E. Cytrynbaum and J. P. Keener, “Stability conditions for the traveling pulse:
Modifying the restitution hypothesis”, *Chaos* 12 (2002), §I, pp. 788–789,
https://doi.org/10.1063/1.1503941. The cited account does not prove the global fixed-point
existence and uniqueness statement under these curve hypotheses or the explicit local
asymptotic stability clause relative to `[0, T]`. -/
public theorem_wanted action_potential_duration_restitution_stability
    (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hmono : MonotoneOn f (Ici 0))
    (hrange : MapsTo f (Ici 0) (Ioo 0 T)) :
    let F := fun A : ℝ => f (T - A)
    ∃ A ∈ Ioo 0 T, F A = A ∧
      (∀ B ∈ Icc 0 T, F B = B → B = A) ∧
      let slope := derivWithin f (Ici 0) (T - A)
      0 ≤ slope ∧ HasDerivAt F (-slope) A ∧
        (slope < 1 → IsLocallyAsymptoticallyStableOn F (Icc 0 T) A) ∧
        (1 < slope → deriv F A < -1)

end WantedExt.Biology.Physiology.ActionPotentialRestitutionWanted
