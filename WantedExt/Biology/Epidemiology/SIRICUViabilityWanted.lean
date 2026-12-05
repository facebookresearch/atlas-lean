/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRICUViability

/-!
# Viable and no-effort sets of the SIR model under an ICU constraint

For measurable controls and the absolutely continuous (Carathéodory) trajectories they drive,
the maximal forward invariant, no-effort and viable sets of the SIR model with an intensive-care
capacity `i_M` are the regions below the curves `Γ_A`, `Φ_B` and `Γ_B` of
`Domains.Biology.Epidemiology.SIRICUViability`. The same characterization for trajectories with
right derivatives at every time is proved there (`invariantSet_vaccination`, `noEffortSet_eq`,
`invariantSet_lockdown`, `viableSet_lockdown`, `viableSet_vaccination`).

Sources: M. Della Rossa, L. Freddi and D. Goreac, *Optimality of vaccination for an SIR epidemic
with an ICU constraint*, J. Optim. Theory Appl. 204 (2025), article 8; preprint
arXiv:2407.08425 (v3), Theorem 2.1, Definition 3.4 and Theorem 3.5. F. Avram, L. Freddi and
D. Goreac, *Optimal control of a SIR epidemic with ICU constraints and target objectives*, Appl.
Math. Comput. 418 (2022) 126816; preprint arXiv:2108.10589, Section 2.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SIRICUViabilityWanted

open Domains.Biology.Epidemiology.SIRICUViability

/-- **Viable and no-effort sets of the SIR model under an ICU constraint.** Let `γ > 0`,
`0 < i_M ≤ 1`, `0 < β_* < β` and `v_M ≥ 0`. Consider, from initial states of the triangle
`𝕋 = {(s, i) ∈ ℝ₊² | s + i ≤ 1}`, the absolutely continuous trajectories
(`IsCaratheodoryTrajectory`) of

* vaccination: `s' = -β s i - v(t) s`, `i' = β s i - γ i`, with measurable `v(t) ∈ [0, v_M]`;
* transmission reduction: `s' = -b(t) s i`, `i' = b(t) s i - γ i`, with measurable
  `b(t) ∈ [β_*, β]`.

The viable set (some control keeps `i(t) ≤ i_M` for all `t ≥ 0`), the no-effort set (the
uncontrolled trajectory, `v ≡ 0` resp. `b ≡ β`, does) and the maximal forward invariant set
(every control does) are, with `c = γ / β`:

1. in both models, the maximal forward invariant set and the no-effort set equal
   `{(s, i) ∈ 𝕋 | i ≤ Γ_A(s)}`, where `Γ_A(s) = i_M` for `s ≤ c` and
   `Γ_A(s) = max 0 (i_M - s + c + c log (β s / γ))` for `s > c` (`noEffortBoundary`);
2. under transmission reduction the viable set is `{(s, i) ∈ 𝕋 | i ≤ Φ_B(s)}`, where
   `Φ_B(s) = i_M` for `s ≤ γ / β_*`, `Φ_B(s) = i_M - s + γ/β_* + (γ/β_*) log (β_* s / γ)` for
   `γ / β_* < s < s_M*`, `Φ_B(s) = 0` otherwise, and `s_M*` is the root of the middle expression
   (`lockdownBoundary`, `lockdownThreshold`);
3. under vaccination the viable set is `{(s, i) ∈ 𝕋 | i ≤ Γ_B(s)}`, where `Γ_B(s) = i_M` for
   `s ≤ c` and, for `s > c`, `Γ_B(s)` is the solution `i > 0` of
   `s + i - c - i_M + (v_M/β) log (i / i_M) - c log (β s / γ) = 0`, unique for `v_M > 0`
   (`vaccinationBoundary`; for `v_M = 0` it is `Γ_A`).

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Definition 3.4 and Theorem 3.5;
Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
theorem_wanted viable_and_noEffort_sets {β βmin γ iM vM : ℝ} (hγ : 0 < γ) (hiM : 0 < iM)
    (hiM₁ : iM ≤ 1) (hβmin : 0 < βmin) (hβ : βmin < β) (hvM : 0 ≤ vM) :
    invariantSet (fun v => Measurable v ∧ IsVaccinationControl vM v)
        (IsCaratheodoryTrajectory γ fun _ => β) iM =
      {x | x ∈ triangle ∧ x.2 ≤ noEffortBoundary β γ iM x.1} ∧
    noEffortSet (IsCaratheodoryTrajectory γ fun _ => β) (fun _ => 0) iM =
      {x | x ∈ triangle ∧ x.2 ≤ noEffortBoundary β γ iM x.1} ∧
    invariantSet (fun b => Measurable b ∧ IsLockdownControl βmin β b)
        (fun b => IsCaratheodoryTrajectory γ b fun _ => 0) iM =
      {x | x ∈ triangle ∧ x.2 ≤ noEffortBoundary β γ iM x.1} ∧
    noEffortSet (fun b => IsCaratheodoryTrajectory γ b fun _ => 0) (fun _ => β) iM =
      {x | x ∈ triangle ∧ x.2 ≤ noEffortBoundary β γ iM x.1} ∧
    viableSet (fun b => Measurable b ∧ IsLockdownControl βmin β b)
        (fun b => IsCaratheodoryTrajectory γ b fun _ => 0) iM =
      {x | x ∈ triangle ∧ x.2 ≤ lockdownBoundary βmin γ iM x.1} ∧
    viableSet (fun v => Measurable v ∧ IsVaccinationControl vM v)
        (IsCaratheodoryTrajectory γ fun _ => β) iM =
      {x | x ∈ triangle ∧ x.2 ≤ vaccinationBoundary β γ iM vM x.1}

end WantedExt.Biology.Epidemiology.SIRICUViabilityWanted
