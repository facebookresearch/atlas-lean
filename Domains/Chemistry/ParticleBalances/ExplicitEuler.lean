/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ParticleBalances.AggregationBreakage

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Positivity of an explicit Euler step

For the finite integer-mass aggregation–breakage balance, the gains and per-particle losses are
nonnegative at a nonnegative state if the kernel and breakage rates are nonnegative and the
active parents have nonnegative daughter coefficients. A nonnegative step size times each
current loss rate must be at most one for the positivity guarantee. The weighted sum of the
same right-hand side, not the step-size bound, determines mass conservation for a nonzero step.

## References

* Sanjeev Kumar and D. Ramkrishna, *On the solution of population balance equations by
  discretization—I. A fixed pivot technique*, Chemical Engineering Science 51(8) (1996),
  1311–1332, §§3.3–3.5, especially the combined balance (43), p. 1319. This module uses the
  integer-mass model without pivot remapping and derives the Euler bound by factoring one step;
  it does not attribute the time-step bound to the paper.
* `Domains.Chemistry.ParticleBalances.AggregationBreakage` provides the shared statewise
  gain and per-particle loss used for both the continuous balance and the Euler step.
-/

open scoped BigOperators

namespace Chemistry.ParticleBalances

/-- **Positivity of an explicit Euler step.** Take real populations `n`, kernel `K`, and
breakage rates `b` on the finite bins `Fin M` of masses `k.val + 1`, all nonnegative.
Daughter coefficients `d k i` must be nonnegative only for active parents (`0 < b i`).
At this state each gain and per-particle loss is nonnegative. For `0 ≤ Δt`, the update is
`(1 - Δt * loss k) * n k + Δt * gain k`, hence it is nonnegative in every bin if
`Δt * loss k ≤ 1` for every `k`. This bound uses the current state and must be checked again at
each step. It is sufficient, not necessary, and exceeding it can give a negative population.

The step preserves the mass-weighted sum exactly when `Δt = 0` or the weighted sum of the same
right-hand side is zero. Positivity requires no kernel symmetry, kernel cutoff, daughter support
or daughter mass identity. A zero step leaves the state unchanged, a zero loss imposes no bound,
and for `M = 0` the pointwise claims are vacuous and both mass sums are zero. No implicit scheme
is covered. The model is the integer-mass version of the gain–loss balance in Kumar and
Ramkrishna (1996), §3.5, equation (43), p. 1319. -/
public theorem aggregation_breakage_euler_nonneg {M : ℕ} (n : Fin M → ℝ)
    (K : Fin M → Fin M → ℝ) (b : Fin M → ℝ) (d : Fin M → Fin M → ℝ) (Δt : ℝ)
    (hn : ∀ k, 0 ≤ n k) (hK : ∀ i j, 0 ≤ K i j) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 < b i → ∀ k, 0 ≤ d k i) (hΔt : 0 ≤ Δt) :
    let gain := aggregationBreakageGain n K b d
    let loss := aggregationBreakageLoss n K b
    let rate := fun k ↦ gain k - loss k * n k
    let next := fun k ↦ n k + Δt * rate k
    let mass := fun k : Fin M ↦ (↑(k.val + 1 : ℕ) : ℝ)
    (∀ k, 0 ≤ gain k ∧ 0 ≤ loss k) ∧
    (∀ k, next k = (1 - Δt * loss k) * n k + Δt * gain k) ∧
    ((∀ k, Δt * loss k ≤ 1) → ∀ k, 0 ≤ next k) ∧
    ((∑ k, mass k * next k) = (∑ k, mass k * n k) ↔
      Δt = 0 ∨ (∑ k, mass k * rate k) = 0) := by
  intro gain loss rate next mass
  have hGain (k : Fin M) : 0 ≤ gain k := by
    change 0 ≤ aggregationBreakageGain n K b d k
    unfold aggregationBreakageGain
    refine add_nonneg (div_nonneg ?_ zero_le_two) (Finset.sum_nonneg ?_)
    · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact mul_nonneg (mul_nonneg (hK i j) (hn i)) (hn j)
      · exact le_rfl
    · intro i _
      rcases (hb i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul, mul_zero]
      · exact mul_nonneg (hd i hi k) (mul_nonneg hi.le (hn i))
  have hLoss (k : Fin M) : 0 ≤ loss k :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK k j) (hn j)) (hb k)
  have hfactor (k : Fin M) : next k = (1 - Δt * loss k) * n k + Δt * gain k := by
    change n k + Δt * (gain k - loss k * n k) = _
    ring
  refine ⟨fun k ↦ ⟨hGain k, hLoss k⟩, hfactor, ?_, ?_⟩
  · intro hstep k
    rw [hfactor]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hstep k)) (hn k)) (mul_nonneg hΔt (hGain k))
  · have hmass : (∑ k, mass k * next k) = (∑ k, mass k * n k) + Δt * (∑ k, mass k * rate k) :=
      calc
        _ = ∑ k, (mass k * n k + Δt * (mass k * rate k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change mass k * (n k + Δt * rate k) = _
          ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hmass, add_eq_left, mul_eq_zero]

end Chemistry.ParticleBalances
