/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smoothness for approximate correlated equilibria

A switching function may choose a different deviation for each recommended action. We bound
its total expected gain by an additive error `ε i` for player `i`. This differs from bounding
separately the gain on each recommendation event. At zero error the two formulations coincide.

The extension theorem uses only constant switching functions: against any comparison profile,
sum the deviation inequalities and apply smoothness under the expectation. The cost bound
therefore contains the sum of the players' errors, divided by `1 - μ`. The exact correlated
and mixed Nash cases follow with zero error.

## References

* T. Roughgarden, "Intrinsic robustness of the price of anarchy", J. ACM 62(5) (2015),
  Article 32, Definition 2.1, §3.1 and Theorem 3.2. We retain separate additive errors in
  its expectation argument; the approximate equilibria in §4.1 of the paper use a
  multiplicative convention instead.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CorrelatedEquilibrium

open Finset NoRegretDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]

/-- An approximate correlated equilibrium with errors `ε i` is a probability distribution `ψ`
on strategy profiles such that, for every player `i` and switching function `f : S i → S i`,
replacing the recommended action `s i` by `f (s i)` lowers that player's expected cost by at
most `ε i`. -/
def IsSwitchingCorrelatedEq (cost : ι → (∀ i, S i) → ℝ) (ψ : (∀ i, S i) → ℝ)
    (ε : ι → ℝ) : Prop :=
  IsDistribution ψ ∧ ∀ i (f : S i → S i),
    ∑ s, ψ s * cost i s ≤ (∑ s, ψ s * cost i (Function.update s i (f (s i)))) + ε i

/-- In a `(λ, μ)`-smooth cost-minimization game with `μ < 1`, every approximate correlated
equilibrium with additive switching errors `ε i` has expected social cost at most
`(λ * C(t) + ∑ i, ε i) / (1 - μ)`, for every comparison profile `t` of social cost `C(t)`. -/
theorem IsSwitchingCorrelatedEq.expected_socialCost_le {cost : ι → (∀ i, S i) → ℝ}
    {ψ : (∀ i, S i) → ℝ} {ε : ι → ℝ} {lam mu : ℝ} (hψ : IsSwitchingCorrelatedEq cost ψ ε)
    (hsm : IsSmooth cost lam mu) (hmu : mu < 1) (t : ∀ i, S i) :
    ∑ s, ψ s * socialCost cost s ≤ (lam * socialCost cost t + ∑ i, ε i) / (1 - mu) := by
  have hdev : ∑ s, ψ s * socialCost cost s ≤
      (∑ s, ψ s * ∑ i, cost i (Function.update s i (t i))) + ∑ i, ε i := by
    simp only [socialCost, mul_sum]
    rw [sum_comm (s := univ) (t := univ),
      sum_comm (s := univ) (t := univ) (f := fun s i => ψ s * cost i (Function.update s i (t i))),
      ← sum_add_distrib]
    exact sum_le_sum fun i _ => hψ.2 i (fun _ => t i)
  have hsm' : ∑ s, ψ s * ∑ i, cost i (Function.update s i (t i)) ≤
      lam * socialCost cost t + mu * ∑ s, ψ s * socialCost cost s := by
    calc
      _ ≤ ∑ s, ψ s * (lam * socialCost cost t + mu * socialCost cost s) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsm s t) (hψ.1.1 s)
      _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hψ.1.2, one_mul, mul_sum]
        congr 1
        exact sum_congr rfl fun s _ => by ring
  apply (le_div_iff₀ (sub_pos.mpr hmu)).2
  linarith

variable [∀ i, DecidableEq (S i)]

/-- A probability distribution on profiles is an approximate correlated equilibrium with all
switching errors zero iff it is a correlated equilibrium: no player can gain in expectation
from deviating to another action on any one recommendation event. -/
theorem isSwitchingCorrelatedEq_zero_iff {cost : ι → (∀ i, S i) → ℝ} {ψ : (∀ i, S i) → ℝ} :
    IsSwitchingCorrelatedEq cost ψ (fun _ => 0) ↔ IsCorrelatedEq cost ψ 0 := by
  constructor
  · intro h
    refine ⟨h.1, fun i j k => ?_⟩
    let f : S i → S i := fun a => if a = j then k else a
    have hgap : ∑ s, ψ s * switchGain cost i j k s =
        (∑ s, ψ s * cost i s) - ∑ s, ψ s * cost i (Function.update s i (f (s i))) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sub]
      by_cases hsj : s i = j <;> simp [switchGain, f, hsj]
    rw [hgap]
    linarith [h.2 i f]
  · intro h
    refine ⟨h.1, fun i f => ?_⟩
    have hgap : (∑ s, ψ s * cost i s) - ∑ s, ψ s * cost i (Function.update s i (f (s i))) =
        ∑ j : S i, ∑ s, ψ s * switchGain cost i j (f j) s := by
      rw [sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sub, ← mul_sum]
      simp [switchGain]
    have hsum : ∑ j : S i, ∑ s, ψ s * switchGain cost i j (f j) s ≤ 0 :=
      sum_nonpos fun j _ => h.2 i j (f j)
    linarith

/-- In a `(λ, μ)`-smooth cost-minimization game with `μ < 1`, every correlated equilibrium has
expected social cost at most `λ / (1 - μ)` times the social cost of any comparison profile. -/
theorem IsCorrelatedEq.expected_socialCost_le_of_isSmooth {cost : ι → (∀ i, S i) → ℝ}
    {ψ : (∀ i, S i) → ℝ} {lam mu : ℝ} (hψ : IsCorrelatedEq cost ψ 0)
    (hsm : IsSmooth cost lam mu) (hmu : mu < 1) (t : ∀ i, S i) :
    ∑ s, ψ s * socialCost cost s ≤ lam / (1 - mu) * socialCost cost t := by
  have h := (isSwitchingCorrelatedEq_zero_iff.mpr hψ).expected_socialCost_le hsm hmu t
  simpa [div_mul_eq_mul_div] using h

/-- Suppose independent mixed strategies form a Nash equilibrium in a `(λ, μ)`-smooth
cost-minimization game with `μ < 1`: under their product distribution no player can lower
its expected cost by switching to a pure strategy. The expected social cost under that
product distribution is at most `λ / (1 - μ)` times the social cost of any comparison
profile. -/
theorem expected_socialCost_le_of_mixedNash {cost : ι → (∀ i, S i) → ℝ} {σ : ∀ i, S i → ℝ}
    {lam mu : ℝ} (hσ0 : ∀ i a, 0 ≤ σ i a) (hσ1 : ∀ i, ∑ a, σ i a = 1)
    (hnash : ∀ i a, ∑ s, productDist σ s * cost i s ≤ pureCost cost σ i a)
    (hsm : IsSmooth cost lam mu) (hmu : mu < 1) (t : ∀ i, S i) :
    ∑ s, productDist σ s * socialCost cost s ≤ lam / (1 - mu) * socialCost cost t :=
  (isCorrelatedEq_productDist hσ0 hσ1 hnash).expected_socialCost_le_of_isSmooth hsm hmu t

end MathlibExt.GameTheory.CorrelatedEquilibrium
