/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AffineCongestionGamePoA

import Mathlib.Tactic

open MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics
  MathlibExt.GameTheory.AffineCongestionGame

/-- For an exact coarse correlated equilibrium (`ε = 0`) the bound is `5/2` times every
profile. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    {R : Type*} [DecidableEq R] [Finite R] (G : CongestionGame ι R S) {a b : R → ℝ}
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) (hdelay : ∀ e n, G.delay e n = a e * n + b e)
    {σ : (∀ i, S i) → ℝ} (hσ : IsCoarseCorrelatedEq G.cost σ 0) (t : ∀ i, S i) :
    ∑ s, σ s * socialCost G.cost s ≤ 5 / 2 * socialCost G.cost t := by
  have h := expected_socialCost_le_of_isCoarseCorrelatedEq (G := G) ha hb hdelay hσ t
  simpa using h

/-- The pure Nash bound `socialCost_le_of_isPureNash_of_affine` (with slope `1` and offset
`0`, the delays of `tightGame`) holds with equality at the equilibrium of `tightGame`. -/
example : socialCost tightGame.cost (fun _ => true) ≤
      5 / 2 * socialCost tightGame.cost (fun _ => false) ∧
    5 / 2 * socialCost tightGame.cost (fun _ => false) ≤
      socialCost tightGame.cost (fun _ => true) := by
  refine ⟨socialCost_le_of_isPureNash_of_affine (G := tightGame) (a := fun _ => 1)
    (b := fun _ => 0) (fun _ => zero_le_one) (fun _ => le_refl 0)
    (fun _ n => by show (n : ℝ) = 1 * n + 0; ring)
    isPureNash_tightGame _, ?_⟩
  rw [tightGame_isPureNash_and_socialCost_eq.2.2]

/-- The bound for coarse correlated equilibria is attained too: the point mass at the
equilibrium of `tightGame` is a coarse correlated equilibrium with expected social cost
`5/2` times the optimum. -/
example :
    IsCoarseCorrelatedEq tightGame.cost (fun s => if s = fun _ => true then 1 else 0) 0 ∧
      ∑ s, (if s = fun _ => true then 1 else 0) * socialCost tightGame.cost s =
        5 / 2 * socialCost tightGame.cost (fun _ => false) := by
  constructor
  · refine ⟨⟨fun s => by by_cases h : s = fun _ => true <;> simp [h], ?_⟩, ?_⟩
    · simp [Finset.sum_ite_eq']
    · intro i a
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        add_zero]
      exact isPureNash_tightGame i a
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact tightGame_isPureNash_and_socialCost_eq.2.2

#print axioms expected_socialCost_le_of_isCoarseCorrelatedEq
#print axioms isPureNash_tightGame
#print axioms socialCost_tightGame_true
#print axioms socialCost_tightGame_false
#print axioms socialCost_tightGame_false_le
#print axioms tightGame_isPureNash_and_socialCost_eq
