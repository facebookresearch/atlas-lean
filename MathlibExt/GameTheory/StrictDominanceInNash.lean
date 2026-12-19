/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashSupport
public import MathlibExt.GameTheory.MixedStrategyDominance

@[expose] public section

/-! # Strictly dominated actions in Nash equilibria

A pure Nash equilibrium cannot use an action strictly dominated by another action. In a finite
normal-form game, strict domination by a mixture gives the dominated action weight zero at every
mixed Nash equilibrium. The mixed proof extends a strict comparison at pure opponent profiles to
independent mixed opponent profiles using the existing affine expected-payoff identity.
-/

namespace MathlibExt.GameTheory.StrategicGame

open Convexity MixedNashExistence
open scoped BigOperators

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι]

/-- A **strictly dominated action is excluded from pure Nash equilibrium**: a pure unilateral
alternative that strictly improves the payoff against every opponent profile also improves it
at the purported equilibrium. -/
theorem ne_of_isNash_of_strictlyDominated (G : StrategicGame ι A) {s : ∀ j, A j}
    (hn : G.IsNash s) (i : ι) (a b : A i)
    (h : ∀ p, G.payoff i (Function.update p i a) < G.payoff i (Function.update p i b)) :
    s i ≠ a := by
  intro hs
  have hlt := h s
  rw [← hs, Function.update_eq_self] at hlt
  exact ((G.isNash_iff_not_lt_update s).mp hn i b) hlt

variable [Fintype ι] [∀ j, Fintype (A j)]

private theorem sum_weight_mul_lt {X : Type*} [Fintype X] (w : StdSimplex ℝ X)
    {f g : X → ℝ} (h : ∀ a, f a < g a) :
    (∑ a, w.weights a * f a) < ∑ a, w.weights a * g a := by
  classical
  have hpos : ∃ a, 0 < w.weights a := by
    by_contra hh
    have hz (a : X) : w.weights a = 0 :=
      le_antisymm (le_of_not_gt fun ha => hh ⟨a, ha⟩) (w.weights_nonneg a)
    simpa [hz] using w.total_of_fintype
  obtain ⟨a, ha⟩ := hpos
  exact Finset.sum_lt_sum
    (fun b _ => mul_le_mul_of_nonneg_left (h b).le (w.weights_nonneg b))
    ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left (h a) ha⟩

private theorem expectedPayoff_pureProfile (u : ι → (∀ j, A j) → ℝ)
    (s : ∀ j, A j) (i : ι) :
    expectedPayoff u (fun j => StdSimplex.single (s j)) i = u i s := by
  classical
  rw [expectedPayoff, Finset.sum_eq_single s]
  · simp [StdSimplex.weights_single]
  · intro p _ hp
    have hne : ∃ j, p j ≠ s j := by
      by_contra h
      apply hp
      funext j
      by_contra hj
      exact h ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hne
    have hz : (∏ k, (StdSimplex.single (s k)).weights (p k)) = (0 : ℝ) :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [StdSimplex.weights_single, Ne.symm hj])
    rw [hz, zero_mul]
  · simp

omit [Fintype ι] [∀ j, Fintype (A j)] in
private theorem updatedPureProfile (s : ∀ j, A j) (i : ι) (a : A i) :
    Function.update (fun j => StdSimplex.single (R := ℝ) (s j)) i (StdSimplex.single a) =
      fun j => StdSimplex.single (Function.update s i a j) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj]

private theorem expectedPayoff_update_lt (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (r q : StdSimplex ℝ (A i)) (a : A i)
    (h : ∀ p : ∀ j, A j,
      expectedPayoff u (Function.update (fun j => StdSimplex.single (p j)) i r) i <
        expectedPayoff u (Function.update (fun j => StdSimplex.single (p j)) i q) i)
    (σ : ∀ j, StdSimplex ℝ (A j)) :
    expectedPayoff u (Function.update σ i r) i <
      expectedPayoff u (Function.update σ i q) i := by
  classical
  have step : ∀ t : Finset ι, ∀ y : ∀ j, StdSimplex ℝ (A j),
      (∀ j ∉ t, ∃ b, y j = StdSimplex.single b) →
      expectedPayoff u (Function.update y i r) i <
        expectedPayoff u (Function.update y i q) i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro y hy
      choose p hp using fun j => hy j (by simp)
      have heq : y = fun j => StdSimplex.single (p j) := funext hp
      simpa only [heq] using h p
    | @insert j t hj ih =>
      intro y hy
      have hp (b : A j) : ∀ k ∉ t,
          ∃ c, Function.update y j (StdSimplex.single b) k = StdSimplex.single c := by
        intro k hk
        by_cases hkj : k = j
        · subst k
          exact ⟨b, Function.update_self j _ _⟩
        · rw [Function.update_of_ne hkj]
          exact hy k (by simp [hkj, hk])
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_idem] using ih _ (hp a)
      · have lin (c : StdSimplex ℝ (A i)) :
            expectedPayoff u (Function.update y i c) i =
              ∑ b, (y j).weights b * expectedPayoff u
                (Function.update (Function.update y j (StdSimplex.single b)) i c) i := by
          have hc : Function.update (Function.update y i c) j (y j) =
              Function.update y i c := by
            rw [← Function.update_of_ne hji c y, Function.update_eq_self]
          conv_lhs => rw [← hc, expectedPayoff_update_eq_sum_update_single]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Function.update_comm (Ne.symm hji)]
        rw [lin r, lin q]
        exact sum_weight_mul_lt (y j) fun b => ih _ (hp b)
  exact step Finset.univ σ (by simp)

/-- In a finite game, a **strictly dominated action has zero weight at mixed Nash equilibrium**.
The dominator may be any mixed strategy that strictly improves on the action against every
pure opponent profile. -/
theorem weight_eq_zero_of_isMixedNash_of_isStrictlyDominatedByMixed
    (G : StrategicGame ι A) {σ : ∀ j, StdSimplex ℝ (A j)}
    (hn : IsMixedNash G.payoff σ) (i : ι) (a : A i) (q : StdSimplex ℝ (A i))
    (hd : G.IsStrictlyDominatedByMixed i a q) : (σ i).weights a = 0 := by
  classical
  by_contra hw
  have hlt := expectedPayoff_update_lt G.payoff i (StdSimplex.single a) q a (by
    intro p
    rw [updatedPureProfile, expectedPayoff_pureProfile, expectedPayoff_update_eq_sum]
    simp only [pureExpectedPayoff, updatedPureProfile, expectedPayoff_pureProfile]
    have h := hd p (fun _ _ => Set.mem_univ _)
    simpa only [mul_neg, Finset.sum_neg_distrib, neg_lt_neg_iff] using h) σ
  have heq := hn.pureExpectedPayoff_eq (i := i) (a := a) hw
  rw [pureExpectedPayoff] at heq
  exact (not_lt_of_ge (hn i q)) (heq ▸ hlt)

end MathlibExt.GameTheory.StrategicGame
