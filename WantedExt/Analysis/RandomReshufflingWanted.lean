/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace RandomReshuffling

open scoped ENNReal
open MathlibExt.Probability.FokkerPlanck

/-- Component labels are the integers from `1` through `n`. -/
abbrev Label (n : ℕ) := Set.Icc (1 : ℕ) n

/-- An epoch order maps the zero-based positions bijectively to component labels. -/
abbrev Order (n : ℕ) := Fin n ≃ Label n

/-- The label list read in the order used by one epoch. -/
def orderList (n : ℕ) (σ : Order n) : List ℕ :=
  List.ofFn (fun i => (σ i).val)

/-- The orders strictly preceding an epoch boundary, including the empty history. -/
def orderPrefix (n T : ℕ) (ω : Fin T → Order n) (t : Fin (T + 1)) :
    Fin t.val → Order n :=
  fun j => ω ⟨j.val, by omega⟩

/-- **Random reshuffling epoch iteration.** For differentiable components indexed by
`{1, …, n}`, `n ≥ 1`, the objective is their average. Given `γ > 0`, an initial
point and any `T : ℕ` (including zero), there are deterministic epoch starts and
inner iterates as functions of the order history, and a probability law on those
histories. An epoch starts at its epoch point, subtracts `γ` times the selected
component gradient at each of its `n` positions, and ends at the next epoch point.
Epoch starts depend only on preceding orders.

Each epoch samples `uniformPermutation [1, …, n]`. For every preceding history
of positive probability, each bijection has conditional mass `1 / n!`; the
conditional mass is written as joint mass divided by history mass. Each complete
history has mass `(1 / n!)^T`, so orders may repeat between epochs, while every
label occurs exactly once within an epoch. For `n = 1`, the sole label is `1`
and each epoch is one gradient step.

Source: K. Mishchenko, A. Khaled and P. Richtárik, *Random Reshuffling: Simple
Analysis with Vast Improvements*, arXiv:2006.05988v3, equation (1) and §1.1,
Algorithm 1, p. 2, https://arxiv.org/pdf/2006.05988v3#page=2. -/
theorem_wanted epoch_iteration (n d T : ℕ) (hn : 1 ≤ n)
    (component : Label n → (Fin d → ℝ) → ℝ)
    (hcomponent : ∀ k, Differentiable ℝ (component k))
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x, f x = (n : ℝ)⁻¹ * ∑ k : Label n, component k x)
    (γ : ℝ) (hγ : 0 < γ) (x₀ : Fin d → ℝ) :
    ∃ (epoch : (Fin T → Order n) → Fin (T + 1) → (Fin d → ℝ))
      (inner : (Fin T → Order n) → Fin T → Fin (n + 1) → (Fin d → ℝ))
      (law : PMF (Fin T → Order n)),
      (∀ ω, epoch ω 0 = x₀) ∧
      (∀ ω t, inner ω t 0 = epoch ω t.castSucc) ∧
      (∀ ω t (i : Fin n),
        inner ω t i.succ = inner ω t i.castSucc -
          γ • grad (component (ω t i)) (inner ω t i.castSucc)) ∧
      (∀ ω t, epoch ω t.succ = inner ω t ⟨n, Nat.lt_succ_self n⟩) ∧
      (∀ ω ω' t, orderPrefix n T ω t = orderPrefix n T ω' t → epoch ω t = epoch ω' t) ∧
      (∀ t : Fin T,
        law.map (fun ω => orderList n (ω t)) =
          Cslib.Algorithms.Lean.TimeM.uniformPermutation (List.range' 1 n)) ∧
      (∀ t : Fin T,
        let past := fun ω : Fin T → Order n => orderPrefix n T ω t.castSucc
        ∀ (history : Fin t.val → Order n), 0 < (law.map past) history →
          ∀ σ : Order n,
            (law.map (fun ω => (past ω, ω t))) (history, σ) /
              (law.map past) history = (Nat.factorial n : ℝ≥0∞)⁻¹) ∧
      (∀ ω, law ω = ((Nat.factorial n : ℝ≥0∞)⁻¹) ^ T ∧ 0 < law ω) ∧
      (∀ σ : Order n,
        (orderList n σ).Perm (List.range' 1 n) ∧ (orderList n σ).Nodup) ∧
      (n = 1 → ∀ ω t,
        (ω t ⟨0, by omega⟩).val = 1 ∧
        epoch ω t.succ = epoch ω t.castSucc -
          γ • grad (component ⟨1, le_rfl, hn⟩) (epoch ω t.castSucc))

end RandomReshuffling
