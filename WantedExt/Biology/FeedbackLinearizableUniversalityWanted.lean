/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Universality of feedback-linearizable circuits -/

@[expose] public section

namespace WantedExt.Biology.FeedbackLinearizableUniversalityWanted

open scoped ContDiff

/-- Jet coordinates for `k` equations with positive orders `n i`. -/
abbrev State (k : ℕ) (n : Fin k → ℕ) := (i : Fin k) → Fin (n i) → ℝ

/-- Drift of the simultaneous integrator chains. -/
def chainDrift (k : ℕ) (n : Fin k → ℕ) (x : State k n) : State k n :=
  fun i j => if h : j.val + 1 < n i then x i ⟨j.val + 1, h⟩ else 0

/-- Each input acts on the last coordinate of its chain. -/
def chainInput (k : ℕ) (n : Fin k → ℕ) (v : Fin k → ℝ) : State k n :=
  fun i j => if j.val + 1 = n i then v i else 0

/-- Global feedback equivalence to simultaneous integrator chains. For one channel,
the invertible input transformation is multiplication by an everywhere nonzero scalar. -/
def IsFeedbackLinearizable (k : ℕ) (n : Fin k → ℕ)
    (f : State k n → State k n) (g : Fin k → State k n → State k n) : Prop :=
  ∃ T : State k n ≃ State k n,
    ∃ α : State k n → (Fin k → ℝ),
      ∃ β : State k n → ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ)),
        ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ T.symm ∧
        ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧
        (∀ x, Function.Bijective (β x)) ∧
        (∀ x, fderiv ℝ T x (f x + ∑ j, α x j • g j x) = chainDrift k n (T x)) ∧
        (∀ x v, fderiv ℝ T x (∑ j, (β x v) j • g j x) = chainInput k n v)

/-- The jet of scalar trajectories on the forward half-line, using right derivatives at zero. -/
noncomputable def jet (k : ℕ) (n : Fin k → ℕ)
    (z : Fin k → ℝ → ℝ) (t : ℝ) : State k n :=
  fun i j => iteratedDerivWithin j.val (z i) (Set.Ici 0) t

/-- For `k` scalar trajectories $z_i$ of orders $n_i$, a map `G` from states to $\mathbb{R}^k$ and
an input `u`: classical solutions on $[0, \infty)$ of the coupled system
$z_i^{(n_i)} = G(\mathrm{jet}\,k\,n\,z)_i + u_i$: at every $t \ge 0$, each derivative of $z_i$ of
order $j < n_i$ has the derivative of order $j + 1$ as its derivative within $[0, \infty)$ (a right
derivative at zero), and the derivative of order $n_i$ at $t$ equals
$G(\mathrm{jet}\,k\,n\,z\,t)_i + u(t)_i$. -/
def IsTargetSolution (k : ℕ) (n : Fin k → ℕ)
    (G : State k n → (Fin k → ℝ)) (u : ℝ → (Fin k → ℝ))
    (z : Fin k → ℝ → ℝ) : Prop :=
  (∀ i (j : Fin (n i)) t, 0 ≤ t →
    HasDerivWithinAt (iteratedDerivWithin j.val (z i) (Set.Ici 0))
      (iteratedDerivWithin (j.val + 1) (z i) (Set.Ici 0) t) (Set.Ici 0) t) ∧
  (∀ i t, 0 ≤ t →
    iteratedDerivWithin (n i) (z i) (Set.Ici 0) t = G (jet k n z t) i + u t i)

/-- Exact emulation from the zero circuit state with an initialization input
vanishing at and after time one. -/
def Emulates (k : ℕ) (n : Fin k → ℕ)
    (f : State k n → State k n) (g : Fin k → State k n → State k n)
    (K : State k n × (Fin k → ℝ) → (Fin k → ℝ))
    (h : State k n → (Fin k → ℝ)) (u u₀ : ℝ → (Fin k → ℝ))
    (z : Fin k → ℝ → ℝ) (x : ℝ → State k n) : Prop :=
  (∀ t, 1 ≤ t → u₀ t = 0) ∧ x 0 = 0 ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt x
    (f (x t) + ∑ j, K (x t, u t + u₀ t) j • g j (x t)) (Set.Ici 0) t) ∧
  (∀ t, 1 ≤ t → ∀ i, h (x t) i = z i t)

/-- A globally feedback-linearizable circuit emulates every smooth input-driven higher-order
system with static smooth feedback and readout chosen before the input and target trajectory.
The auxiliary input vanishes at and after time one; the circuit starts at zero and exactly
reproduces the target thereafter. A single bound function works for the selected trajectories
when inputs and all lower target derivatives are bounded. For each positive bound, smooth
static compensation followed by a bounded `q * tanh` channel preserves the feedback exactly
throughout that range, hence preserves those same trajectories.

The simultaneous-chain formulation covers coupled equations of orders `n i`, with one
memoryless feedback per equation. Its one-channel instance is the scalar theorem for `S_n`.
Solutions are classical on `[0, ∞)`, with right derivatives at zero; inputs are unrestricted
functions for which such a target solution exists. No fading-memory hypothesis is needed.

Source: W. Maass, P. Joshi, E. D. Sontag, "Computational aspects of feedback in neural circuits",
PLoS Computational Biology (2007), Theoretical Analysis, Theorem 1 and the bounded-feedback
paragraph after it, and Methods, "Definition of feedback equivalence", "Definition of the class
S_n", and Corollary 3, https://doi.org/10.1371/journal.pcbi.0020165.

Source: E. D. Sontag, Mathematical Control Theory, second edition (1998),
Definition 5.3.1 and Lemma 5.3.5. -/
public theorem_wanted universality_of_feedback_linearizable_circuits
    (k : ℕ) (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (f : State k n → State k n) (g : Fin k → State k n → State k n)
    (hf : ContDiff ℝ ∞ f) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hlinear : IsFeedbackLinearizable k n f g)
    (G : State k n → (Fin k → ℝ)) (hG : ContDiff ℝ ∞ G) :
    ∃ K : State k n × (Fin k → ℝ) → (Fin k → ℝ),
      ∃ h : State k n → (Fin k → ℝ),
        ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ h ∧
        ∃ B : ℝ → ℝ,
          (∀ c, 0 < c → 0 < B c) ∧
          (∀ c, 0 < c → ∃ q : ℝ, B c < q ∧
            ∃ P : State k n × (Fin k → ℝ) → (Fin k → ℝ),
              ContDiff ℝ ∞ P ∧
              (∀ p i, |q * Real.tanh (P p i)| ≤ q) ∧
              (∀ p, (∀ i, |K p i| ≤ B c) →
                ∀ i, q * Real.tanh (P p i) = K p i)) ∧
          ∀ (u : ℝ → (Fin k → ℝ)) (z : Fin k → ℝ → ℝ),
            IsTargetSolution k n G u z →
            ∃ u₀ : ℝ → (Fin k → ℝ), ∃ x : ℝ → State k n,
              Emulates k n f g K h u u₀ z x ∧
              ∀ c, 0 < c →
                (∀ t, 0 ≤ t → ∀ i, |u t i| ≤ c) →
                (∀ t, 0 ≤ t → ∀ i (j : Fin (n i)), |jet k n z t i j| ≤ c) →
                ∀ t, 0 ≤ t → ∀ i, |K (x t, u t + u₀ t) i| ≤ B c

end WantedExt.Biology.FeedbackLinearizableUniversalityWanted
