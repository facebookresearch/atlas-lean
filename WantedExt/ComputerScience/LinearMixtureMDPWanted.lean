/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.ComputerScience.LinearMixtureMDP

/-- The known feature vector aggregated against a value function. -/
noncomputable def featureValue {S A : Type*} {d : ℕ}
    (φ : S → A → S → EuclideanSpace ℝ (Fin d)) (V : S → ℝ) (s : S) (a : A) :
    EuclideanSpace ℝ (Fin d) :=
  ∑' t, V t • φ s a t

/-- Admissibility includes convergence of the feature series implicit in equation (3.3). -/
def IsAdmissible {S A : Type*} {d : ℕ}
    (φ : S → A → S → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ V : S → ℝ, (∀ t, V t ∈ Set.Icc (0 : ℝ) 1) → ∀ s a,
    Summable (fun t => V t • φ s a t) ∧ ‖featureValue φ V s a‖ ≤ 1

/-- A bounded linear mixture model, with a parameter vector for each stage. -/
def IsBounded {S A I : Type*} {d : ℕ} (B : ℝ)
    (r : I → S → A → ℝ) (P : I → S → A → PMF S) : Prop :=
  0 < B ∧ (∀ h s a, r h s a ∈ Set.Icc (0 : ℝ) 1) ∧
    ∃ φ : S → A → S → EuclideanSpace ℝ (Fin d), IsAdmissible φ ∧
      ∃ θ : I → EuclideanSpace ℝ (Fin d), (∀ h, ‖θ h‖ ≤ B) ∧
        ∀ h s a t, (P h s a t).toReal = inner ℝ (φ s a t) (θ h)

/-- Inhomogeneous episodes have a positive horizon and stage-dependent rewards and kernels. -/
def IsEpisodicBounded {S A : Type*} {d : ℕ} (H : ℕ) (B : ℝ)
    (r : Fin H → S → A → ℝ) (P : Fin H → S → A → PMF S) : Prop :=
  0 < H ∧ IsBounded (d := d) B r P

/-- Discounted models use one parameter vector, indexed by `Unit`. -/
def IsDiscountedBounded {S A : Type*} {d : ℕ} (B γ : ℝ)
    (r : S → A → ℝ) (P : S → A → PMF S) : Prop :=
  γ ∈ Set.Ico (0 : ℝ) 1 ∧
    IsBounded (d := d) B (fun (_ : Unit) => r) (fun (_ : Unit) => P)

/-- **Bounded linear mixture MDPs and their value moments.** On a nonempty countable state
space and a nonempty finite action set, the model has deterministic known rewards in `[0,1]`,
an admissible known feature map depending on the next state, and unknown stage parameters of
Euclidean norm at most `B > 0`. Its transition masses are the feature-parameter inner products.
The same representation gives the expectation and second moment of every bounded value
function; variance is their difference with the squared first moment, a generally quadratic
expression in the parameter, rather than a linearity requirement.

Use `I = Fin H`, with `0 < H`, for `IsEpisodicBounded`; use `I = Unit` and
`γ ∈ [0,1)` for `IsDiscountedBounded`, whose parameter is the single vector `θ ()`.
The measurable-singleton assumption expresses the discrete state space. Summability in
`IsAdmissible` explicitly requires the feature series in equation (3.3) to converge on
countably infinite state spaces.

Source: D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for
Linear Mixture Markov Decision Processes", COLT 2021, PMLR 134:4532–4576;
https://arxiv.org/abs/2012.08507v2, Section 3, Definitions 3.1–3.2, equations (3.3) and (5.4). -/
theorem_wanted isBounded_iff_exists_linear_moments {S A I : Type*} {d : ℕ}
    [Countable S] [Nonempty S] [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
    [MeasurableSpace S] [MeasurableSingletonClass S] (B : ℝ)
    (r : I → S → A → ℝ) (P : I → S → A → PMF S) :
    IsBounded (d := d) B r P ↔
      0 < B ∧ (∀ h s a, r h s a ∈ Set.Icc (0 : ℝ) 1) ∧
        ∃ φ : S → A → S → EuclideanSpace ℝ (Fin d), IsAdmissible φ ∧
          ∃ θ : I → EuclideanSpace ℝ (Fin d), (∀ h, ‖θ h‖ ≤ B) ∧
            (∀ h s a t, (P h s a t).toReal = inner ℝ (φ s a t) (θ h)) ∧
            ∀ V : S → ℝ, (∃ C : ℝ, ∀ t, ‖V t‖ ≤ C) → ∀ h s a,
              Summable (fun t => V t • φ s a t) ∧
                (P h s a).expect V = ∑' t, (P h s a t).toReal * V t ∧
                (P h s a).expect V = inner ℝ (featureValue φ V s a) (θ h) ∧
                (P h s a).expect (fun t => (V t) ^ 2) =
                  inner ℝ (featureValue φ (fun t => (V t) ^ 2) s a) (θ h) ∧
                ProbabilityTheory.variance V (P h s a).toMeasure =
                  inner ℝ (featureValue φ (fun t => (V t) ^ 2) s a) (θ h) -
                    (inner ℝ (featureValue φ V s a) (θ h)) ^ 2

end WantedExt.ComputerScience.LinearMixtureMDP
