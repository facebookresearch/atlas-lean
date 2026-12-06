/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.RelClasses

/-! # Feature-based multiple objective fitting of neuron models -/

@[expose] public section

namespace WantedExt.Biology.FeatureBasedFittingWanted

/-- The normalized feature errors $f_j(x) = |F_j(\mathrm{model}(x)) - \mu_j| / \sigma_j$: the
absolute deviation of feature $j$ of the model response at parameter $x$ from the experimental
mean $\mu_j$, in units of the experimental standard deviation $\sigma_j$; a quotient by
$\sigma_j = 0$ is taken to be $0$. -/
noncomputable def featureErrors {Parameter Response : Type*} {M : ℕ}
    (model : Parameter → Response) (feature : Fin M → Response → ℝ)
    (mean sd : Fin M → ℝ) (x : Parameter) (j : Fin M) : ℝ :=
  |feature j (model x) - mean j| / sd j

/-- The Pareto front of an objective map $f$ over a feasible set: the image under $f$ of the
feasible parameters $x$ that are minimal for the componentwise order, that is, every feasible $y$
with $f(y) \le f(x)$ in every component has $f(y) = f(x)$. -/
def paretoFront {Parameter : Type*} {M : ℕ}
    (f : Parameter → Fin M → ℝ) (feasible : Set Parameter) : Set (Fin M → ℝ) :=
  f '' {x | MinimalFor (fun y => y ∈ feasible) f x}

/-- **Normalized errors and Pareto optimality in feature-based fitting.** Feature-based multiple
objective fitting for a fixed experimental stimulus. Parameters are finite real vectors in
`feasible` (in the source, maximal conductances); `model` gives the voltage response, and `feature`
extracts the selected response features. The experimental `mean` and `sd` summarize repeated
recordings. Positive standard deviations are required so the normalization is meaningful and zero
error is equivalent to agreement with the mean.

The normalized errors are minimized separately. Pareto dominance means weak improvement
in every feature and strict improvement in at least one; it is a strict partial order.
Mutually non-dominating vectors either coincide or improve different features. Pareto-optimal
parameters have no feasible dominator, and their objective-vector image is the Pareto front.
The final selection criterion is error strictly below two standard deviations in every feature.

Source: S. Druckmann, Y. Banitt, A. Gidon, F. Schürmann, H. Markram, and I. Segev,
"A novel multiple objective optimization framework for constraining conductance-based neuron
models by experimental data", Frontiers in Neuroscience 1 (2007), Methods, Eqs. 1–3 and
"Feature-based error functions", and Results (Fig. 5) and Discussion for the two-standard-deviation
criterion, https://doi.org/10.3389/neuro.01.1.1.001.2007. -/
public theorem_wanted featureBasedFitting_spec (d M : ℕ) (Response : Type*)
    (model : (Fin d → ℝ) → Response) (feature : Fin M → Response → ℝ)
    (mean sd : Fin M → ℝ) (hsd : ∀ j, 0 < sd j) (feasible : Set (Fin d → ℝ)) :
    let f := featureErrors model feature mean sd
    (∀ x j, f x j = |feature j (model x) - mean j| / sd j ∧ 0 ≤ f x j) ∧
    (∀ x, (∀ j, f x j = 0) ↔ ∀ j, feature j (model x) = mean j) ∧
    (∀ x₁ x₂, f x₁ < f x₂ ↔
      (∀ j, f x₁ j ≤ f x₂ j) ∧ ∃ k, f x₁ k < f x₂ k) ∧
    IsStrictOrder (Fin d → ℝ) (InvImage (· < ·) f) ∧
    (∀ x₁ x₂, (¬ f x₁ < f x₂ ∧ ¬ f x₂ < f x₁) ↔
      f x₁ = f x₂ ∨ ((∃ j, f x₁ j < f x₂ j) ∧ ∃ k, f x₂ k < f x₁ k)) ∧
    (∀ x, MinimalFor (fun y => y ∈ feasible) f x ↔
      x ∈ feasible ∧ ∀ y ∈ feasible, ¬ f y < f x) ∧
    (paretoFront f feasible =
      {v | ∃ x ∈ feasible, f x = v ∧ ∀ y ∈ feasible, ¬ f y < f x}) ∧
    (∀ x, (x ∈ feasible ∧ ∀ j, f x j < 2) ↔
      x ∈ feasible ∧ ∀ j, |feature j (model x) - mean j| < 2 * sd j)

end WantedExt.Biology.FeatureBasedFittingWanted
