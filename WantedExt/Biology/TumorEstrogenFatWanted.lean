/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace WantedExt.Biology.TumorEstrogenFatWanted

/-- A forward solution of the tumor–estrogen–fat initial-value problem. Time is measured in
days; `T`, `E`, and `F` are tumor volume, intratumoral estrogen concentration, and adjacent fat
volume. Derivatives are taken within `[0, ∞)`, hence from the right at zero. -/
def IsSolution (k₁ a₁ m₁ r μ α T₀ E₀ F₀ : ℝ) (T E F : ℝ → ℝ) : Prop :=
  T 0 = T₀ ∧ E 0 = E₀ ∧ F 0 = F₀ ∧
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt T (k₁ * E t / (a₁ + E t) * T t * (1 - m₁ * T t)) (Set.Ici 0) t ∧
      HasDerivWithinAt E (r * F t - μ * E t) (Set.Ici 0) t ∧
      HasDerivWithinAt F (-α * T t * F t) (Set.Ici 0) t

/-- **Global existence, uniqueness, nonnegativity, and bounds for the tumor–estrogen–fat
model of ER-positive breast cancer.** With all six parameters positive and nonnegative
initial data, there is a unique solution on `[0, ∞)`. All three components stay nonnegative
and bounded, fat never exceeds `F₀`, tumor volume never exceeds `max T₀ (1 / m₁)`, and the
estrogen limsup at infinity is at most `r * F₀ / μ`. Uniqueness compares solutions only at
nonnegative times, since their values at negative times are unconstrained. Diet enters only
through the initial fat volume `F₀`.

The uniform tumor bound is the corrected bound: the source's printed comparison (2.5) is
invalid above carrying capacity, and its stronger tumor asymptotic bound need not hold.

Sources: T. Akman et al., "Modeling of mouse experiments suggests that optimal anti-hormonal
treatment for breast cancer is diet-dependent", arXiv:2301.10553 (2023), Sections 2.2 (model)
and 2.3 (Proposition 1), https://doi.org/10.48550/arXiv.2301.10553; published as "Modeling of
Mouse Experiments Suggests that Optimal Anti-Hormonal Treatment for Breast Cancer is
Diet-Dependent", Bulletin of Mathematical Biology 86 (2024), 42,
https://doi.org/10.1007/s11538-023-01253-1. -/
theorem_wanted exists_unique_nonneg_bounded
    (k₁ a₁ m₁ r μ α T₀ E₀ F₀ : ℝ)
    (hk₁ : 0 < k₁) (ha₁ : 0 < a₁) (hm₁ : 0 < m₁)
    (hr : 0 < r) (hμ : 0 < μ) (hα : 0 < α)
    (hT₀ : 0 ≤ T₀) (hE₀ : 0 ≤ E₀) (hF₀ : 0 ≤ F₀) :
    ∃ T E F : ℝ → ℝ,
      IsSolution k₁ a₁ m₁ r μ α T₀ E₀ F₀ T E F ∧
      (∀ T' E' F' : ℝ → ℝ,
        IsSolution k₁ a₁ m₁ r μ α T₀ E₀ F₀ T' E' F' →
          ∀ t : ℝ, 0 ≤ t → T' t = T t ∧ E' t = E t ∧ F' t = F t) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ T t ∧ 0 ≤ E t ∧ 0 ≤ F t) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |T t| ≤ M ∧ |E t| ≤ M ∧ |F t| ≤ M) ∧
      (∀ t : ℝ, 0 ≤ t → F t ≤ F₀) ∧
      (∀ t : ℝ, 0 ≤ t → T t ≤ max T₀ (1 / m₁)) ∧
      Filter.limsup E Filter.atTop ≤ r * F₀ / μ

end WantedExt.Biology.TumorEstrogenFatWanted
