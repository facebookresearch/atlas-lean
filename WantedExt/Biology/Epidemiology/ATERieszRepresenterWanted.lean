/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.RieszRepresenter
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The Riesz representer of the average treatment effect

For a binary treatment `D`, covariates `X` and the law `pr` of `W = (D, X)`, the average treatment
effect functional is the expected contrast `γ ↦ E{γ(1, X) - γ(0, X)}` on `L₂(pr)`. Under overlap,
the function `α₀(d, x) = d / π₀(x) - (1 - d) / (1 - π₀(x))` of the propensity `π₀` is square
integrable exactly when `E[1 / {π₀(X)(1 - π₀(X))}] < ∞`; it then represents the functional in
the sense of `WantedExt.Biology.RieszRepresenterWanted.Represents`, and the augmented
inverse-probability-weighted moment holds. Mean-square continuity of the functional is not
assumed.

## References

* V. Chernozhukov, W. K. Newey and R. Singh, *A simple and general debiased machine learning
  theorem with finite-sample guarantees*, Biometrika 110 (2023), 257–264, Section 3, pp. 259–260.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ATERieszRepresenterWanted

open MeasureTheory
open WantedExt.Biology.RieszRepresenterWanted

/-- **Law of treatment and covariates.** For a binary treatment `D` and covariates `X` on a
probability space `P`, the law of `W = (D, X)` on `Bool × 𝒳`, where `true` is treatment.

Source: V. Chernozhukov, W. K. Newey and R. Singh, Biometrika 110 (2023), 257–264, Section 3,
Example 1, p. 259 (the data `W = (D, V, X)` with a binary treatment `D`). -/
noncomputable def ateLaw {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) (D : Ω → Bool) (X : Ω → 𝒳) : Measure (Bool × 𝒳) :=
  P.map fun ω => (D ω, X ω)

/-- **Treatment contrast.** For a function `γ` of treatment and covariates, the contrast
`m(w, γ) = γ(1, x) - γ(0, x)` at `w = (d, x)`. In the source, under selection on observables, its
expectation at the regression `γ₀(d, x) = E(Y | D = d, X = x)` is the average treatment effect.

Source: V. Chernozhukov, W. K. Newey and R. Singh, Biometrika 110 (2023), 257–264, Section 3,
Example 1, p. 259 (the contrast `γ0(1, V, X) - γ0(0, V, X)`, and the remark that the same
functional without the localization is the classic average treatment effect). -/
def ateContrast {𝒳 : Type*} (γ : Bool × 𝒳 → ℝ) (w : Bool × 𝒳) : ℝ :=
  γ (true, w.2) - γ (false, w.2)

/-- **Riesz representer of the average treatment effect.** For a propensity `π₀`, the function
`α₀(d, x) = d / π₀(x) - (1 - d) / (1 - π₀(x))`, that is `1 / π₀(x)` for the treated and
`-1 / (1 - π₀(x))` for the untreated.

Source: V. Chernozhukov, W. K. Newey and R. Singh, Biometrika 110 (2023), 257–264, Section 3,
p. 260 (the representer of Example 1: the localization times `d/π0(v, x) - (1 - d)/(1 - π0(v, x))`)
and p. 259 (the average treatment effect is Example 1 without the localization). -/
noncomputable def ateRepresenter {𝒳 : Type*} (π₀ : 𝒳 → ℝ) (w : Bool × 𝒳) : ℝ :=
  if w.1 then 1 / π₀ w.2 else -(1 / (1 - π₀ w.2))

/-- **Riesz representer and doubly robust moment of the average treatment effect.** Let `D` be a
binary treatment, `X` covariates and `Y` a square-integrable outcome on a probability space `P`,
with `D` and `X` measurable, and let `pr` be the law of `W = (D, X)` (`ateLaw`). Let `π₀` be a
measurable version of the propensity `P(D = 1 | X)`: `P(D = 1, X ∈ A) = E[π₀(X); X ∈ A]` for every
measurable `A`. Assume overlap, `0 < π₀(X) < 1` almost surely. Then:
1. `α₀` (`ateRepresenter`) is in `L₂(pr)` if and only if `E[1 / {π₀(X)(1 - π₀(X))}] < ∞`;
2. when `α₀ ∈ L₂(pr)`, `E{α₀(W)²} = E[1 / {π₀(X)(1 - π₀(X))}]`, and `α₀` represents the
   functional `γ ↦ E{γ(1, X) - γ(0, X)}` on all of `L₂(pr)` (`ateContrast`, `Represents`);
3. when `α₀ ∈ L₂(pr)` and `γ₀ ∈ L₂(pr)` is the regression of `Y` on `W`, in the form that
   `Y - γ₀(W)` is orthogonal to every `α(W)` with `α ∈ L₂(pr)`, the target
   `θ₀ = E{γ₀(1, X) - γ₀(0, X)}` satisfies, for all `γ, α ∈ L₂(pr)`,
   `θ₀ = E[γ₀(1, X) - γ₀(0, X) + α(W){Y - γ₀(W)}] = E[γ(1, X) - γ(0, X) + α₀(W){Y - γ(W)}]`.

Mean-square continuity, `E{γ(1, X) - γ(0, X)}² ≤ Q̄ [E{γ(W)²}]^q`, is not assumed.

Source: V. Chernozhukov, W. K. Newey and R. Singh, "A simple and general debiased machine
learning theorem with finite-sample guarantees", Biometrika 110 (2023), 257–264,
https://doi.org/10.1093/biomet/asac033, Section 3: Example 1 (p. 259), Lemma 1 and the paragraph
after it ("The condition M̄ < ∞ is enough for the conclusions of Lemma 1 to hold", and the
representer of Example 1) and the doubly robust formulation (p. 260). The source does not state
clause 1 or the value of `E{α₀(W)²}`. -/
theorem_wanted ate_representer_and_aipwMoment
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → Bool) (X : Ω → 𝒳) (hD : Measurable D) (hX : Measurable X)
    (Y : Ω → ℝ) (hY : MemLp Y 2 P)
    (π₀ : 𝒳 → ℝ) (hπ₀ : Measurable π₀)
    (hprop : ∀ A : Set 𝒳, MeasurableSet A →
      P.real {ω | D ω = true ∧ X ω ∈ A} = ∫ ω in X ⁻¹' A, π₀ (X ω) ∂P)
    (hoverlap : ∀ᵐ ω ∂P, 0 < π₀ (X ω) ∧ π₀ (X ω) < 1) :
    (MemLp (ateRepresenter π₀) 2 (ateLaw P D X) ↔
      Integrable (fun ω => 1 / (π₀ (X ω) * (1 - π₀ (X ω)))) P) ∧
    ∀ hα : MemLp (ateRepresenter π₀) 2 (ateLaw P D X),
      (∫ w, ateRepresenter π₀ w ^ 2 ∂ateLaw P D X) =
          ∫ ω, 1 / (π₀ (X ω) * (1 - π₀ (X ω))) ∂P ∧
      Represents (ateLaw P D X) ⊤
        (fun γ w => ateContrast (⇑(γ : Lp ℝ 2 (ateLaw P D X))) w)
        (hα.toLp (ateRepresenter π₀)) ∧
      ∀ γ₀ : Lp ℝ 2 (ateLaw P D X),
        (∀ α : Lp ℝ 2 (ateLaw P D X),
          (∫ ω, α (D ω, X ω) * (Y ω - γ₀ (D ω, X ω)) ∂P) = 0) →
        ∀ γ α : Lp ℝ 2 (ateLaw P D X),
          (∫ w, ateContrast (⇑γ₀) w ∂ateLaw P D X) =
              (∫ ω, ateContrast (⇑γ₀) (D ω, X ω) +
                α (D ω, X ω) * (Y ω - γ₀ (D ω, X ω)) ∂P) ∧
          (∫ w, ateContrast (⇑γ₀) w ∂ateLaw P D X) =
              ∫ ω, ateContrast (⇑γ) (D ω, X ω) +
                ateRepresenter π₀ (D ω, X ω) * (Y ω - γ (D ω, X ω)) ∂P

end WantedExt.Biology.Epidemiology.ATERieszRepresenterWanted
