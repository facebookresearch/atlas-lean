/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Notation
public import MathlibExt.Probability.Causality.AugmentedIPW.Score
public import MathlibExt.Probability.Causality.CausalIdentification

/-! # Treatment-effect variable importance measures -/

@[expose] public section

namespace WantedExt.Biology.TreatmentEffectVariableImportanceWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality (aipwScore observed)

/-- Mean squared error of predicting the individual treatment effect `Δ` with a
random-variable predictor `g`: `E[(Δ - g) ^ 2]`. For a covariate function `f`,
`L{f}` is `predRisk μ Δ (f ∘ X)`. The Bochner integral is `0` when `(Δ - g) ^ 2` is not
integrable. -/
noncomputable def predRisk {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Δ g : Ω → ℝ) : ℝ :=
  ∫ ω, (Δ ω - g ω) ^ 2 ∂μ

/-- The conditional average treatment effect as a random variable:
`E[Y₁ - Y₀ | X]`, the conditional expectation of the individual effect given
the covariate sigma-algebra; as for every conditional expectation, it is `0` when
`Y₁ - Y₀` is not integrable. -/
noncomputable def cateRV {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (μ : Measure Ω) (Y₁ Y₀ : Ω → ℝ) (X : Ω → Fin p → ℝ) : Ω → ℝ :=
  μ[Y₁ - Y₀ | MeasurableSpace.comap X inferInstance]

/-- The subgroup-averaged effect given covariates outside `s`: `E[Y₁ - Y₀ | X_{-s}]`.
Coordinates in `s` are masked to `0`, so the sigma-algebra sees only `X_{-s}`; it is `0` when
`Y₁ - Y₀` is not integrable. -/
noncomputable def cateSubRV {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (μ : Measure Ω) (Y₁ Y₀ : Ω → ℝ) (X : Ω → Fin p → ℝ)
    (s : Finset (Fin p)) : Ω → ℝ :=
  μ[Y₁ - Y₀ |
    MeasurableSpace.comap
      (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
      inferInstance]

/-- The unscaled treatment-effect variable importance of `X_s`:
`Θ_s = L{τ_s} - L{τ}`, the excess risk of the subgroup-averaged predictor over
the CATE predictor. -/
noncomputable def teVIM {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (μ : Measure Ω) (Y₁ Y₀ : Ω → ℝ) (X : Ω → Fin p → ℝ)
    (s : Finset (Fin p)) : ℝ :=
  predRisk μ (Y₁ - Y₀) (cateSubRV μ Y₁ Y₀ X s) -
    predRisk μ (Y₁ - Y₀) (cateRV μ Y₁ Y₀ X)

/-- The scaled share `Ψ_s` of effect heterogeneity explained by `X_s` beyond
`X_{-s}`: `none` when `Var[τ(X)] = 0`, since the source leaves `Ψ_s` undefined
for a treatment effect constant in `X`, and otherwise
`some (Θ_s / Var[τ(X)])`. The unscaled `Θ_s` needs no such restriction. `Var` is the
`ProbabilityTheory.variance`, which is `0` for a random variable that is not square
integrable, so `none` is also returned then. -/
noncomputable def teVIMscaled {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (μ : Measure Ω) (Y₁ Y₀ : Ω → ℝ) (X : Ω → Fin p → ℝ)
    (s : Finset (Fin p)) : Option ℝ :=
  if Var[cateRV μ Y₁ Y₀ X; μ] = 0 then none
  else some (teVIM μ Y₁ Y₀ X s / Var[cateRV μ Y₁ Y₀ X; μ])

/-- **Treatment-effect variable importance (TE-VIM).** Let `Y` be a real outcome,
`A` a binary (`0`/`1`) treatment, `X` covariates in `ℝ ^ p`, and `Y₁, Y₀`
potential outcomes on a standard Borel probability space. Assume consistency
(`Y = observed {A = 1} Y₀ Y₁` a.e.: `Y₁` where `A = 1`, `Y₀` elsewhere), conditional exchangeability
(`Y₁, Y₀` each conditionally independent of `A` given `X`), positivity
(`0 < π(X) < 1` a.e. with `π ∘ X = E[A | X]`), square-integrable potential
outcomes, and that `oreg a` and the propensity regression recover the
corresponding conditional expectations. Then the CATE `τ(X) = E[Y₁ - Y₀ | X]`
equals `oreg 1 - oreg 0` a.e. (identified); the subgroup effect
`τ_s(X) = E[Y₁ - Y₀ | X_{-s}]` equals `E[τ(X) | X_{-s}]`; every
square-integrable `f` satisfies the risk decomposition
`L{f} = E[(τ(X) - f(X)) ^ 2] + E[var(Y₁ - Y₀ | X)]` with an `f`-free second
term; `Θ_s = E[(τ(X) - τ_s(X)) ^ 2] = Var[τ(X)] - Var[τ_s(X)] ≥ 0` and equals its
observable regression functional (identified); `Θ_univ = Var[τ(X)]`; when
`Var[τ(X)] > 0` the scaled share is defined with `Ψ_s ∈ [0, 1]` (as `some v`);
when `Var[τ(X)] = 0` the scaled `Ψ_s` is undefined (`none`) while the unscaled
`Θ_s = 0` with no extra hypothesis; and the doubly robust pseudo-outcome, the AIPW score
`φ = aipwScore {A = 1} X Y π μ(0, ·) μ(1, ·)`, satisfies `E[φ | X] = τ(X)` and
`E[φ | X_{-s}] = τ_s(X)` a.e., so both effects can be learned by regressing `φ` on `X` and
`X_{-s}`.

Standard Borel sample space, measurability, and the `X_{-s}` masking are
formalization choices backing the source conditions.

Source: O. Hines, K. Diaz-Ordaz and S. Vansteelandt, "Variable importance
measures for heterogeneous causal effects", Biometrics 81(4) (2025), ujaf140,
https://doi.org/10.1093/biomtc/ujaf140. Section 1 (decomposition of `L{f}` and
definition of `Θ_s`), Section 2 (identification, DR-learner identities). -/
public theorem_wanted treatmentEffectVariableImportance
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin p → ℝ) (A Y Y₁ Y₀ : Ω → ℝ)
    (pscore : (Fin p → ℝ) → ℝ) (oreg : ℝ → (Fin p → ℝ) → ℝ)
    (s : Finset (Fin p))
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y)
    (hY₁ : Measurable Y₁) (hY₀ : Measurable Y₀)
    (hAbin : ∀ᵐ ω ∂μ, A ω = 0 ∨ A ω = 1)
    (hcons : Y =ᵐ[μ] observed {ω | A ω = 1} Y₀ Y₁)
    (hexch₁ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
      Y₁ A μ)
    (hexch₀ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
      Y₀ A μ)
    (hY₁₂ : MemLp Y₁ 2 μ) (hY₀₂ : MemLp Y₀ 2 μ)
    (hpscore : Measurable pscore)
    (hπdef : (fun ω => pscore (X ω)) =ᵐ[μ]
      μ[A | MeasurableSpace.comap X inferInstance])
    (hpos : ∀ᵐ ω ∂μ, 0 < pscore (X ω) ∧ pscore (X ω) < 1)
    (horeg : ∀ a, Measurable (oreg a))
    (hμdef : (fun ω => oreg (A ω) (X ω)) =ᵐ[μ]
      μ[Y | MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance]) :
    (cateRV μ Y₁ Y₀ X =ᵐ[μ] fun ω => oreg 1 (X ω) - oreg 0 (X ω)) ∧
    (cateSubRV μ Y₁ Y₀ X s =ᵐ[μ]
      μ[cateRV μ Y₁ Y₀ X |
        MeasurableSpace.comap
          (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
          inferInstance]) ∧
    (∀ f : (Fin p → ℝ) → ℝ, Measurable f → MemLp (fun ω => f (X ω)) 2 μ →
      predRisk μ (Y₁ - Y₀) (fun ω => f (X ω)) =
        (∫ ω, (cateRV μ Y₁ Y₀ X ω - f (X ω)) ^ 2 ∂μ) +
          μ[Var[Y₁ - Y₀; μ | MeasurableSpace.comap X inferInstance]]) ∧
    (teVIM μ Y₁ Y₀ X s =
      ∫ ω, (cateRV μ Y₁ Y₀ X ω - cateSubRV μ Y₁ Y₀ X s ω) ^ 2 ∂μ) ∧
    (teVIM μ Y₁ Y₀ X s =
      Var[cateRV μ Y₁ Y₀ X; μ] - Var[cateSubRV μ Y₁ Y₀ X s; μ]) ∧
    (0 ≤ teVIM μ Y₁ Y₀ X s) ∧
    (teVIM μ Y₁ Y₀ X s =
      Var[fun ω => oreg 1 (X ω) - oreg 0 (X ω); μ] -
        Var[μ[fun ω => oreg 1 (X ω) - oreg 0 (X ω) |
          MeasurableSpace.comap
            (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
            inferInstance]; μ]) ∧
    (teVIM μ Y₁ Y₀ X Finset.univ = Var[cateRV μ Y₁ Y₀ X; μ]) ∧
    (0 < Var[cateRV μ Y₁ Y₀ X; μ] →
      ∃ v : ℝ, teVIMscaled μ Y₁ Y₀ X s = some v ∧ 0 ≤ v ∧ v ≤ 1) ∧
    (Var[cateRV μ Y₁ Y₀ X; μ] = 0 →
      teVIMscaled μ Y₁ Y₀ X s = none ∧ teVIM μ Y₁ Y₀ X s = 0) ∧
    (μ[aipwScore {ω | A ω = 1} X Y pscore (oreg 0) (oreg 1) |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      cateRV μ Y₁ Y₀ X) ∧
      (μ[aipwScore {ω | A ω = 1} X Y pscore (oreg 0) (oreg 1) |
        MeasurableSpace.comap
          (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
          inferInstance] =ᵐ[μ]
      cateSubRV μ Y₁ Y₀ X s)

end WantedExt.Biology.TreatmentEffectVariableImportanceWanted
