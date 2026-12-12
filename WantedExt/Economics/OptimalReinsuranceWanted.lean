/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.EssSup

@[expose] public section

namespace WantedExt.Economics.OptimalReinsuranceWanted

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable def distortionRisk {S : Type*} [MeasurableSpace S]
    (P : Measure S) (T : ℝ → ℝ) (Y : S → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal (T (P {s | ENNReal.ofReal z < Y s}).toReal)

/-- **Optimal reinsurance with several reinsurers and heterogeneous beliefs.**
Let a nonnegative loss `X` generate the measurable space, let `P` and the nonempty finite
family `Q i` be probability measures, and suppose `X` is integrable under their equal-weight
mixture `μ`. Write `M = essSup (ENNReal.ofReal ∘ X) μ`, allowing `M = ∞`.
Distortions are nondecreasing maps of `[0, 1]` into itself fixing zero and one, loadings are
nonnegative, and the insurer's distorted risk of `X` is finite.

For precision, an admissible contract is normalized by `f(0) = 0`, maps `[0, M)` into
itself, is absolutely continuous on every `[0, x]` with `x < M`, and extends continuously
to the finite endpoint `M`. It satisfies `0 ≤ f(X) ≤ X` almost surely under `μ`, and is
differentiable with derivative in `[0, 1]` almost everywhere on `[0, M)`.
Contracts are represented by total real functions; their values outside the loss domain
are irrelevant. These regularity and origin conditions make the integral representation
precise, and the endpoint convention permits an atom at `X = M`.

For `ρ(Y) = ∫₀∞ T₀(P(Y > z)) dz` and
`πᵢ(f) = (1 + θᵢ) ∫₀∞ Tᵢ(Qᵢ(f(X) > z)) dz`, minimize
`ρ(X - ∑ᵢ fᵢ(X) + ∑ᵢ πᵢ(fᵢ))` over individually admissible contracts with admissible sum.
Survival integrals, premiums, and objective values lie in `ℝ≥0∞`; an infinite total premium
gives an infinite insured loss and infinite objective. No finite-premium assumption is imposed.

An admissible allocation attains the infimum if and only if
`fᵢ(x) = ∫₀ˣ hᵢ(z) dz` for every `x ∈ [0, M)`, with measurable marginal cessions.
Almost everywhere, `hᵢ = γᵢ ∈ [0, 1]` for reinsurers minimizing the loaded distorted tail,
and `hᵢ = 0` for the others. The sum of the marginal cessions is one when the minimum loaded
tail is less than the insurer's distorted tail, is a measurable `φ ∈ [0, 1]` when they are
equal, and is zero when it is greater.

Source: T. J. Boonen and M. Ghossoub, "Optimal reinsurance with multiple reinsurers:
distortion risk measures, distortion premium principles, and heterogeneous beliefs",
Insurance: Mathematics and Economics 101:23–37 (2021),
https://doi.org/10.1016/j.insmatheco.2020.06.008,
Section 2, (1)–(2); Section 3, (4)–(6), (8)–(9) and Theorem 3.1. -/
public theorem_wanted optimalReinsurance
    {S : Type*} [mS : MeasurableSpace S]
    (n : ℕ) (hn : 0 < n)
    (X : S → ℝ) (hXnonneg : ∀ s, 0 ≤ X s)
    (hSigma : mS = MeasurableSpace.comap X (borel ℝ))
    (P : Measure S) [IsProbabilityMeasure P]
    (Q : Fin n → Measure S) (hQ : ∀ i, IsProbabilityMeasure (Q i))
    (T₀ : ℝ → ℝ) (T : Fin n → ℝ → ℝ)
    (hT₀ : MonotoneOn T₀ (Icc 0 1) ∧ MapsTo T₀ (Icc 0 1) (Icc 0 1) ∧
      T₀ 0 = 0 ∧ T₀ 1 = 1)
    (hT : ∀ i, MonotoneOn (T i) (Icc 0 1) ∧ MapsTo (T i) (Icc 0 1) (Icc 0 1) ∧
      T i 0 = 0 ∧ T i 1 = 1)
    (θ : Fin n → ℝ) (hθ : ∀ i, 0 ≤ θ i) :
    let μ : Measure S := ((n : ℝ≥0∞) + 1)⁻¹ • (P + ∑ i, Q i)
    let M : ℝ≥0∞ := essSup (fun s => ENNReal.ofReal (X s)) μ
    let D : Set ℝ := {x | 0 ≤ x ∧ ENNReal.ofReal x < M}
    let Dbar : Set ℝ := {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ M}
    let F : Set (ℝ → ℝ) := {f | f 0 = 0 ∧ MapsTo f D D ∧ ContinuousOn f Dbar ∧
      (∀ x ∈ D, AbsolutelyContinuousOnInterval f 0 x) ∧
      (∀ᵐ s ∂μ, 0 ≤ f (X s) ∧ f (X s) ≤ X s) ∧
      (∀ᵐ z ∂volume.restrict D,
        DifferentiableAt ℝ f z ∧ 0 ≤ deriv f z ∧ deriv f z ≤ 1)}
    let ρ : (S → ℝ≥0∞) → ℝ≥0∞ := distortionRisk P T₀
    let π : Fin n → (ℝ → ℝ) → ℝ≥0∞ := fun i f =>
      ENNReal.ofReal (1 + θ i) * distortionRisk (Q i) (T i)
        (fun s => ENNReal.ofReal (f (X s)))
    let υ : Set S → ℝ := fun B => ⨅ i : Fin n, (1 + θ i) * T i (Q i B).toReal
    let I : ℝ → Set (Fin n) := fun z =>
      {i | (1 + θ i) * T i (Q i {s | z < X s}).toReal = υ {s | z < X s}}
    let C : (Fin n → ℝ → ℝ) → ℝ≥0∞ := fun f =>
      ρ (fun s => ENNReal.ofReal (X s - ∑ i, f i (X s)) + ∑ i, π i (f i))
    ∀ (hXintegrable : Integrable X μ)
      (hRiskFinite : ρ (fun s => ENNReal.ofReal (X s)) < ⊤)
      (f : Fin n → ℝ → ℝ) (hf : ∀ i, f i ∈ F)
      (hSum : (fun x => ∑ i, f i x) ∈ F),
      C f = sInf (C '' {g | (∀ i, g i ∈ F) ∧ (fun x => ∑ i, g i x) ∈ F}) ↔
        ∃ (h γ : Fin n → ℝ → ℝ) (φ : ℝ → ℝ),
          (∀ i, AEMeasurable (h i) (volume.restrict D)) ∧
          AEMeasurable φ (volume.restrict D) ∧
          (∀ i, ∀ x ∈ D, f i x = ∫ z in 0..x, h i z) ∧
          (∀ᵐ z ∂volume.restrict D,
            (∀ i, i ∈ I z → h i z = γ i z ∧ 0 ≤ γ i z ∧ γ i z ≤ 1) ∧
            (∀ i, i ∉ I z → h i z = 0) ∧
            (υ {s | z < X s} < T₀ (P {s | z < X s}).toReal → ∑ i, h i z = 1) ∧
            (υ {s | z < X s} = T₀ (P {s | z < X s}).toReal →
              (∑ i, h i z) = φ z ∧ 0 ≤ φ z ∧ φ z ≤ 1) ∧
            (T₀ (P {s | z < X s}).toReal < υ {s | z < X s} → ∑ i, h i z = 0))

end WantedExt.Economics.OptimalReinsuranceWanted
