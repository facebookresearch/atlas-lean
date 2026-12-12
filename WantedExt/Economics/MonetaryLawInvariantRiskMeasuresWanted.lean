/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Convex and law-invariant risk measures

The Föllmer–Schied dual representation of convex risk measures and Kusuoka's representation of
law-invariant coherent risk measures.
-/

@[expose] public section

namespace WantedExt.Economics.MonetaryLawInvariantRiskMeasuresWanted

open MeasureTheory

/-- `X` is bounded and measurable: `Measurable X` and `|X ω| ≤ C` for some `C`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453. -/
def IsBoundedMeasurable {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∃ C : ℝ, ∀ ω, |X ω| ≤ C

/-- A convex risk measure on bounded measurable functions: `X ≤ Y` gives `ρ Y ≤ ρ X`,
`ρ (X + m) = ρ X - m`, and `ρ (l X + (1 - l) Y) ≤ l ρ X + (1 - l) ρ Y` for `l ∈ [0, 1]`.
Source: Föllmer–Schied (2002), https://doi.org/10.1007/s007800200072. -/
structure IsConvexRiskMeasure {Ω : Type*} [MeasurableSpace Ω] (ρ : (Ω → ℝ) → ℝ) : Prop where
  monotone : ∀ X Y, IsBoundedMeasurable X → IsBoundedMeasurable Y → (∀ ω, X ω ≤ Y ω) →
    ρ Y ≤ ρ X
  cash : ∀ X, IsBoundedMeasurable X → ∀ m : ℝ, ρ (fun ω => X ω + m) = ρ X - m
  convex : ∀ X Y, IsBoundedMeasurable X → IsBoundedMeasurable Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
    ρ (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * ρ X + (1 - l) * ρ Y

/-- A finitely additive set function `Q : 𝓕 → [0, 1]` with `Q Ω = 1`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, §A.6. -/
structure FinAddProb (Ω : Type*) [MeasurableSpace Ω] where
  toFun : Set Ω → ℝ
  nonneg : ∀ A, 0 ≤ toFun A
  univ_eq : toFun Set.univ = 1
  additive : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
    toFun (A ∪ B) = toFun A + toFun B

/-- `E_Q[X]` for a finitely additive `Q`: the supremum of the lower sums
`∑ i, (inf X on A i) Q (A i)` over finite measurable partitions `A`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, §A.6. -/
noncomputable def faIntegral {Ω : Type*} [MeasurableSpace Ω] (Q : FinAddProb Ω)
    (X : Ω → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ (n : ℕ) (A : Fin n → Set Ω), (∀ i, MeasurableSet (A i)) ∧
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = Set.univ ∧
    s = ∑ i, sInf (X '' A i) * Q.toFun (A i)}

/-- **Föllmer–Schied finitely additive representation.** For a convex risk measure `ρ`,
`ρ X = max_Q (E_Q[-X] - α_min Q)` with `α_min Q = sup_{ρ Y ≤ 0} E_Q[-Y]`, written as: every
`Q` and accepted `Y` give `E_Q[-X] - E_Q[-Y] ≤ ρ X`, and some `Q` has `α_min Q ≤ E_Q[-X] - ρ X`.
Every penalty `α : Q ↦ ℝ ∪ {∞}` representing `ρ` satisfies `α ≥ α_min`.
Source: Föllmer–Schied (2002), https://doi.org/10.1007/s007800200072. -/
theorem_wanted follmerSchied_finitelyAdditive_representation {Ω : Type*} [MeasurableSpace Ω]
    (ρ : (Ω → ℝ) → ℝ) (hρ : IsConvexRiskMeasure ρ) :
    (∀ X, IsBoundedMeasurable X →
      (∀ (Q : FinAddProb Ω) (Y : Ω → ℝ), IsBoundedMeasurable Y → ρ Y ≤ 0 →
        faIntegral Q (fun ω => -X ω) - faIntegral Q (fun ω => -Y ω) ≤ ρ X) ∧
      ∃ Q : FinAddProb Ω, ∀ Y, IsBoundedMeasurable Y → ρ Y ≤ 0 →
        faIntegral Q (fun ω => -Y ω) ≤ faIntegral Q (fun ω => -X ω) - ρ X) ∧
    ∀ α : FinAddProb Ω → WithTop ℝ,
      (∀ X, IsBoundedMeasurable X →
        (∀ (Q : FinAddProb Ω) (a : ℝ), α Q = (a : WithTop ℝ) →
          faIntegral Q (fun ω => -X ω) - a ≤ ρ X) ∧
        ∀ ε : ℝ, 0 < ε → ∃ (Q : FinAddProb Ω) (a : ℝ), α Q = (a : WithTop ℝ) ∧
          ρ X - ε < faIntegral Q (fun ω => -X ω) - a) →
      ∀ (Q : FinAddProb Ω) (Y : Ω → ℝ), IsBoundedMeasurable Y → ρ Y ≤ 0 →
        ((faIntegral Q (fun ω => -Y ω) : ℝ) : WithTop ℝ) ≤ α Q

/-- `X` represents an element of `L∞(P)`: measurable and `|X| ≤ C` `P`-a.s.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, §4.2. -/
def IsEssBounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∃ C : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ C

/-- A convex risk measure on `L∞(P)`: invariant under `P`-a.s. equality, monotone for a.s.
order, cash invariant and convex.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, §4.2. -/
structure IsConvexRiskMeasureOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop where
  congr : ∀ X Y, IsEssBounded P X → IsEssBounded P Y → X =ᵐ[P] Y → ρ X = ρ Y
  monotone : ∀ X Y, IsEssBounded P X → IsEssBounded P Y → (∀ᵐ ω ∂P, X ω ≤ Y ω) →
    ρ Y ≤ ρ X
  cash : ∀ X, IsEssBounded P X → ∀ m : ℝ, ρ (fun ω => X ω + m) = ρ X - m
  convex : ∀ X Y, IsEssBounded P X → IsEssBounded P Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
    ρ (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * ρ X + (1 - l) * ρ Y

/-- Fatou property: `ρ X ≤ liminf ρ (X n)` for `L∞`-bounded `X n → X` a.s., stated as
`c < ρ X → eventually c < ρ (X n)`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, Thm 4.33. -/
def HasFatouProperty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ) :
    Prop :=
  ∀ (Xs : ℕ → Ω → ℝ) (X : Ω → ℝ) (C : ℝ), (∀ n, IsEssBounded P (Xs n)) → IsEssBounded P X →
    (∀ n, ∀ᵐ ω ∂P, |Xs n ω| ≤ C) →
    (∀ᵐ ω ∂P, Filter.Tendsto (fun n => Xs n ω) Filter.atTop (nhds (X ω))) →
    ∀ c : ℝ, c < ρ X → ∀ᶠ n in Filter.atTop, c < ρ (Xs n)

/-- Continuity from above: `X n ↓ X` a.s. gives `ρ (X n) → ρ X`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, Thm 4.33. -/
def IsContinuousFromAbove {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ (Xs : ℕ → Ω → ℝ) (X : Ω → ℝ), (∀ n, IsEssBounded P (Xs n)) → IsEssBounded P X →
    (∀ᵐ ω ∂P, Antitone (fun n => Xs n ω) ∧
      Filter.Tendsto (fun n => Xs n ω) Filter.atTop (nhds (X ω))) →
    Filter.Tendsto (fun n => ρ (Xs n)) Filter.atTop (nhds (ρ X))

/-- The acceptance set `{X | ρ X ≤ 0}` is weak* closed in `L∞(P)`: each `X` outside it has a
`σ(L∞, L¹)` neighbourhood `{Y | |E[f i (Y - X)]| < ε}` disjoint from it.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, Thm 4.33. -/
def IsWeakStarClosedAcceptance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X, IsEssBounded P X → 0 < ρ X → ∃ (k : ℕ) (f : Fin k → Ω → ℝ) (ε : ℝ), 0 < ε ∧
    (∀ i, Integrable (f i) P) ∧ ∀ Y, IsEssBounded P Y →
      (∀ i, |∫ ω, f i ω * (Y ω - X ω) ∂P| < ε) → 0 < ρ Y

/-- `ρ X = sup_{Q ≪ P} (E_Q[-X] - α_min Q)` over probability measures `Q ≪ P`, where
`α_min Q = sup_{ρ Y ≤ 0} E_Q[-Y]`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, Thm 4.33. -/
def IsRepresentedByAbsCont {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X, IsEssBounded P X →
    (∀ Q : Measure Ω, IsProbabilityMeasure Q → Q.AbsolutelyContinuous P →
      ∀ Y, IsEssBounded P Y → ρ Y ≤ 0 →
        ∫ ω, -X ω ∂Q - ∫ ω, -Y ω ∂Q ≤ ρ X) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q.AbsolutelyContinuous P ∧
      ∀ Y, IsEssBounded P Y → ρ Y ≤ 0 → ∫ ω, -Y ω ∂Q ≤ ∫ ω, -X ω ∂Q - ρ X + ε

/-- **Föllmer–Schied representation on `L∞(P)`.** For a convex risk measure on `L∞(P)` the
Fatou property, continuity from above, weak* closedness of the acceptance set and representation
by probability measures `Q ≪ P` are equivalent.
Sources: https://doi.org/10.1007/s007800200072, https://doi.org/10.1016/s0378-4266(02)00270-4.
-/
theorem_wanted follmerSchied_linfty_representation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : (Ω → ℝ) → ℝ)
    (hρ : IsConvexRiskMeasureOn P ρ) :
    List.TFAE [HasFatouProperty P ρ, IsContinuousFromAbove P ρ, IsWeakStarClosedAcceptance P ρ,
      IsRepresentedByAbsCont P ρ]

/-- Upper quantile `q⁺_X(γ) = inf {x | γ < P (X ≤ x)}`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, §A.3. -/
noncomputable def upperQuantile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (γ : ℝ) : ℝ :=
  sInf {x : ℝ | γ < (P {ω | X ω ≤ x}).toReal}

/-- Essential infimum `ess inf X = sup {c | c ≤ X a.s.}`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453. -/
noncomputable def essInfimum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) : ℝ :=
  sSup {c : ℝ | ∀ᵐ ω ∂P, c ≤ X ω}

/-- `AV@R_λ(X) = (1/λ) ∫_(0,λ] V@R_γ(X) dγ` with `V@R_γ(X) = -q⁺_X(γ)`, and
`AV@R_0(X) = -ess inf X`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, Def 4.48. -/
noncomputable def avar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (l : ℝ)
    (X : Ω → ℝ) : ℝ :=
  if l = 0 then -essInfimum P X else
    (1 / l) * ∫ γ, -upperQuantile P X γ ∂((volume : Measure ℝ).restrict (Set.Ioc 0 l))

/-- `ρ` is positively homogeneous, `ρ (c X) = c ρ X` for `c ≥ 0`.
Source: Kusuoka (2001), https://doi.org/10.1007/978-4-431-67891-5_4. -/
def IsPositivelyHomogeneous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X, IsEssBounded P X → ∀ c : ℝ, 0 ≤ c → ρ (fun ω => c * X ω) = c * ρ X

/-- `ρ` is law invariant: `ρ X = ρ Y` when `X` and `Y` have the same law under `P`.
Source: Kusuoka (2001), https://doi.org/10.1007/978-4-431-67891-5_4. -/
def IsLawInvariant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ) :
    Prop :=
  ∀ X Y, IsEssBounded P X → IsEssBounded P Y → P.map X = P.map Y → ρ X = ρ Y

/-- `ρ` is comonotonic: `ρ (X + Y) = ρ X + ρ Y` whenever
`(X ω - X ω') (Y ω - Y ω') ≥ 0` for all `ω, ω'`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, Def 4.80. -/
def IsComonotonic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ) :
    Prop :=
  ∀ X Y, IsEssBounded P X → IsEssBounded P Y →
    (∀ ω ω', 0 ≤ (X ω - X ω') * (Y ω - Y ω')) → ρ (fun ω => X ω + Y ω) = ρ X + ρ Y

/-- `P` is atomless: every measurable `s` with `0 < P s` contains a measurable `t` with
`0 < P t < P s`.
Source: Föllmer–Schied, https://doi.org/10.1515/9783110463453, §A.3. -/
def IsAtomlessMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∀ s, MeasurableSet s → 0 < P s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < P t ∧ P t < P s

/-- **Kusuoka representation.** On an atomless space, `ρ` is a law-invariant coherent risk
measure with the Fatou property iff `ρ X = sup_{μ ∈ 𝓜} ∫ AV@R_λ(X) μ(dλ)` for a nonempty set
`𝓜` of probability measures on `(0, 1]`. Such `ρ` is comonotonic iff
`ρ X = ∫ AV@R_λ(X) dμ(λ)` for one probability measure `μ` on `[0, 1]`. Every law-invariant convex
risk measure on an atomless space has the Fatou property (Jouini–Schachermayer–Touzi).
Sources: https://doi.org/10.1007/978-4-431-67891-5_4, https://doi.org/10.1515/9783110463453.
-/
theorem_wanted kusuoka_representation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomlessMeasure P) :
    (∀ ρ : (Ω → ℝ) → ℝ, (IsConvexRiskMeasureOn P ρ ∧ IsPositivelyHomogeneous P ρ ∧
        IsLawInvariant P ρ ∧ HasFatouProperty P ρ) ↔
      ∃ M : Set (Measure ℝ), M.Nonempty ∧
        (∀ μ ∈ M, IsProbabilityMeasure μ ∧ μ (Set.Ioc 0 1) = 1) ∧
        ∀ X, IsEssBounded P X → ρ X = sSup ((fun μ => ∫ l, avar P l X ∂μ) '' M)) ∧
    (∀ ρ : (Ω → ℝ) → ℝ, IsConvexRiskMeasureOn P ρ → IsPositivelyHomogeneous P ρ →
      IsLawInvariant P ρ → HasFatouProperty P ρ →
      (IsComonotonic P ρ ↔ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc 0 1) = 1 ∧
        ∀ X, IsEssBounded P X → ρ X = ∫ l, avar P l X ∂μ)) ∧
    ∀ ρ : (Ω → ℝ) → ℝ, IsConvexRiskMeasureOn P ρ → IsLawInvariant P ρ →
      HasFatouProperty P ρ

end WantedExt.Economics.MonetaryLawInvariantRiskMeasuresWanted
