/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic
public import MathlibExt.Probability.Process.PoissonProcess

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Economics.Bonanzas

/-- **Consumption with a set of projects.** `exp (g * t + ∑ j ∈ S, ∑ i < Q j t, φ j (i + 1))`:
log consumption grows at rate `g` and rises by the gains of each project in `S` at its arrival
times. Gain indices start at one. -/
noncomputable def consumption {Ω : Type*} {m : ℕ} (g : ℝ)
    (Q : Fin m → ℝ≥0 → Ω → ℕ) (φ : Fin m → ℕ → Ω → ℝ)
    (S : Finset (Fin m)) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (g * t + ∑ j ∈ S, ∑ i ∈ Finset.range (Q j (Real.toNNReal t) ω),
    φ j (i + 1) ω)

/-- **Discounted isoelastic utility.** `exp (-δ * t) * (a * consumption …) ^ (1 - η) / (1 - η)`,
the discounted utility at time `t` after permanently retaining the fraction `a` of
consumption. -/
noncomputable def discountedUtility {Ω : Type*} {m : ℕ} (g δ η : ℝ)
    (Q : Fin m → ℝ≥0 → Ω → ℕ) (φ : Fin m → ℕ → Ω → ℝ)
    (S : Finset (Fin m)) (a t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-δ * t) * Real.rpow (a * consumption g Q φ S t ω) (1 - η) / (1 - η)

/-- **Expected lifetime welfare.** The expectation over `P` of the integral over `t ≥ 0` of
`discountedUtility …`. -/
noncomputable def welfare {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (g δ η : ℝ) (Q : Fin m → ℝ≥0 → Ω → ℕ)
    (φ : Fin m → ℕ → Ω → ℝ) (S : Finset (Fin m)) (a : ℝ) : ℝ :=
  ∫ ω, (∫ t in Set.Ici (0 : ℝ), discountedUtility g δ η Q φ S a t ω) ∂P

/-- **Cumulant rate of a project set.** `g * (1 - η) + ∑ j ∈ S, rate j * (mgf (φ j 1) P (1 - η) -
1)`,
the cumulant-generating rate of log consumption growth with the projects in `S`, evaluated at
`1 - η`. -/
noncomputable def cumulant {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (g η : ℝ) (rate : Fin m → ℝ≥0) (φ : Fin m → ℕ → Ω → ℝ)
    (S : Finset (Fin m)) : ℝ :=
  g * (1 - η) + ∑ j ∈ S, (rate j : ℝ) *
    (mgf (φ j 1) P (1 - η) - 1)

/-- **Bonanzas: benefits add and costs multiply.** Let `η > 1` and `D = δ + g * (η - 1) > 0`.
For each of `m` projects `j`, `Q j` is a Poisson process of rate `rate j`, and the gains
`φ j i` (`i ≥ 1`) are almost surely nonnegative and distributed like `φ j 1`. At each fixed
time the counts `Q j t` and all gains are jointly independent. Write `W S a` for `welfare` with
the projects in `S` and retained fraction `a`, and `κ S` for `cumulant … S`. Let
`τ j ∈ [0, 1)` be project costs. Then `δ - κ ∅ = D`, and there is a willingness to pay `w`
such that, for every `S`: the discounted utility is integrable over `Ω × [0, ∞)`,
`W S 1 = 1 / ((1 - η) * (δ - κ S))` and `D ≤ δ - κ S`; `w S ∈ [0, 1)`,
`W S (1 - w S) = W ∅ 1`, `(1 - w S) ^ (1 - η) = (δ - κ S) / D`, and `w S` is the only
`u ∈ [0, 1)` with `W S (1 - u) = W ∅ 1`. With `B j = (1 - w {j}) ^ (1 - η) - 1`,
`K j = (1 - τ j) ^ (1 - η) - 1`, `a S = ∏ j ∈ S, (1 - τ j)` and
`V S = (1 + ∑ j ∈ S, B j) / ∏ j ∈ S, (1 + K j)`: `(1 - w S) ^ (1 - η) - 1 = ∑ j ∈ S, B j`; with
the costs paid the discounted utility is integrable and
`W S (a S) = (∏ j ∈ S, (1 + K j)) / ((1 - η) * D * (1 + ∑ j ∈ S, B j))`; `V S > 0`; `S`
maximizes `W T (a T)` over all `T` if and only if it maximizes `V`; and `V ∅ = 1`. No
integrability of the gains is assumed.

Source: I. W. R. Martin and R. S. Pindyck, “Averting catastrophes: the strange economics of
Scylla and Charybdis”, American Economic Review 105(10):2947–2985 (2015), Section IV.C
(Bonanzas), https://doi.org/10.1257/aer.20140806. -/
theorem_wanted benefits_add_costs_multiply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (g δ η : ℝ)
    (hη : 1 < η) (hD : 0 < δ + g * (η - 1))
    (rate : Fin m → ℝ≥0) (Q : Fin m → ℝ≥0 → Ω → ℕ)
    (φ : Fin m → ℕ → Ω → ℝ)
    (hQ : ∀ j, IsPoissonProcess (Q j) (rate j) P)
    (hφ : ∀ j i, ∀ᵐ ω ∂P, 0 ≤ φ j (i + 1) ω)
    (hident : ∀ j i, IdentDistrib (φ j (i + 1)) (φ j 1) P P)
    (hind : ∀ t : ℝ≥0, iIndepFun (fun k : Fin m ⊕ (Fin m × ℕ) ↦
      (match k with
      | Sum.inl j => fun ω ↦ (Q j t ω : ℝ)
      | Sum.inr (j, i) => φ j (i + 1) : Ω → ℝ)) P)
    (τ : Fin m → ℝ) (hτ : ∀ j, τ j ∈ Set.Ico (0 : ℝ) 1) :
    let D := δ + g * (η - 1)
    let κ := cumulant P g η rate φ
    let W := welfare P g δ η Q φ
    δ - κ ∅ = D ∧
    ∃ w : Finset (Fin m) → ℝ,
      (∀ S,
        Integrable (fun p : Ω × ℝ ↦ discountedUtility g δ η Q φ S 1 p.2 p.1)
          (P.prod (volume.restrict (Set.Ici (0 : ℝ)))) ∧
        W S 1 = 1 / ((1 - η) * (δ - κ S)) ∧
        D ≤ δ - κ S ∧
        w S ∈ Set.Ico (0 : ℝ) 1 ∧
        W S (1 - w S) = W ∅ 1 ∧
        Real.rpow (1 - w S) (1 - η) = (δ - κ S) / D ∧
        (∀ u ∈ Set.Ico (0 : ℝ) 1, W S (1 - u) = W ∅ 1 ↔ u = w S)) ∧
      (let B := fun j : Fin m ↦ Real.rpow (1 - w {j}) (1 - η) - 1
       let K := fun j : Fin m ↦ Real.rpow (1 - τ j) (1 - η) - 1
       let a := fun S : Finset (Fin m) ↦ ∏ j ∈ S, (1 - τ j)
       let V := fun S : Finset (Fin m) ↦
         (1 + ∑ j ∈ S, B j) / ∏ j ∈ S, (1 + K j)
       (∀ S, Real.rpow (1 - w S) (1 - η) - 1 = ∑ j ∈ S, B j) ∧
       (∀ S,
         Integrable (fun p : Ω × ℝ ↦ discountedUtility g δ η Q φ S (a S) p.2 p.1)
           (P.prod (volume.restrict (Set.Ici (0 : ℝ)))) ∧
         W S (a S) = (∏ j ∈ S, (1 + K j)) /
           ((1 - η) * D * (1 + ∑ j ∈ S, B j))) ∧
       (∀ S, 0 < V S) ∧
       (∀ S, (∀ T, W T (a T) ≤ W S (a S)) ↔ (∀ T, V T ≤ V S)) ∧
       V ∅ = 1)

end Economics.Bonanzas
