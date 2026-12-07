/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.StatisticalGenetics.MendelianRandomization

/-!
# Exact-weight IVW and the generalized Cochran Q beyond NOME
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.ExactIVWWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- The exact weight `γ̂_j² / (σ_Yj² + b² σ_Xj²)` (Bowden et al. 2019, Box 2). -/
noncomputable def exactWeight {ι : Type*} (bX seX seY : ι → ℝ) (b : ℝ) (j : ι) : ℝ :=
  bX j ^ 2 / (seY j ^ 2 + b ^ 2 * seX j ^ 2)

/-- The second-order weight evaluates the exact weight at the SNP's ratio estimate
(Bowden et al. 2019, Box 2). -/
noncomputable def secondOrderWeight {ι : Type*} [Fintype ι]
    (bX bY seX seY : ι → ℝ) (j : ι) : ℝ :=
  exactWeight bX seX seY (ratioEstimate bX bY j) j

/-- Iterative IVW starts at first-order IVW and uses the previous effect estimate in the
weights for the next weighted mean of ratios (Bowden et al. 2019, Box 2). -/
noncomputable def iterativeIVW {ι : Type*} [Fintype ι]
    (bX bY seX seY : ι → ℝ) : ℕ → ℝ
  | 0 => ivw bX bY seY
  | n + 1 => weightedMean (exactWeight bX seX seY (iterativeIVW bX bY seX seY n))
      (ratioEstimate bX bY)

/-- The generalized Cochran Q statistic with weights varying with the candidate effect
(Bowden et al. 2019, Box 2). -/
noncomputable def generalizedQ {ι : Type*} [Fintype ι] (bX bY seX seY : ι → ℝ)
    (b : ℝ) : ℝ :=
  ∑ j, (bY j - b * bX j) ^ 2 / (seY j ^ 2 + b ^ 2 * seX j ^ 2)

/-- The standardized SNP residual (Bowden et al. 2019, Box 3). -/
noncomputable def stdResidual {ι : Type*} (bX bY seX seY : ι → ℝ) (b : ℝ) (j : ι) : ℝ :=
  (bY j - b * bX j) / Real.sqrt (seY j ^ 2 + b ^ 2 * seX j ^ 2)

/-- An exact IVW estimate is a global minimizer of Q, with its weights varying during
minimization (Bowden et al. 2019, Box 2). Existence or uniqueness is not assumed. -/
def IsExactIVW {ι : Type*} [Fintype ι] (bX bY seX seY : ι → ℝ) (b : ℝ) : Prop :=
  ∀ c : ℝ, generalizedQ bX bY seX seY b ≤ generalizedQ bX bY seX seY c

/-- At an exact IVW estimate `b`, the heterogeneity statistic is Q evaluated at `b`
(Bowden et al. 2019, Boxes 2–3). -/
noncomputable def exactHeterogeneity {ι : Type*} [Fintype ι]
    (bX bY seX seY : ι → ℝ) (b : ℝ) : ℝ :=
  generalizedQ bX bY seX seY b

/-- The chi-square law with `d` degrees of freedom, as the law of the sum of squares of
`d` independent standard normals. -/
noncomputable def chiSquareLaw (d : ℕ) : Measure ℝ :=
  Measure.map (fun x : Fin d → ℝ => ∑ j, x j ^ 2)
    (Measure.pi fun _ : Fin d => gaussianReal 0 1)

/-- The lower inverse-CDF chi-square quantile at confidence level `1 - α`.
Its intended range here is `d ≥ 1` and `0 < α < 1`. -/
noncomputable def chiSquareQuantile (d : ℕ) (α : ℝ) : ℝ :=
  sInf {q : ℝ | ENNReal.ofReal (1 - α) ≤ chiSquareLaw d (Set.Iic q)}

/-- Inversion of Q at cutoff `q` (Bowden et al. 2019, Box 3). -/
def confidenceSet {ι : Type*} [Fintype ι] (bX bY seX seY : ι → ℝ) (q : ℝ) : Set ℝ :=
  {b | generalizedQ bX bY seX seY b ≤ q}

/-- The paper's prescribed inversion using the chi-square `L - 1` quantile
(Bowden et al. 2019, Box 3). This definition asserts no exact coverage. -/
noncomputable def paperConfidenceSet {ι : Type*} [Fintype ι]
    (bX bY seX seY : ι → ℝ) (α : ℝ) : Set ℝ :=
  confidenceSet bX bY seX seY (chiSquareQuantile (Fintype.card ι - 1) α)

/-- First-order weights are the NOME weights: `w_j(0) = γ̂_j² / σ_Yj²`
(Bowden et al. 2019, Box 2). -/
public theorem exactWeight_zero {ι : Type*} (bX seX seY : ι → ℝ) (j : ι) :
    exactWeight bX seX seY 0 j = ivwWeight bX seY j := by
  simp [exactWeight, ivwWeight]

/-- The first-order IVW estimate is the weighted mean of the ratio estimates with the
exact weights at `β = 0` (Bowden et al. 2019, Box 2). -/
public theorem ivw_eq_exactWeight_mean {ι : Type*} [Fintype ι] (bX bY seX seY : ι → ℝ) :
    ivw bX bY seY =
      (∑ j, exactWeight bX seX seY 0 j * ratioEstimate bX bY j) /
        ∑ j, exactWeight bX seX seY 0 j := by
  rw [ivw_eq_weightedMean]
  simp only [exactWeight_zero]

/-- Q is the weighted sum of squared ratio residuals when all exposure estimates are
nonzero (Bowden et al. 2019, Box 2). -/
public theorem generalizedQ_eq_weighted {ι : Type*} [Fintype ι] (bX bY seX seY : ι → ℝ)
    (β : ℝ) (hX : ∀ j, bX j ≠ 0) :
    generalizedQ bX bY seX seY β =
      ∑ j, exactWeight bX seX seY β j * (ratioEstimate bX bY j - β) ^ 2 := by
  unfold generalizedQ exactWeight ratioEstimate
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : bX j ≠ 0 := hX j
  have h1 : bY j / bX j - β = (bY j - β * bX j) / bX j := by
    field_simp
  rw [h1, div_pow, div_mul_div_comm, mul_comm (bX j ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hj)]

/-- Q is the sum of squared standardized residuals (Bowden et al. 2019, Box 3). -/
public theorem generalizedQ_eq_sum_sq {ι : Type*} [Fintype ι] (bX bY seX seY : ι → ℝ)
    (β : ℝ) :
    generalizedQ bX bY seX seY β = ∑ j, stdResidual bX bY seX seY β j ^ 2 := by
  unfold generalizedQ stdResidual
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]

/-- **Exact-weight IVW and the generalized Cochran Q beyond NOME.** For `L ≥ 2` SNPs
with nonzero true exposure associations and positive standard errors, the two independent
samples obey the common-effect model with no pleiotropy and jointly independent standard
normal errors. No lower bound on instrument strength `γ_j / σ_Xj` is imposed.

The conclusions record the ratio estimates, exact, first-order and second-order weights,
the iterative IVW recurrence, the exact minimizer predicate and its heterogeneity statistic.
Exposure estimates are almost surely nonzero under the model, making the weighted-ratio
Q identity valid simultaneously for every candidate effect. At the true effect the
standardized residuals are independent standard normal and Q has the exact chi-square
`L` law. For every `0 < α < 1`, inversion at the explicitly defined chi-square `L`
quantile has coverage `1 - α`. The paper's chi-square `L - 1` inversion and comparison
at an exact estimate are recorded separately, without asserting exact nominal coverage
for that procedure. The minimizer predicate asserts neither existence nor uniqueness.

Source: J. Bowden, F. Del Greco M, C. Minelli, Q. Zhao, D. A. Lawlor, N. A. Sheehan,
J. Thompson and G. Davey Smith, "Improving the accuracy of two-sample summary-data
Mendelian randomization: moving beyond the NOME assumption", International Journal of
Epidemiology 48 (2019), 728–742, Boxes 1–3, https://doi.org/10.1093/ije/dyy258. -/
public theorem_wanted generalizedQ_hasLaw_chisq
    {ι : Type*} [Fintype ι] (hL : 2 ≤ Fintype.card ι)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (γ : ι → ℝ) (hγ : ∀ j, γ j ≠ 0)
    (σX σY : ι → ℝ) (hX : ∀ j, 0 < σX j) (hY : ∀ j, 0 < σY j)
    (β : ℝ) (ε η : ι → Ω → ℝ)
    (hε : ∀ j, HasLaw (ε j) (gaussianReal 0 1) μ)
    (hη : ∀ j, HasLaw (η j) (gaussianReal 0 1) μ)
    (hindep : iIndepFun (fun s : ι ⊕ ι => Sum.elim ε η s) μ) :
    let Γhat : ι → Ω → ℝ := fun j ω => β * γ j + σY j * ε j ω
    let γhat : ι → Ω → ℝ := fun j ω => γ j + σX j * η j ω
    let X : Ω → ι → ℝ := fun ω j => γhat j ω
    let Y : Ω → ι → ℝ := fun ω j => Γhat j ω
    let Z : ι → Ω → ℝ := fun j ω => stdResidual (X ω) (Y ω) σX σY β j
    (∀ ω,
      (∀ j, ratioEstimate (X ω) (Y ω) j = Y ω j / X ω j)
      ∧ (∀ b j, exactWeight (X ω) σX σY b j =
          X ω j ^ 2 / (σY j ^ 2 + b ^ 2 * σX j ^ 2))
      ∧ (∀ j, exactWeight (X ω) σX σY 0 j = ivwWeight (X ω) σY j)
      ∧ ivw (X ω) (Y ω) σY =
          weightedMean (exactWeight (X ω) σX σY 0) (ratioEstimate (X ω) (Y ω))
      ∧ (∀ j, secondOrderWeight (X ω) (Y ω) σX σY j =
          exactWeight (X ω) σX σY (ratioEstimate (X ω) (Y ω) j) j)
      ∧ iterativeIVW (X ω) (Y ω) σX σY 0 = ivw (X ω) (Y ω) σY
      ∧ (∀ n, iterativeIVW (X ω) (Y ω) σX σY (n + 1) =
          (∑ j, exactWeight (X ω) σX σY (iterativeIVW (X ω) (Y ω) σX σY n) j *
            ratioEstimate (X ω) (Y ω) j) /
          ∑ j, exactWeight (X ω) σX σY (iterativeIVW (X ω) (Y ω) σX σY n) j)
      ∧ (∀ b, (IsExactIVW (X ω) (Y ω) σX σY b ↔
          ∀ c, generalizedQ (X ω) (Y ω) σX σY b ≤ generalizedQ (X ω) (Y ω) σX σY c)
          ∧ exactHeterogeneity (X ω) (Y ω) σX σY b =
            generalizedQ (X ω) (Y ω) σX σY b)
      ∧ (∀ b, generalizedQ (X ω) (Y ω) σX σY b =
          ∑ j, stdResidual (X ω) (Y ω) σX σY b j ^ 2)
      ∧ (∀ α, paperConfidenceSet (X ω) (Y ω) σX σY α =
          confidenceSet (X ω) (Y ω) σX σY (chiSquareQuantile (Fintype.card ι - 1) α)
          ∧ ∀ b, IsExactIVW (X ω) (Y ω) σX σY b →
            (b ∈ paperConfidenceSet (X ω) (Y ω) σX σY α ↔
              exactHeterogeneity (X ω) (Y ω) σX σY b ≤
                chiSquareQuantile (Fintype.card ι - 1) α)))
      ∧ (∀ᵐ ω ∂μ, (∀ j, X ω j ≠ 0) ∧ ∀ b,
          generalizedQ (X ω) (Y ω) σX σY b =
            ∑ j, exactWeight (X ω) σX σY b j * (ratioEstimate (X ω) (Y ω) j - b) ^ 2)
      ∧ (∀ j, HasLaw (Z j) (gaussianReal 0 1) μ)
      ∧ iIndepFun Z μ
      ∧ HasLaw (fun ω => generalizedQ (X ω) (Y ω) σX σY β)
          (Measure.map (fun x : ι → ℝ => ∑ j, x j ^ 2)
            (Measure.pi fun _ : ι => gaussianReal 0 1)) μ
      ∧ HasLaw (fun ω => generalizedQ (X ω) (Y ω) σX σY β)
          (chiSquareLaw (Fintype.card ι)) μ
      ∧ (∀ q : ℝ, μ {ω | generalizedQ (X ω) (Y ω) σX σY β ≤ q} =
          (Measure.pi fun _ : ι => gaussianReal 0 1) {x | ∑ j, x j ^ 2 ≤ q})
      ∧ ∀ α : ℝ, 0 < α → α < 1 →
          chiSquareLaw (Fintype.card ι) (Set.Iic (chiSquareQuantile (Fintype.card ι) α)) =
            ENNReal.ofReal (1 - α)
          ∧ μ {ω | β ∈ confidenceSet (X ω) (Y ω) σX σY
              (chiSquareQuantile (Fintype.card ι) α)} = ENNReal.ofReal (1 - α)

end WantedExt.Biology.StatisticalGenetics.ExactIVWWanted
