/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace WantedExt.Biology.MultiethnicPolygenicRiskScoreWanted

open scoped BigOperators

/-- One population, two populations, or two populations together with the first PC. -/
inductive ScoreModel where
  | one (population : Fin 2)
  | two
  | ancestry

/-- The number of fitted score or ancestry components. -/
abbrev ScoreModel.components : ScoreModel → ℕ
  | .one _ => 1
  | .two => 2
  | .ancestry => 3

/-- Greedy LD-clumping in increasing GWAS p-value order. Ties use the supplied order.
`ldSq` gives pairwise squared LD in the training population. -/
noncomputable def ldClump {M : ℕ} (pValue : Fin M → ℝ)
    (ldSq : Fin M → Fin M → ℝ) (r2LD : ℝ)
    (tieOrder : List (Fin M)) : Finset (Fin M) := by
  classical
  exact (tieOrder.mergeSort (fun i j => pValue i ≤ pValue j)).foldl
    (fun retained i =>
      if ∀ j ∈ retained, ldSq j i ≤ r2LD then insert i retained else retained) ∅

/-- Lee et al. (2012) prediction-R² conversion under case-control ascertainment.
For `t = Φ⁻¹(1 - K)`, put `z = φ(t)`, `C = K²(1 - K)² / (P(1 - P)z²)`
and `a = z(P - K) / (K(1 - K))`. Then `R²_l = C R²_o / (1 + C a(a - t) R²_o)`.
Real division is totalized; this definition does not assert a Gaussian-model theorem. -/
noncomputable def liabilityRSquared (K P t observed : ℝ) : ℝ :=
  let z := ProbabilityTheory.gaussianPDFReal 0 1 t
  let C := K ^ 2 * (1 - K) ^ 2 / (P * (1 - P) * z ^ 2)
  let a := z * (P - K) / (K * (1 - K))
  C * observed / (1 + C * a * (a - t) * observed)

/-- Quantitative observations, or case status with population prevalence `K`,
sample case proportion `P`, and its standard-normal liability threshold `t`.
The case proportion is tied to the observations whenever the sample is nonempty. -/
inductive Phenotype (n : ℕ) where
  | quantitative (values : Fin n → ℝ)
  | binary (status : Fin n → Bool) (K P t : ℝ)
      (hK : 0 < K ∧ K < 1) (hP : 0 < P ∧ P < 1)
      (hthreshold : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t = 1 - K)
      (hcaseProportion : n ≠ 0 → P = (∑ i, ((status i).toNat : ℝ)) / (n : ℝ))

/-- Observations used to regress the phenotype on the component scores. -/
def Phenotype.values {n : ℕ} : Phenotype n → Fin n → ℝ
  | .quantitative y => y
  | .binary y _ _ _ _ _ _ _ => fun i => (y i).toNat

/-- Centered sample squared correlation, with accuracy `0` for constant predictions
and a nonconstant phenotype. Empty samples and constant phenotypes give `none`.
For an in-sample least-squares fit with intercept this agrees with `1 - RSS/TSS`. -/
noncomputable def sampleRSquared {n : ℕ} (y z : Fin n → ℝ) : Option ℝ := by
  classical
  let yMean := (∑ i, y i) / (n : ℝ)
  let zMean := (∑ i, z i) / (n : ℝ)
  let yy := ∑ i, (y i - yMean) ^ 2
  let zz := ∑ i, (z i - zMean) ^ 2
  let yz := ∑ i, (y i - yMean) * (z i - zMean)
  exact if n = 0 ∨ yy = 0 then none
    else if zz = 0 then some 0 else some (yz ^ 2 / (yy * zz))

/-- The one-, two-, and three-column designs used in target-population validation. -/
def componentScores {Individual : Type*} (single : Fin 2 → Individual → ℝ)
    (pc1 : Individual → ℝ) (model : ScoreModel) :
    Fin model.components → Individual → ℝ :=
  match model with
  | .one population => ![single population]
  | .two => ![single 0, single 1]
  | .ancestry => ![single 0, single 1, pc1]

/-- Centered residual sum of squares over specified target-validation rows.
Centering eliminates the regression intercept without adding it to the PRS. -/
noncomputable def regressionLoss {Individual : Type*} {n : ℕ}
    (single : Fin 2 → Individual → ℝ) (pc1 : Individual → ℝ)
    (targetValidation : Fin n → Individual) (trait : Phenotype n)
    (model : ScoreModel) (rows : Finset (Fin n))
    (α : Fin model.components → ℝ) : ℝ :=
  let yMean := (∑ i ∈ rows, trait.values i) / (rows.card : ℝ)
  let xMean := fun j =>
    (∑ i ∈ rows, componentScores single pc1 model j (targetValidation i)) / (rows.card : ℝ)
  ∑ i ∈ rows,
    ((trait.values i - yMean) - ∑ j, α j *
      (componentScores single pc1 model j (targetValidation i) - xMean j)) ^ 2

/-- Scores, target-validation fits, and the two accuracy-assessment options. -/
structure PRSMethod (Individual : Type*) (M n k : ℕ) where
  selected : Fin 2 → Finset (Fin M)
  single : Fin 2 → Individual → ℝ
  weights : (model : ScoreModel) → Fin model.components → ℝ
  score : ScoreModel → Individual → ℝ
  adjustedRSquared : ScoreModel → Option ℝ
  foldWeights : (model : ScoreModel) → Fin k → Fin model.components → ℝ
  heldOutPrediction : ScoreModel → Fin n → ℝ
  crossValidatedRSquared : ScoreModel → Option ℝ

/-- **Multi-ethnic pruning-and-thresholding polygenic risk scoring.** Construct the
population-specific scores from marginal GWAS estimates after LD-clumping at `r2LD`
and p-value thresholding at `pT`. Combine two scores with regression-fitted real weights,
optionally adding a weighted first ancestry PC. Fit on `targetValidation`, and provide
both adjusted R-squared with `p = 1, 2, 3` components and cross-validation that refits
weights without the held-out fold. Binary-trait accuracy uses the Lee et al. (2012)
conversion `R²_l = C R²_o / (1 + C a(a - t) R²_o)`, where
`C = K²(1 - K)² / (P(1 - P)φ(t)²)`, `a = φ(t)(P - K)/(K(1 - K))`,
`0 < K < 1`, `0 < P < 1`, and `Φ(t) = 1 - K`. The binary constructor binds
these parameters and requires `P` to be the observed case proportion for `n ≠ 0`.
Conversion precedes the adjusted-R² correction, as in the stated reporting convention.

`M` and `n` are the stated SNP count and validation sample size. `tieOrder` enumerates
the SNPs once; p-value sorting supplies the usual greedy clumping priority.
Cross-validation is reported when every fold has training and held-out observations.
Predictions use each fold's training phenotype mean and centered component scores.
Its reported accuracy is squared correlation pooled over all held-out predictions,
with `some 0` for constant predictions and a nonconstant phenotype.
No rank assumption or constraint on the mixing weights is imposed.
Empty or constant phenotype data and adjusted R-squared with `n ≤ p + 1`
are represented by `none`. Constant scores, including empty SNP selections, have
observed accuracy zero when the phenotype is nonconstant.

Source: C. Márquez-Luna, P.-R. Loh, A. L. Price et al., "Multiethnic polygenic risk
scores improve risk prediction in diverse populations", Genetic Epidemiology 41
(2017), 811–823, https://doi.org/10.1002/gepi.22083, Materials and Methods,
"Polygenic risk score using one training population", "Polygenic risk score using
two training populations", "Polygenic risk score using one or two training
populations and genetic ancestry", and "Assessment of methods".
Liability conversion: S. H. Lee, M. E. Goddard, N. R. Wray and P. M. Visscher,
"A better coefficient of determination for genetic profile analysis",
Genetic Epidemiology 36 (2012), 214–224, https://doi.org/10.1002/gepi.21614. -/
def_wanted multiethnic_prs {Individual : Type*} (M n k : ℕ)
    (effect pValue : Fin 2 → Fin M → ℝ)
    (ldSq : Fin 2 → Fin M → Fin M → ℝ) (r2LD pT : Fin 2 → ℝ)
    (tieOrder : Fin 2 → List (Fin M))
    (horder : ∀ population, (tieOrder population).Nodup ∧
      (tieOrder population).toFinset = Finset.univ)
    (genotype : Individual → Fin M → ℝ) (pc1 : Individual → ℝ)
    (targetValidation : Fin n → Individual) (trait : Phenotype n)
    (fold : Fin n → Fin k) :
    {result : PRSMethod Individual M n k //
      (∀ population, ∀ i,
        i ∈ result.selected population ↔
          i ∈ ldClump (pValue population) (ldSq population) (r2LD population)
            (tieOrder population) ∧ pValue population i ≤ pT population) ∧
      (∀ population x, result.single population x =
        ∑ i ∈ result.selected population, effect population i * genotype x i) ∧
      (∀ population x, result.score (.one population) x =
        result.single population x) ∧
      (∀ x, result.score .two x =
        result.weights .two 0 * result.single 0 x +
          result.weights .two 1 * result.single 1 x) ∧
      (∀ x, result.score .ancestry x =
        result.weights .ancestry 0 * result.single 0 x +
          result.weights .ancestry 1 * result.single 1 x +
          result.weights .ancestry 2 * pc1 x) ∧
      (∀ model, IsMinOn
        (regressionLoss result.single pc1 targetValidation trait model Finset.univ)
        Set.univ (result.weights model)) ∧
      (∀ model, result.adjustedRSquared model =
        if model.components + 1 < n then
          ((sampleRSquared trait.values
            (fun i => result.score model (targetValidation i))).map
              (fun observed => match trait with
                | .quantitative _ => observed
                | .binary _ K P t _ _ _ _ => liabilityRSquared K P t observed)).map
            (fun r => r - (1 - r) * (model.components : ℝ) /
              ((n : ℝ) - (model.components : ℝ) - 1))
        else none) ∧
      (∀ model f, IsMinOn
        (regressionLoss result.single pc1 targetValidation trait model
          (Finset.univ.filter (fun i => fold i ≠ f)))
        Set.univ (result.foldWeights model f)) ∧
      (∀ model i, result.heldOutPrediction model i =
        let rows := Finset.univ.filter (fun l => fold l ≠ fold i)
        let yMean := (∑ l ∈ rows, trait.values l) / (rows.card : ℝ)
        let xMean := fun j =>
          (∑ l ∈ rows, componentScores result.single pc1 model j (targetValidation l)) /
            (rows.card : ℝ)
        yMean + ∑ j, result.foldWeights model (fold i) j *
          (componentScores result.single pc1 model j (targetValidation i) - xMean j)) ∧
      (∀ model, result.crossValidatedRSquared model =
        if ∀ f, (∃ i, fold i = f) ∧ (∃ i, fold i ≠ f) then
          (sampleRSquared trait.values (result.heldOutPrediction model)).map
            (fun observed => match trait with
              | .quantitative _ => observed
              | .binary _ K P t _ _ _ _ => liabilityRSquared K P t observed)
        else none)}

end WantedExt.Biology.MultiethnicPolygenicRiskScoreWanted
