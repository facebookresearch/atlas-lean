/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import MathlibExt.Probability.BerryEsseenModel
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import MathlibExt.Probability.Statistics.GaussianSelection
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.Biology.PRSFamilyHistoryLiabilityWanted

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability
open BerryEsseenModel
open scoped ENNReal NNReal ProbabilityTheory

/-- The 5 × 5 matrix indexed by target liability, target score, first parent, second parent and
sibling, in that order, with rows `(1, V, a/2, b/2, c/2)`, `(V, V, V/2, V/2, V/2)`,
`(a/2, V/2, 1, 0, a/2)`, `(b/2, V/2, 0, 1, b/2)` and `(c/2, V/2, a/2, b/2, 1)`. The entries `a`,
`b`, `c` are the pseudo-heritability parameters of the first parent, the second parent and the
sibling. -/
noncomputable def familyCovariance (V a b c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, V, a / 2, b / 2, c / 2;
     V, V, V / 2, V / 2, V / 2;
     a / 2, V / 2, 1, 0, a / 2;
     b / 2, V / 2, 0, 1, b / 2;
     c / 2, V / 2, a / 2, b / 2, 1]

/-- The four liability coordinates in the five-coordinate family vector. -/
def liabilityCoordinate (i : Fin 4) : Fin 5 := ![0, 2, 3, 4] i

/-- Schur-complement covariance after observing the target score. -/
noncomputable def scoreCovariance (S : Matrix (Fin 5) (Fin 5) ℝ) (V : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => S (liabilityCoordinate i) (liabilityCoordinate j) -
    S (liabilityCoordinate i) 1 * S 1 (liabilityCoordinate j) / V

/-- Conditional liability means after observing the target score. -/
noncomputable def scoreMean (S : Matrix (Fin 5) (Fin 5) ℝ) (V s : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i => S (liabilityCoordinate i) 1 / V * s

/-- For a set `R` of observed relatives among the first parent, the second parent and the sibling
(indices `0`, `1`, `2`), thresholds `T` and statuses `affected`, the set of vectors `x` of the four
liabilities (target, first parent, second parent, sibling) such that, for every `j` in `R`,
`T j ≤ x (j + 1)` when `affected j` holds and `x (j + 1) < T j` otherwise. Relatives outside `R`
impose no condition; for empty `R` the set is the whole space. -/
def historyEvent (R : Finset (Fin 3)) (T : Fin 3 → ℝ) (affected : Fin 3 → Bool) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∀ j : R, if affected j then T j ≤ x j.val.succ else x j.val.succ < T j}

/-- Liability-threshold prediction from a polygenic score and family history. The population
law is the zero-mean five-coordinate Gaussian with covariance `familyCovariance`. The score
is scaled to have variance and covariance with target liability equal to `V`; calibration
uses the population case indicator. Score conditioning is an almost-everywhere identity.

For every observed-relative subset, the relative moments are normalized multivariate
truncated-Gaussian integrals, and the target moments obey Pearson–Aitken selection formulas.
The singleton refinement gives the upper- and lower-truncated normal moments explicitly.
Missing relatives are marginalized by projecting onto retained coordinates and taking the
corresponding covariance submatrix. Setting `a = b = c = h2` gives the matrix with rows
`(1, V, h2/2, h2/2, h2/2)`, `(V, V, V/2, V/2, V/2)`, `(h2/2, V/2, 1, 0, h2/2)`,
`(h2/2, V/2, 0, 1, h2/2)` and `(h2/2, V/2, h2/2, h2/2, 1)`.

The risk is the upper tail of the normal distribution matching the posterior moments;
normality of the exact posterior after threshold selection is not asserted. The offspring
threshold can be any covariate-dependent real value, or `Function.invFun normalCDF (1 - K)`,
the inverse-CDF threshold for `0 < K < 1`.

Positive semidefiniteness, positive score variance, invertibility of the observed-relative
conditioning block, positive history-event probability, and positive posterior variance for
the normal-tail formula make the conditioning and standardization well-defined.

Source: M. L. A. Hujoel, P.-R. Loh, B. M. Neale and A. L. Price, "Incorporating family history
of disease improves polygenic risk scores in diverse populations", Cell Genomics 2 (2022),
100152, STAR Methods, "PRS-FHliab", equations (3)–(5), DOI: 10.1016/j.xgen.2022.100152. -/
theorem_wanted liabilityRisk_prs_familyHistory
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin 5)) (hX : Measurable X)
    (V a b c : ℝ) (hV : 0 < V)
    (hS : (familyCovariance V a b c).PosSemidef)
    (hlaw : P.map X = multivariateGaussian 0 (familyCovariance V a b c)) :
    let S := familyCovariance V a b c
    let L : Ω → EuclideanSpace ℝ (Fin 4) :=
      fun ω => WithLp.toLp 2 fun i => X ω (liabilityCoordinate i)
    let score : Ω → ℝ := fun ω => X ω 1
    let C := scoreCovariance S V
    (∀ i : Fin 4, HasLaw (fun ω => L ω i) (gaussianReal 0 1) P) ∧
    (∀ i : Fin 4, ∀ t : ℝ,
      (∀ ω, caseInd (fun ω => L ω i) t ω = 1 ↔ t ≤ L ω i) ∧
      P.real {ω | t ≤ L ω i} = prevalence t ∧
      prevalence t = 1 - normalCDF t) ∧
    Var[score; P] = V ∧ cov[score, fun ω => L ω 0; P] = V ∧
    (∀ t : ℝ, V = corrSq P score (caseInd (fun ω => L ω 0) t) *
      (prevalence t * (1 - prevalence t) / thresholdDensity t ^ 2)) ∧
    (∀ K : ℝ, 0 < K → K < 1 →
      normalCDF (Function.invFun normalCDF (1 - K)) = 1 - K ∧
      prevalence (Function.invFun normalCDF (1 - K)) = K) ∧
    C.PosSemidef ∧
    (∀ᵐ s ∂P.map score,
      condDistrib L score P s = multivariateGaussian (scoreMean S V s) C ∧
      ∀ (R : Finset (Fin 3)) (T : Fin 3 → ℝ) (affected : Fin 3 → Bool),
        let m := scoreMean S V s
        let Q := multivariateGaussian m C
        let keep : Unit ⊕ R → Fin 4 := Sum.elim (fun _ => 0) (fun j => j.val.succ)
        let project : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Unit ⊕ R) :=
          fun x => WithLp.toLp 2 fun i => x (keep i)
        let retained := multivariateGaussian (WithLp.toLp 2 fun i => m (keep i))
          (C.submatrix keep keep)
        let retainedEvent : Set (EuclideanSpace ℝ (Unit ⊕ R)) :=
          {x | ∀ j : R, if affected j then T j ≤ x (Sum.inr j)
            else x (Sum.inr j) < T j}
        let mR : EuclideanSpace ℝ R := WithLp.toLp 2 fun j => m j.val.succ
        let D : Matrix R R ℝ := C.submatrix (fun j => j.val.succ) (fun j => j.val.succ)
        let G := multivariateGaussian mR D
        let A : Set (EuclideanSpace ℝ R) :=
          {u | ∀ j : R, if affected j then T j ≤ u j else u j < T j}
        let Gstar := G[|A]
        let eta : R → ℝ := fun j => ∫ u, u j ∂Gstar
        let W : Matrix R R ℝ := fun j k => cov[fun u => u j, fun u => u k; Gstar]
        let B : R → ℝ := fun j => ∑ k, C 0 k.val.succ * D⁻¹ k j
        let posterior := Q[|historyEvent R T affected]
        let mu := s + ∑ j, B j * (eta j - mR j)
        let v := 1 - V - (∑ j, B j * C j.val.succ 0) +
          ∑ j, ∑ k, B j * W j k * B k
        Q.map project = retained ∧
        Q.map (fun x => WithLp.toLp 2 fun j : R => x j.val.succ) = G ∧
        (IsUnit D.det → Q (historyEvent R T affected) ≠ 0 →
          posterior.map project = retained[|retainedEvent] ∧
          (∫ x, x 0 ∂posterior) = mu ∧ Var[fun x => x 0; posterior] = v ∧
          (∀ j : R, R.card = 1 → 0 < D j j →
            let z := (T j - mR j) / Real.sqrt (D j j)
            let lambda := if affected j then thresholdDensity z / prevalence z
              else -thresholdDensity z / (1 - prevalence z)
            eta j = mR j + Real.sqrt (D j j) * lambda ∧
            W j j = D j j * (1 + z * lambda - lambda ^ 2)) ∧
          (0 < v → ∀ t : ℝ,
            let risk := 1 - normalCDF ((t - mu) / Real.sqrt v)
            (gaussianReal mu v.toNNReal).real (Set.Ici t) = risk ∧
            0 ≤ risk ∧ risk ≤ 1 ∧
            (∀ K : ℝ, 0 < K → K < 1 → normalCDF t = 1 - K →
              prevalence t = K)))) ∧
    (∀ h2 : ℝ, familyCovariance V h2 h2 h2 =
      !![1, V, h2 / 2, h2 / 2, h2 / 2;
         V, V, V / 2, V / 2, V / 2;
         h2 / 2, V / 2, 1, 0, h2 / 2;
         h2 / 2, V / 2, 0, 1, h2 / 2;
         h2 / 2, V / 2, h2 / 2, h2 / 2, 1])

end WantedExt.Biology.PRSFamilyHistoryLiabilityWanted
