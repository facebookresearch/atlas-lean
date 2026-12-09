/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.MethylationAgeClock
public import Mathlib.Analysis.Convex.Function

/-! # Elastic-net multi-tissue DNA methylation age predictor -/

@[expose] public section

namespace WantedExt.Biology.MethylationAgePredictorWanted

open Set
open Domains.Biology.Omics.MethylationAgeClock
open MathlibExt.Probability.Statistics.ElasticNet

/-- **Elastic-net multi-tissue DNA methylation age predictor, as a statement.** Horvath's
multi-tissue clock fits calibrated nonnegative chronological ages to beta values on a common finite
CpG platform, using an unpenalized intercept and the displayed raw-scale elastic-net criterion. The
cohort is nonempty, the penalty weight is positive, and the mixing parameter lies in `[0, 1]`.
Calibration changes from logarithmic to affine at age 20; its increasing inverse extends to all real
scores and can predict prenatal ages. Prediction uses one affine score, and acceleration subtracts
chronological age in years. For mixing below 1, the fit is unique without a design-rank assumption;
identical columns share coefficients. Positive mixing makes the slope penalty nondifferentiable at
zero when the platform is nonempty. It does not guarantee a zero coefficient or a particular support
size.

The source used 21,369 sites shared by two array generations with fewer than ten missing
values, fixed mixing at 0.5, and selected penalty 0.02255706 by cross-validation, reported as
0.0226. Its 353 nonzero clock sites are empirical data, not a universal optimization property.
Additional file 2 uses glmnet's default predictor standardization; back-transformed slopes
need not minimize the displayed raw-scale criterion at the same penalty weight. Applicability
on a common platform does not assert equal calibration quality across tissues. The grouping
conclusion below is the exact identical-column case of the qualitative grouping effect.

Sources: S. Horvath, "DNA methylation age of human tissues and cell types", Genome Biology 14
(2013), R115, Results, Materials and methods, and Additional file 2,
https://doi.org/10.1186/gb-2013-14-10-r115 (PMC4015143); H. Zou and T. Hastie,
"Regularization and variable selection via the elastic net", Journal of the Royal Statistical
Society B 67 (2005), 301–320. -/
public theorem_wanted methylationAgePredictor_specification (N P : ℕ) (hN : 0 < N)
    (X : Fin N → Fin P → Icc (0 : ℝ) 1) (age : Fin N → Ici (0 : ℝ))
    (lam α : ℝ) (hlam : 0 < lam) (hα : α ∈ Icc (0 : ℝ) 1) :
    let F := calibrate humanAdultAge
    let G := uncalibrate humanAdultAge
    let objective := elasticNetObjective (fun i j => (X i j : ℝ))
      (fun i => F (age i)) lam α
    (∀ t : ℝ, F t = if t ≤ 20 then Real.log (t + 1) - Real.log 21 else (t - 20) / 21) ∧
    ContinuousOn F (Ici 0) ∧
    StrictMonoOn F (Ici 0) ∧
    BijOn F (Ici 0) (Ici (-Real.log 21)) ∧
    (∀ y : ℝ, G y = if y ≤ 0 then 21 * Real.exp y - 1 else 21 * y + 20) ∧
    StrictMono G ∧
    BijOn G univ (Ioi (-1)) ∧
    (∀ t : ℝ, 0 ≤ t → G (F t) = t) ∧
    (∀ y : ℝ, F (G y) = y) ∧
    (∀ y : ℝ, G y < 0 ↔ y < -Real.log 21) ∧
    (∀ θ : ℝ × (Fin P → ℝ), objective θ =
      (1 / (2 * (N : ℝ))) * ∑ i, (F (age i) - θ.1 - ∑ j, θ.2 j * (X i j : ℝ)) ^ 2 +
      lam * (((1 - α) / 2) * ∑ j, θ.2 j ^ 2 + α * ∑ j, |θ.2 j|)) ∧
    (∀ θ : ℝ × (Fin P → ℝ),
      IsClockFit humanAdultAge lam α X age θ ↔ IsMinOn objective univ θ) ∧
    (∃ θ : ℝ × (Fin P → ℝ), IsClockFit humanAdultAge lam α X age θ) ∧
    (α < 1 → StrictConvexOn ℝ univ objective ∧
      ∃! θ : ℝ × (Fin P → ℝ), IsClockFit humanAdultAge lam α X age θ) ∧
    (0 < P → 0 < α → ¬ DifferentiableAt ℝ (elasticNetPenalty (ι := Fin P) α) 0) ∧
    (∀ θ : ℝ × (Fin P → ℝ), IsClockFit humanAdultAge lam α X age θ →
      (∀ x : Fin P → Icc (0 : ℝ) 1,
        dnamAge humanAdultAge θ (fun j => (x j : ℝ)) =
          G (θ.1 + ∑ j, θ.2 j * (x j : ℝ))) ∧
      (∀ (x : Fin P → Icc (0 : ℝ) 1) (t : Ici (0 : ℝ)),
        ageAcceleration humanAdultAge θ (fun j => (x j : ℝ)) t =
          dnamAge humanAdultAge θ (fun j => (x j : ℝ)) - t) ∧
      (∀ x : Fin P → Icc (0 : ℝ) 1,
        -1 < dnamAge humanAdultAge θ (fun j => (x j : ℝ))) ∧
      (∀ x z : Fin P → Icc (0 : ℝ) 1,
        dnamAge humanAdultAge θ (fun j => (x j : ℝ)) <
            dnamAge humanAdultAge θ (fun j => (z j : ℝ)) ↔
          linearScore θ (fun j => (x j : ℝ)) < linearScore θ (fun j => (z j : ℝ))) ∧
      (α < 1 → ∀ j k : Fin P, (∀ i : Fin N, X i j = X i k) → θ.2 j = θ.2 k))

end WantedExt.Biology.MethylationAgePredictorWanted
