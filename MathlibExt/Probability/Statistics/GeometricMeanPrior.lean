/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.FixedLogMean

/-!
# The Gaussian prior under a geometric-mean constraint

Source: N. Eling, A. C. Richard, S. Richardson, J. C. Marioni and C. A. Vallejos,
“Correcting the Mean-Variance Dependency for Differential Variability Testing Using Single-Cell
RNA Sequencing Data”, *Cell Systems* 7 (2018), 284–294.e12, STAR Methods: “Identifiability and
Prior Specification”, equations (39)–(40), and “A Correlated Prior to Satisfy the Identifiability
Restriction”, Propositions 1–3, equations (41)–(53). <https://doi.org/10.1016/j.cels.2018.06.011>
-/

public section

open MeasureTheory WithLp

namespace ProbabilityTheory.FixedLogMean

/-- **Geometric-mean constrained Gaussian prior (Eling et al., Propositions 1–3).**
Let `q = n + 1` and `a > 0`. Before conditioning, the `q` positive factors are independent
log-normal variables: each log has mean zero and common variance `a²`. For a prescribed
geometric mean `u₀ > 0`, the restriction is equivalent to fixing the sample log mean at
`m = log u₀`. The conditional log-vector kernel given this statistic agrees almost everywhere
with an explicit version. At this specified `m` the version is Gaussian with mean `m` in every
coordinate and covariance `a² (I − 11ᵀ/q)` of rank `q − 1`; the log coordinates sum to `q * m`
almost surely. After deleting any one coordinate, the retained log vector has a nonsingular
Gaussian marginal and the deleted coordinate is determined by the sum. If two distinct
coordinates are deleted, then for almost every retained log vector `y`, either deleted coordinate
has Gaussian conditional law with mean `(q * m - ∑ j, y j) / 2` and variance `a² / 2`, where
`j` ranges over the retained coordinates. This last case requires `q ≥ 2`. -/
theorem geometric_mean_prior (n : ℕ) {u₀ a : ℝ} (hu₀ : 0 < u₀) (ha : 0 < a) :
    let q := n + 1
    let m := Real.log u₀
    let P := Measure.pi (fun _ : Fin q => logNormalMeasure 0 (NNReal.mk (a ^ 2) (sq_nonneg _)))
    let logs := fun u : Fin q → ℝ => toLp 2 fun j => Real.log (u j)
    let mean := fun u : Fin q → ℝ => (∑ j, Real.log (u j)) / q
    let K := priorKernel q a
    (∀ u : Fin q → ℝ, (∀ j, 0 < u j) → ((∏ j, u j) ^ (1 / (q : ℝ)) = u₀ ↔ mean u = m)) ∧
    (condDistrib logs mean P =ᵐ[P.map mean] K) ∧
    K m = multivariateGaussian (toLp 2 fun _ : Fin q => m) (covBlock q a) ∧
    (∀ᵐ x ∂K m, ∑ j, x j = q * m) ∧
    (covBlock q a : Matrix (Fin q) (Fin q) ℝ).rank = n ∧
    (∀ r : Fin q,
      let S := Finset.univ.erase r
      let Y := fun x : EuclideanSpace ℝ (Fin q) => fun j : ↥S => x j
      (covBlock q a : Matrix ↥S ↥S ℝ).PosDef ∧
      (K m).map (fun x => toLp 2 (Y x)) =
        multivariateGaussian (toLp 2 fun _ : ↥S => m) (covBlock q a) ∧
      ∀ᵐ y ∂(K m).map Y, condDistrib (fun x => x r) Y (K m) y = .dirac (q * m - ∑ j, y j)) ∧
    (∀ i r : Fin q, i ≠ r →
      let Y := fun x : EuclideanSpace ℝ (Fin q) => fun j : ↥((Finset.univ.erase r).erase i) => x j
      ∀ᵐ y ∂(K m).map Y, condDistrib (fun x => x i) Y (K m) y =
        gaussianReal ((q * m - ∑ j, y j) / 2) (a ^ 2 / 2).toNNReal) := by
  dsimp only
  have hq := Nat.zero_lt_succ n
  refine ⟨fun u hu => geometric_mean_iff hu hu₀, given_log_normal_mean hq a,
    priorKernel_apply .., ?_, ?_, ?_, ?_⟩
  · simpa only [priorKernel_apply] using concentrated hq (Real.log u₀) a
  · simpa using covariance_rank hq ha.ne'
  · intro r
    refine ⟨covariance_posDef (J := ↥(Finset.univ.erase r)) ⟨Subtype.val, Subtype.val_injective⟩
      (by simp) ha.ne', ?_, ?_⟩
    · simpa only [priorKernel_apply, Function.Embedding.coeFn_mk] using
        restrict_law (J := ↥(Finset.univ.erase r)) hq ⟨Subtype.val, Subtype.val_injective⟩
          (Real.log u₀) a
    · simpa only [priorKernel_apply] using given_others r (Real.log u₀) a
  · intro i r hir
    simpa only [priorKernel_apply] using given_all_but_two i r hir (Real.log u₀) a

end ProbabilityTheory.FixedLogMean
