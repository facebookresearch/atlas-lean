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
RNA Sequencing Data”, *Cell Systems* 7 (2018), 284–294.e12, STAR Methods, Propositions 1–3,
equations (39)–(53). <https://doi.org/10.1016/j.cels.2018.06.011>
-/

public section

open MeasureTheory WithLp

namespace ProbabilityTheory.FixedLogMean

/-- **Geometric-mean constrained Gaussian prior (Eling et al., Propositions 1–3).**
For `q = n + 1` independent positive log-normal factors with log variance `a² > 0`, fix a
positive geometric mean `u₀`. On positive factors the restriction is equivalent to fixing the
sample log mean. A version of the conditional log law, evaluated at `log u₀`, is Gaussian with
constant mean `log u₀` and covariance `a² (I − 11ᵀ/q)`. It lies on the sum hyperplane and its
covariance has rank `q − 1`. After any one coordinate is deleted, the retained log vector has
a nonsingular Gaussian marginal with the corresponding principal covariance block; the sum fixes
the deleted coordinate.
After two distinct coordinates are deleted, either one's conditional law has mean half the
remaining sum and variance `a²/2`. Conditional kernel equalities are marginal-almost-everywhere;
the specified version at the fixed geometric mean does not depend on choosing values of an
arbitrary conditional distribution at a null observation. -/
theorem geometricMeanPrior (n : ℕ) {u₀ a : ℝ} (hu₀ : 0 < u₀) (ha : 0 < a) :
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
  refine ⟨fun u hu => geometricMean_iff hu hu₀, givenLogNormalMean hq a,
    priorKernel_apply .., ?_, ?_, ?_, ?_⟩
  · simpa only [priorKernel_apply] using concentrated hq (Real.log u₀) a
  · simpa using covariance_rank hq ha.ne'
  · intro r
    refine ⟨covariance_posDef (J := ↥(Finset.univ.erase r)) ⟨Subtype.val, Subtype.val_injective⟩
      (by simp) ha.ne', ?_, ?_⟩
    · simpa only [priorKernel_apply, Function.Embedding.coeFn_mk] using
        restrictLaw (J := ↥(Finset.univ.erase r)) hq ⟨Subtype.val, Subtype.val_injective⟩
          (Real.log u₀) a
    · simpa only [priorKernel_apply] using givenOthers r (Real.log u₀) a
  · intro i r hir
    simpa only [priorKernel_apply] using givenAllButTwo i r hir (Real.log u₀) a

end ProbabilityTheory.FixedLogMean
