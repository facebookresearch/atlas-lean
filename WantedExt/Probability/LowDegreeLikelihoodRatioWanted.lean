/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.RingTheory.MvPolynomial.Basic

open MeasureTheory

namespace WantedExt.Probability.LowDegreeLikelihoodRatio

/-- The span in `L²(Q)` of square-integrable coordinate polynomials of total degree at most `D`.
The `Lp` representation identifies functions that agree `Q`-almost everywhere. -/
public noncomputable def lowDegreeSubspace (N D : ℕ) (Q : Measure (Fin N → ℝ)) :
    Submodule ℝ (Lp ℝ 2 Q) :=
  Submodule.span ℝ {f | ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin N) ℝ D,
    MemLp (fun y => MvPolynomial.eval y p) 2 Q ∧
      (fun y => MvPolynomial.eval y p) =ᵐ[Q] f}

/-- For a sequence of testing problems with null and planted probability laws `Q n` and `P n`,
absolute continuity and a square-integrable Radon–Nikodym derivative, the degree-`D` polynomial
subspace is exactly the square-integrable polynomials modulo null almost-everywhere equality
and is finite dimensional. Its inner product is the null expectation of the product.
The low-degree likelihood ratio `lowDegreeL` is the orthogonal projection of the likelihood
ratio `L` onto this subspace. Its norm `advantage` is the square root of its null second moment
and the attained maximum of the planted mean divided by the square root of the null second
moment over nonzero elements of the subspace. No moment assumption on all coordinate
polynomials is imposed; square-integrability is required separately for each polynomial.
The denominator is an uncentered second moment.

Sources: D. Kunisky, A. S. Wein, and A. S. Bandeira, *Notes on Computational Hardness of
Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio* (2022), Definition 1.14
and the low-degree likelihood-ratio variational characterization,
https://arxiv.org/abs/1907.11636; S. B. Hopkins, *Statistical Inference and the Sum of Squares
Method*, PhD thesis, Cornell University (2018). -/
public theorem_wanted lowDegreeLikelihoodRatioAndAdvantage
    (N : ℕ → ℕ) (Q P : (n : ℕ) → Measure (Fin (N n) → ℝ))
    [hQ : ∀ n, IsProbabilityMeasure (Q n)] [hP : ∀ n, IsProbabilityMeasure (P n)]
    (hAC : ∀ n, P n ≪ Q n)
    (hL₂ : ∀ n, MemLp (fun y => ((P n).rnDeriv (Q n) y).toReal) 2 (Q n)) :
    ∀ n D : ℕ,
      let V := lowDegreeSubspace (N n) D (Q n)
      (∀ f : Lp ℝ 2 (Q n), f ∈ V ↔
        ∃ p : MvPolynomial (Fin (N n)) ℝ, p.totalDegree ≤ D ∧
          MemLp (fun y => MvPolynomial.eval y p) 2 (Q n) ∧
          (fun y => MvPolynomial.eval y p) =ᵐ[Q n] f) ∧
      ∃ hfinite : FiniteDimensional ℝ V,
        letI := hfinite
        let L := (hL₂ n).toLp (fun y => ((P n).rnDeriv (Q n) y).toReal)
        let lowDegreeL := V.starProjection L
        let advantage := ‖lowDegreeL‖
        (∀ f g : V, inner ℝ (f : Lp ℝ 2 (Q n)) (g : Lp ℝ 2 (Q n)) =
          ∫ y, f.val y * g.val y ∂Q n) ∧
        lowDegreeL ∈ V ∧
        (∀ f ∈ V, inner ℝ (L - lowDegreeL) f = 0) ∧
        advantage = Real.sqrt (∫ y, (lowDegreeL y) ^ 2 ∂Q n) ∧
        IsGreatest
          {r : ℝ | ∃ f ∈ V, 0 < (∫ y, (f y) ^ 2 ∂Q n) ∧
            r = (∫ y, f y ∂P n) / Real.sqrt (∫ y, (f y) ^ 2 ∂Q n)}
          advantage

end WantedExt.Probability.LowDegreeLikelihoodRatio
