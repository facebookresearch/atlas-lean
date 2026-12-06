/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.Mutation
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # The mutation generator on monomials -/

@[expose] public section

namespace WantedExt.Biology.MutationGeneratorMonomialsWanted

open MathlibExt.Biology.PopulationGenetics.Diffusion

/-- For positive mutation parameters, the Wright–Fisher generator annihilates constants
and sends `x^n` to `n * (n - 1 + θ₁) / 2 * x^(n-1) - rate n * x^n`, where
`rate n = n * (n - 1 + θ₁ + θ₂) / 2` and `rate 0 = 0`. For every `N`, it restricts to a
linear endomorphism of the real polynomials of degree at most `N`, represented here by
`Polynomial.degreeLT ℝ (N + 1)`. In the ordered basis `1, x, …, x^N`, its matrix is
upper triangular with diagonal entries `-rate n`. The evaluation identity identifies this
endomorphism with the existing analytic generator at every real point.

Source: R. C. Griffiths and D. Spanò, "Diffusion processes and coalescent trees",
in Probability and Mathematical Genetics, LMS Lecture Note Series 378 (2010), 358–379,
https://doi.org/10.1017/CBO9781139107174.017, Sections 1–2, equations (1.1), (1.2),
(1.4) and (2.6), numbered as in https://arxiv.org/abs/1003.4650v1.
Here `θ₁` is mutation towards the allele, following (2.6) and the stationary-density
convention; the parameters are interchanged in the source's displayed (1.1). -/
public theorem_wanted mutationGenerator_monomials (θ₁ θ₂ : ℝ)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    let rate : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1 + (θ₁ + θ₂)) / 2
    (∀ x : ℝ, mutationGenerator θ₁ θ₂ (fun _ => 1) x = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      mutationGenerator θ₁ θ₂ (fun y => y ^ n) x =
        (n : ℝ) * ((n : ℝ) - 1 + θ₁) / 2 * x ^ (n - 1) - rate n * x ^ n) ∧
    rate 0 = 0 ∧
    (∀ N : ℕ, ∃ A : Polynomial.degreeLT ℝ (N + 1) →ₗ[ℝ]
        Polynomial.degreeLT ℝ (N + 1),
      (∀ (p : Polynomial.degreeLT ℝ (N + 1)) (x : ℝ),
        (A p).val.eval x = mutationGenerator θ₁ θ₂ (fun y => p.val.eval y) x) ∧
      let M := LinearMap.toMatrix (Polynomial.degreeLT.basis ℝ (N + 1))
        (Polynomial.degreeLT.basis ℝ (N + 1)) A
      M.IsUpperTriangular ∧ ∀ i : Fin (N + 1), M i i = -rate i.val)

end WantedExt.Biology.MutationGeneratorMonomialsWanted
