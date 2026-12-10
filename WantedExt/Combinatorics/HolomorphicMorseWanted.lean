/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Filter Topology

noncomputable def holomorphicMorseHessian {m : ℕ} (φ : EuclideanSpace ℂ (Fin m) → ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => fderiv ℂ (fun x => fderiv ℂ φ x (EuclideanSpace.single j 1)) 0
    (EuclideanSpace.single i 1)

/-- **Holomorphic Morse normal form.** Let `φ` be holomorphic near `0 ∈ ℂ^m` with `m ≥ 1`,
`φ 0 = 0`, `Dφ 0 = 0` and invertible Hessian `H`. Then there is a biholomorphic coordinate
germ `ψ` fixing `0` with `φ (ψ y) = ∑ j, (y j)^2` near `0`, and
`(det Dψ 0)^2 = 2^m / det H`.

`φ` is modelled as a total function analytic at `0`; the Hessian is the matrix of second
partials along the standard basis. Biholomorphic means analytic with an analytic local
inverse. Source: R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in
Several Variables*, expanded second edition, Cambridge University Press, 2024, §5.3,
normalization immediately before Lemma 5.9 and the lemma and proof, printed pp. 137–139
(public author PDF: https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=137). -/
theorem_wanted holomorphicMorse_normalForm {m : ℕ} (hm : 1 ≤ m)
    (φ : EuclideanSpace ℂ (Fin m) → ℂ)
    (hφ : AnalyticAt ℂ φ 0) (h0 : φ 0 = 0) (hD : fderiv ℂ φ 0 = 0)
    (hH : IsUnit (holomorphicMorseHessian φ)) :
    ∃ ψ : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m),
      AnalyticAt ℂ ψ 0 ∧
      ψ 0 = 0 ∧
      (∃ ψinv : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m),
        AnalyticAt ℂ ψinv 0 ∧
        ψinv 0 = 0 ∧
        (∀ᶠ y in 𝓝 0, ψinv (ψ y) = y) ∧
        (∀ᶠ z in 𝓝 0, ψ (ψinv z) = z)) ∧
      (∀ᶠ y in 𝓝 0, φ (ψ y) = ∑ j, (y j) ^ 2) ∧
      (LinearMap.det (↑(fderiv ℂ ψ 0) :
        EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m))) ^ 2 =
        (2 : ℂ) ^ m / (holomorphicMorseHessian φ).det
