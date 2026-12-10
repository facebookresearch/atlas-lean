/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Degenerate first-order Rayleigh–Schrödinger perturbation theory -/

open Asymptotics Filter Topology
open scoped BigOperators

namespace WantedExt.Physics

/-- For a finite-dimensional complex inner-product space, Hermitian operators `H₀` and `V`,
and a real eigenvalue `E₀` of `H₀` with full eigenspace of dimension `g ≥ 1`, the compression
`W` of `V` to that eigenspace is Hermitian. Its real eigenvalues `shift`, listed increasingly
with multiplicity, are the first-order energy shifts of `H₀ + λ V`.

There are real-analytic energy and eigenvector branches on an interval about zero, orthonormal
at each parameter, with quadratic big-O energy remainders. Their values at zero form an
orthonormal eigenbasis of `W`. A simple shift determines its normalized zeroth-order state
up to a unit complex phase and gives a linear lower bound on its energy separation from every
other branch emerging from `E₀`. In every orthonormal basis of the full eigenspace, the secular
determinant factors as the product of the shifts minus the spectral parameter, including
multiplicity. Only the shifts are ordered; the energy branches need not remain ordered for
negative parameters.

Sources: T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Springer, 1976,
Chapter II, Sections 6.1–6.2, https://doi.org/10.1007/978-3-642-66282-9;
J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed., Cambridge University
Press, 2020, Section 5.2, https://doi.org/10.1017/9781108587280. -/
public theorem_wanted degenerate_first_order_rayleigh_schrodinger
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [FiniteDimensional ℂ ℋ] (H₀ V : Module.End ℂ ℋ)
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric) (E₀ : ℝ)
    (hE₀ : Module.End.HasEigenvalue H₀ (E₀ : ℂ)) (g : ℕ) (hg : 1 ≤ g)
    (hdim : Module.finrank ℂ (Module.End.eigenspace H₀ (E₀ : ℂ)) = g) :
    let S := Module.End.eigenspace H₀ (E₀ : ℂ)
    let P₀ := S.orthogonalProjectionOnto
    let W : Module.End ℂ S := P₀.toLinearMap ∘ₗ V ∘ₗ S.subtype
    let H : ℝ → Module.End ℂ ℋ := fun t => H₀ + (t : ℂ) • V
    W.IsSymmetric ∧
    ∃ (shift : Fin g → ℝ) (b : OrthonormalBasis (Fin g) ℂ S)
      (energy : Fin g → ℝ → ℝ) (ψ : Fin g → ℝ → ℋ) (ε : ℝ),
      0 < ε ∧
      Monotone shift ∧
      (∀ μ : ℝ, Module.finrank ℂ (Module.End.eigenspace W (μ : ℂ)) =
        Nat.card {i : Fin g // shift i = μ}) ∧
      (∀ i : Fin g, W (b i) = (shift i : ℂ) • b i) ∧
      (∀ i : Fin g, AnalyticOnNhd ℝ (energy i) (Set.Ioo (-ε) ε) ∧
        AnalyticOnNhd ℝ (ψ i) (Set.Ioo (-ε) ε)) ∧
      (∀ t : ℝ, |t| < ε → Orthonormal ℂ (fun i : Fin g => ψ i t) ∧
        ∀ i : Fin g, H t (ψ i t) = (energy i t : ℂ) • ψ i t) ∧
      (∀ i : Fin g, energy i 0 = E₀ ∧ ψ i 0 = (b i : ℋ) ∧
        (fun t : ℝ => energy i t - (E₀ + t * shift i)) =O[𝓝 0]
          (fun t : ℝ => t ^ 2)) ∧
      (∀ i : Fin g, Module.finrank ℂ (Module.End.eigenspace W (shift i : ℂ)) = 1 →
        (∀ u : S, ‖u‖ = 1 → W u = (shift i : ℂ) • u →
          ∃ c : ℂ, ‖c‖ = 1 ∧ u = c • b i) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
          ∀ j : Fin g, j ≠ i → shift j ≠ shift i ∧
            ∀ t : ℝ, 0 < |t| → |t| < δ →
              |shift i - shift j| / 2 * |t| ≤ |energy i t - energy j t| ∧
              energy i t ≠ energy j t) ∧
      (∀ (φ : OrthonormalBasis (Fin g) ℂ S) (z : ℂ),
        Matrix.det (fun a b : Fin g =>
          inner ℂ (φ a : ℋ) (V (φ b : ℋ)) - (if a = b then z else 0)) =
          ∏ i : Fin g, ((shift i : ℂ) - z))

end WantedExt.Physics
