/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Kato's cusp conditions for molecular eigenfunctions -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

open MeasureTheory

/-- The unit vector `ω(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def unitVector (t : ℝ × ℝ) : Fin 3 → ℝ :=
  ![Real.sin t.1 * Real.cos t.2, Real.sin t.1 * Real.sin t.2, Real.cos t.1]

/-- The spherical mean `(1/(4π)) ∫_{S²} h(ω) dω`, with `dω = sin θ dθ dφ`. -/
noncomputable def sphereMean (h : (Fin 3 → ℝ) → ℂ) : ℂ :=
  (1 / (4 * Real.pi) : ℝ) • ∫ t in Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
    (Real.sin t.1 : ℂ) * h (unitVector t)

/-- **Kato's cusp conditions** (Hartree units, kinetic energy `-(1/2) Δ`). Let `H_N ψ = E ψ`,
`ψ ≠ 0`, for the clamped-nuclei Hamiltonian with `Zₖ > 0` at distinct `Rₖ` on
`L²((ℝ³ × {1, …, q})^N)`; this covers the antisymmetric subspace, whose eigenvectors are
eigenvectors here. `electronicAction` includes the constant nuclear repulsion `U`, which shifts
`E` by a constant and does not change eigenvectors. Then ψ has a representative with Lipschitz
spin components, and for each spin component: (1) for electron `i` and nucleus `A`, with the
other electrons pairwise distinct and
away from all nuclei, the spherical mean of `ψ(…, R_A + r ω, …)` has right derivative
`-Z_A ψ(…, R_A, …)` at `r = 0`; (2) for electrons `i ≠ j` and a centre `X`, with `X` and the
other electrons pairwise distinct and away from the nuclei, the mean of
`ψ(…, X + (r/2) ω, …, X - (r/2) ω, …)` has right derivative `(1/2) ψ(…, X, …, X, …)`. For an
equal-spin pair in an antisymmetric state the value vanishes, so (2) gives slope `0` there.

Source: T. Kato, On the eigenfunctions of many-particle systems in quantum mechanics, Comm.
Pure Appl. Math. 10 (1957), 151–177, https://doi.org/10.1002/cpa.3160100201. -/
public theorem_wanted kato_cuspCondition :
    ∀ (N q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) (f : WaveSpace N q) (E : ℝ),
      1 ≤ q → (∀ k, 0 < Z k) → Function.Injective R →
      IsEigenpair (electronicAdmissible .distinguishable) (electronicAction Z R) f E →
      ∃ ψ : SpinWaveFn N q, (⇑f =ᵐ[configMeasure N q] onConfig ψ) ∧
        (∀ σ, ∃ L, LipschitzWith L (ψ σ)) ∧
        (∀ (σ : SpinLabels N q) (i : Fin N) (A : Fin K) (x : Positions N),
          (∀ j, j ≠ i → ∀ k, x j ≠ R k) → (∀ j l, j ≠ i → l ≠ i → j ≠ l → x j ≠ x l) →
          HasDerivWithinAt
            (fun r : ℝ => sphereMean fun ω => ψ σ (Function.update x i (R A + r • ω)))
            (-(Z A : ℂ) * ψ σ (Function.update x i (R A))) (Set.Ici 0) 0) ∧
        (∀ (σ : SpinLabels N q) (i j : Fin N) (X : Fin 3 → ℝ) (x : Positions N), i ≠ j →
          (∀ k, X ≠ R k) → (∀ l, l ≠ i → l ≠ j → X ≠ x l ∧ ∀ k, x l ≠ R k) →
          (∀ l l', l ≠ i → l ≠ j → l' ≠ i → l' ≠ j → l ≠ l' → x l ≠ x l') →
          HasDerivWithinAt (fun r : ℝ => sphereMean fun ω =>
              ψ σ (Function.update (Function.update x i (X + (r / 2) • ω)) j (X - (r / 2) • ω)))
            ((1 / 2 : ℂ) * ψ σ (Function.update (Function.update x i X) j X)) (Set.Ici 0) 0)

end WantedExt.Chemistry.StabilityOfMatter
