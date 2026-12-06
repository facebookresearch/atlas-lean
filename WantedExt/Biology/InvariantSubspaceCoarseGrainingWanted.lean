/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MarkovChain.InvariantCompression
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # Invariant-subspace coarse-graining of a transition matrix -/

@[expose] public section

namespace WantedExt.Biology.InvariantSubspaceCoarseGrainingWanted

open Matrix

/-- For positive finite numbers of cells and macrostates, let `P` be real and row-stochastic,
let `D` be positive definite and diagonal, and let `χ` have full column rank, expressed by
injectivity of `χ.mulVec`. If `P * χ = χ * Λ`, the projected matrix
`P_c = (χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)` equals `Λ` independently of the positive definite
diagonal weights. Projection commutes with every natural-number propagation time and every
real row vector. The complex spectrum of `P_c` is exactly the spectrum of `P` restricted to
the complexified column space of `χ`, including nonreal eigenvalues. The restricted operator
is specified by its action on every vector in that subspace. If `χ` is a partition of unity,
`P_c` has unit row sums; if `P_c` is also entrywise nonnegative, it is row-stochastic.

Sources: M. Lange, V. Bergen, M. Klein et al., "CellRank for directed single-cell fate mapping",
Nature Methods 19 (2022), 159–170, Methods, "Invariant subspaces of the transition matrix",
"Projecting the transition matrix" and "Properties of the invariant subspace projection",
https://doi.org/10.1038/s41592-021-01346-6; B. Reuter, K. Fackeldey and M. Weber,
"Generalized Markov modeling of nonreversible molecular kinetics", Journal of Chemical
Physics 150 (2019), 174103, https://doi.org/10.1063/1.5064530. -/
public theorem_wanted invariantSubspaceCoarseGraining
    (N n : ℕ) (hN : 0 < N) (hn : 0 < n)
    (P D : Matrix (Fin N) (Fin N) ℝ) (χ : Matrix (Fin N) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin N))
    (hD : D.PosDef) (hDdiag : D = diagonal (diag D))
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) :
    let P_c := invariantCompression P D χ
    let S := LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin
    P_c = Λ ∧
      (∀ D' : Matrix (Fin N) (Fin N) ℝ,
        D'.PosDef → D' = diagonal (diag D') → invariantCompression P D' χ = P_c) ∧
      (∀ (ρ : Fin N → ℝ) (t : ℕ),
        (ρ ᵥ* (P ^ t)) ᵥ* χ = (ρ ᵥ* χ) ᵥ* (P_c ^ t)) ∧
      (∃ f : S →ₗ[ℂ] S,
        (∀ v : S, (f v : Fin N → ℂ) = (P.map (algebraMap ℝ ℂ)) *ᵥ (v : Fin N → ℂ)) ∧
          spectrum ℂ (P_c.map (algebraMap ℝ ℂ)) = spectrum ℂ f) ∧
      (χ *ᵥ 1 = 1 →
        (∀ i : Fin n, ∑ j : Fin n, P_c i j = 1) ∧
          ((∀ i j : Fin n, 0 ≤ P_c i j) → P_c ∈ rowStochastic ℝ (Fin n)))

end WantedExt.Biology.InvariantSubspaceCoarseGrainingWanted
