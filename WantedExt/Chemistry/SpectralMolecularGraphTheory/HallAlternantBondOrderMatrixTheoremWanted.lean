/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Matrix.PosDef
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-! # Hall's alternant bond-order matrix theorem -/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Matrix

/-- **Hall's alternant bond-order matrix theorem.** Let `G` be bipartite with parts `V₊ = S`,
`V₋ = Sᶜ`, adjacency matrix `A`, Hückel matrix `α I + β A` with `β < 0`. Take any orthonormal
eigendecomposition `A = U diag(μ) Uᵀ`; then `P₊`, `P₀`, `P₋` (spectral projections for positive,
zero, negative eigenvalues) and `sgn(A) = P₊ - P₋` are `spectralCalculus U μ` of the corresponding
functions. For the neutral molecule (bonding orbitals doubly occupied, antibonding empty, one
electron per orbital of an orthonormal basis of the nonbonding space), the charge–bond-order
matrix `P = 2 P₊ + P₀ = chargeBondOrderMatrix U μ` satisfies:

* `P = I + sgn(A)`;
* `P` is symmetric, every charge `q_r = P r r` equals `1`, and the bond order `p_rs = P r s`
  vanishes for distinct atoms `r ≠ s` in the same part;
* if `A` is nonsingular (no nonbonding orbitals), then `|V₊| = |V₋|`, `(P / 2)² = P / 2`, and
  `P = I + A (A²)^(-1/2)`, where `(A²)^(-1/2)` is the positive definite `T` with `T² (A²) = I`;
* in that case, with `B` the `V₊ × V₋` block of `A`, the bond orders between `r ∈ V₊` and `s ∈ V₋`
  are the entries of `(B Bᵀ)^(-1/2) B`, where `(B Bᵀ)^(-1/2)` is the positive definite `T` with
  `T² (B Bᵀ) = I`.

Both positive definite inverse square roots exist (asserted in the statement) and are unique,
so the last two clauses determine `P`. The
occupation encodes `β < 0` through the sign of the adjacency eigenvalue. The statement also holds
for the empty graph, so the source's `n ≥ 1` is not needed.

Sources: G. G. Hall, *The bond orders of alternant hydrocarbon molecules*, Proc. R. Soc. Lond. A
229(1177) (1955) 251–259, https://doi.org/10.1098/rspa.1955.0085; Ivan Gutman and Oskar E.
Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted hall_bondOrderMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (U : Matrix V V ℝ) (μ : V → ℝ) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      IsOrthonormalEigendecomposition (G.adjMatrix ℝ) U μ →
      chargeBondOrderMatrix U μ = 1 + spectralCalculus U μ realSign ∧
      (chargeBondOrderMatrix U μ).IsSymm ∧
      (∀ r : V, chargeBondOrderMatrix U μ r r = 1) ∧
      (∀ r s : V, r ≠ s → (r ∈ S ↔ s ∈ S) → chargeBondOrderMatrix U μ r s = 0) ∧
      ((G.adjMatrix ℝ).det ≠ 0 →
        S.card = Sᶜ.card ∧
        (∃ T : Matrix V V ℝ, T.PosDef ∧ T * T * (G.adjMatrix ℝ * G.adjMatrix ℝ) = 1) ∧
        (∃ T : Matrix {v // v ∈ S} {v // v ∈ S} ℝ, T.PosDef ∧
          T * T * ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1) *
            ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1))ᵀ) = 1) ∧
        ((1 / 2 : ℝ) • chargeBondOrderMatrix U μ) * ((1 / 2 : ℝ) • chargeBondOrderMatrix U μ) =
          (1 / 2 : ℝ) • chargeBondOrderMatrix U μ ∧
        (∀ T : Matrix V V ℝ, T.PosDef → T * T * (G.adjMatrix ℝ * G.adjMatrix ℝ) = 1 →
          chargeBondOrderMatrix U μ = 1 + G.adjMatrix ℝ * T) ∧
        ∀ T : Matrix {v // v ∈ S} {v // v ∈ S} ℝ, T.PosDef →
          T * T * ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1) *
            ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1))ᵀ) = 1 →
          ∀ (r : {v // v ∈ S}) (s : {v // v ∉ S}),
            chargeBondOrderMatrix U μ r.1 s.1 =
              (T * (G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
                (fun v : {v // v ∉ S} => v.1)) r s)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
