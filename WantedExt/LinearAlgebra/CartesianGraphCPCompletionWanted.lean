/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import MathlibExt.LinearAlgebra.CartesianGraphCPCompletion

/-!
# Cartesian-product graph regularization for CP completion

An order-three canonical polyadic (CP) fit has one factor matrix per axis and one column per
component. Its graph penalty acts on the *reconstructed tensor*, not separately on its factors.
The product vertices below are `(x, y, p)`, so the last coordinate indexes the first tensor mode.
The binary observation mask is represented by the finite set of entries where it is one.

Source: Z. Li, T. Song, J. Yong and R. Kuang, *Imputation of spatially-resolved transcriptomes
by graph-regularized tensor completion*, PLOS Computational Biology 17 (2021), e1008218,
Proposition 1, equations (1)–(13), and S1 File. The model in Proposition 1 takes the penalty
weight in `[0, 1]`; the algebraic update below needs only a nonnegative weight.
-/

@[expose] public section

open Matrix
open scoped BigOperators Kronecker

namespace CartesianGraphCPCompletion

variable {p y x r : ℕ}

open Classical in
/-- For two path axes and an arbitrary finite simple graph on the third axis, the Cartesian
product Laplacian is a Kronecker sum. Its quadratic form on a CP fit counts the squared jump
once per undirected edge (the oriented sum counts it twice). The same number is a sum over
*pairs of components* of three Hadamard products of factor Grams; cross-component terms are
retained. These identities of the regularizer do not require nonnegativity of the factors. -/
theorem_wanted cartesian_lapMatrix_and_cp_energy (Gp : SimpleGraph (Fin p))
    (A : Factor p r) (B : Factor y r) (C : Factor x r) :
    let Gx := SimpleGraph.pathGraph x
    let Gy := SimpleGraph.pathGraph y
    let G := Gx □ (Gy □ Gp)
    let Lx := Gx.lapMatrix ℝ
    let Ly := Gy.lapMatrix ℝ
    let Lp := Gp.lapMatrix ℝ
    let Ix : Matrix (Fin x) (Fin x) ℝ := 1
    let Iy : Matrix (Fin y) (Fin y) ℝ := 1
    let Ip : Matrix (Fin p) (Fin p) ℝ := 1
    let Φp := Aᵀ * A
    let Φy := Bᵀ * B
    let Φx := Cᵀ * C
    let Θp := Aᵀ * (Lp * A)
    let Θy := Bᵀ * (Ly * B)
    let Θx := Cᵀ * (Lx * C)
    let z := fit A B C
    G.lapMatrix ℝ = Lx ⊗ₖ (Iy ⊗ₖ Ip) + Ix ⊗ₖ (Ly ⊗ₖ Ip) + Ix ⊗ₖ (Iy ⊗ₖ Lp) ∧
      energy G z = (∑ u, ∑ v, if G.Adj u v then (z u - z v) ^ 2 else 0) / 2 ∧
      energy G z = ∑ s, ∑ t, (Θp ⊙ Φy ⊙ Φx + Φp ⊙ Θy ⊙ Φx + Φp ⊙ Φy ⊙ Θx) s t

open Classical in
/-- Fix two CP factors and update the remaining factor. The two derivatives are those of the
actual half-energy and masked regularized objective along a single matrix entry. Their formulas
use only the individual graphs, factor matrices and observed entries. In particular the positive
and negative terms come from the degree and adjacency matrices, respectively, not from taking
the positive and negative parts of the *already subtracted* gradient.

For nonnegative inputs the ratio, where its denominator is positive, stays nonnegative. A fixed
entry is exactly one satisfying complementary slackness; this does not assert dual feasibility
at a zero entry. Updating a whole block with defined ratios cannot increase the objective when
the other two factors are held fixed. The updated axis is arbitrary: permuting the data, mask,
graphs and factors together gives the other two block rules. No ratio at zero denominator or
convergence of the factors is specified. -/
theorem_wanted cp_block_derivative_and_update (Gp : SimpleGraph (Fin p))
    (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x)) (Ω : Finset (Vertex p y x))
    (T : Vertex p y x → ℝ) (A : Factor p r) (B : Factor y r) (C : Factor x r) (μ : ℝ) :
    let z := fit A B C
    let J₂ (U : Factor p r) := energy (Gx □ (Gy □ Gp)) (fit U B C) / 2
    let J (U : Factor p r) := objective Gp Gy Gx Ω T μ U B C
    let Φy := Bᵀ * B
    let Φx := Cᵀ * C
    let graphPart (Kp : Matrix (Fin p) (Fin p) ℝ) (Ky : Matrix (Fin y) (Fin y) ℝ)
        (Kx : Matrix (Fin x) (Fin x) ℝ) :=
      A * (Φx ⊙ (Bᵀ * (Ky * B)) + Φy ⊙ (Cᵀ * (Kx * C))) + (Kp * A) * (Φx ⊙ Φy)
    let dataPart (v : Vertex p y x → ℝ) : Factor p r := Matrix.of fun a k =>
      ∑ u ∈ Ω, if u.2.2 = a then v u * C u.1 k * B u.2.1 k else 0
    let regGrad := graphPart (Gp.lapMatrix ℝ) (Gy.lapMatrix ℝ) (Gx.lapMatrix ℝ)
    let posPart := dataPart z + μ • graphPart (Gp.degMatrix ℝ) (Gy.degMatrix ℝ) (Gx.degMatrix ℝ)
    let negPart := dataPart T + μ • graphPart (Gp.adjMatrix ℝ) (Gy.adjMatrix ℝ) (Gx.adjMatrix ℝ)
    let step : Factor p r := Matrix.of fun a k => A a k * negPart a k / posPart a k
    (∀ a k, HasDerivAt (fun t : ℝ => J₂ (A + Matrix.single a k t)) (regGrad a k) 0) ∧
      (∀ a k, HasDerivAt (fun t : ℝ => J (A + Matrix.single a k t))
        (posPart a k - negPart a k) 0) ∧
      (0 ≤ μ → (∀ u ∈ Ω, 0 ≤ T u) → (∀ a k, 0 ≤ A a k) → (∀ b k, 0 ≤ B b k) →
        (∀ c k, 0 ≤ C c k) →
        (∀ u, 0 ≤ z u) ∧ (∀ a k, 0 ≤ posPart a k ∧ 0 ≤ negPart a k) ∧
        (∀ a k, 0 < posPart a k → 0 ≤ step a k ∧
          (step a k = A a k ↔ A a k * deriv (fun t : ℝ => J (A + Matrix.single a k t)) 0 = 0)) ∧
        ((∀ a k, 0 < posPart a k) → J step ≤ J A))

end CartesianGraphCPCompletion
