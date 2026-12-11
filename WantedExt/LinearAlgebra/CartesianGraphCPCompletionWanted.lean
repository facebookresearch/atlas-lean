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
public import MathlibExt.LinearAlgebra.CartesianGraphCPBlockUpdate

/-!
# Cartesian-product graph regularization for CP completion

An order-three canonical polyadic (CP) fit has one factor matrix per axis and one column per
component. Its graph penalty acts on the *reconstructed tensor*, not separately on its factors.
The product vertices below are `(x, y, p)`, so the last coordinate indexes the first tensor mode.
The binary observation mask is represented by the finite set of entries where it is one.

Source: Z. Li, T. Song, J. Yong and R. Kuang, *Imputation of spatially-resolved transcriptomes
by graph-regularized tensor completion*, [PLOS Computational Biology 17 (2021),
e1008218](https://doi.org/10.1371/journal.pcbi.1008218), Proposition 1, (1)–(2), p. 5, and the
Cartesian-product Laplacian on p. 6. The model uses two spatial path graphs and a weight in
$[0,1]$. The remaining wanted asks for an energy identity for arbitrary finite simple graphs and
real factor entries; its explicit component-pair formula is not stated in Proposition 1.
-/

@[expose] public section

open Matrix
open scoped BigOperators Kronecker

namespace CartesianGraphCPCompletion

variable {p y x r : ℕ}

open Classical in
/-- For finite simple graphs on all three axes, the Cartesian product Laplacian is a Kronecker
sum, and the Dirichlet energy of a CP fit is a sum over *pairs of components* of three Hadamard
products of factor Grams; cross-component terms are retained. These identities of the
regularizer do not require nonnegativity of the factors. The source's two path axes are an
instance. -/
theorem_wanted cartesian_lapMatrix_and_cp_energy (Gp : SimpleGraph (Fin p))
    (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x))
    (A : Factor p r) (B : Factor y r) (C : Factor x r) :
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
      energy G z = ∑ s, ∑ t, (Θp ⊙ Φy ⊙ Φx + Φp ⊙ Θy ⊙ Φx + Φp ⊙ Φy ⊙ Θx) s t

end CartesianGraphCPCompletion
