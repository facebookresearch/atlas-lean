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
public import MathlibExt.LinearAlgebra.CartesianGraphCPCompletionCartesianLapMatrixAndCpEnergy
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

end CartesianGraphCPCompletion
