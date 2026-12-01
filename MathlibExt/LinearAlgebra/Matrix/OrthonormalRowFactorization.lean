/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Orthonormal row factorization

This module is the initial home for an orthonormal row factorization of finite real matrices.
It will express a matrix as a product of a coefficient matrix and a matrix of orthonormal rows,
using exactly as many rows as the original matrix has rank.

The latent-signal application is the orthogonal reparameterization in J. T. Leek and J. D. Storey,
*Capturing Heterogeneity in Gene Expression Studies by Surrogate Variable Analysis*,
PLoS Genetics 3 (2007), e161, Materials and Methods, doi:10.1371/journal.pgen.0030161.
-/
