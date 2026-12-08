/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Neighboring extreme edges of a plurisubharmonic polynomial (AIM CR mappings, Problem 2)

AIM workshop Emerging applications of complexity for CR mappings, Plurisubharmonic polynomials,
Problem 2 (B. Stensønes): let `p(z, z̄, w, w̄) = ∑ p_{αβγδ} z^α z̄^β w^γ w̄^δ` be a plurisubharmonic
real-valued polynomial on `ℂ²` and `N(p) = {(a, b) : a = α + β, b = γ + δ, p_{αβγδ} ≠ 0}`. Let `Γ₁,
Γ₂` be extreme edges of `N(p)` with `Γ₁ ∩ Γ₂ ≠ ∅`, where an extreme edge is a line in `N(p)` with no
points of `N(p)` below. Can `q = ∑_{(α+β, γ+δ) ∈ Γ₁ ∪ Γ₂} p_{αβγδ} z^α z̄^β w^γ w̄^δ` be written as
the sum of two plurisubharmonic weighted homogeneous polynomials? Remark: the polynomial `q` is
plurisubharmonic but not necessarily weighted homogeneous.

This module re-exports the proved statement, and the definitions that moved with it, from
`MathlibExt.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29`, along with its
other imports `Batteries.Util.ProofWanted` and `MathlibExt.Analysis.Complex.ComplexHessian`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.ComplexHessian
public import MathlibExt.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29
