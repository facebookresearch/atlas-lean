/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The weak rank principle -/

@[expose] public section

namespace MathlibExt.Logic.WeakRankPrincipleWanted

/-- The weak rank principle: over any field, for arbitrary natural dimensions `n < m`,
an `m × m` matrix of rank greater than `n` has no factorization into an `m × n` matrix
and an `n × m` matrix. Equivalently, the inner-product equations defining the rank
principle have no solution over the expressed field.

Source: Michal Garlík, Svyatoslav Gryaznov, Hanlin Ren and Iddo Tzameret,
"The Weak Rank Principle: Lower Bounds and Applications", STOC 2026,
https://doi.org/10.1145/3798129.3800735, Sections 1 and 4.8
(numbering as in arXiv:2608.08760v1). -/
public theorem_wanted weak_rank_principle (𝔽 : Type*) [Field 𝔽] (m n : ℕ)
    (h_nm : n < m) (A : Matrix (Fin m) (Fin m) 𝔽) (h_rank : n < A.rank) :
    ¬ ∃ (X : Matrix (Fin m) (Fin n) 𝔽) (Y : Matrix (Fin n) (Fin m) 𝔽), X * Y = A

end MathlibExt.Logic.WeakRankPrincipleWanted
