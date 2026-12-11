/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Column supports of binary matrices

The support of column `j` of a binary matrix `M : Matrix ι κ Bool` with finitely many rows is the
set of rows `i` with `M i j = true`. Hujdurović, Husić, Milanič, Rizzi and Tomescu (2018,
Section 2) call it the support of the column and take the distinct column supports as the
vertices of the containment digraph of `M`.

## Main definitions

* `Matrix.colSupport M j`: the support of column `j` of `M`.

## Reference

A. Hujdurović, E. Husić, M. Milanič, R. Rizzi and A. I. Tomescu, *Perfect phylogenies via
branchings in acyclic digraphs and a generalization of Dilworth's theorem*, ACM Transactions on
Algorithms 14 (2018), no. 2, Article 20, <https://doi.org/10.1145/3182178>
(arXiv:1701.05492), Section 2.
-/

@[expose] public section

namespace Matrix

open Finset

variable {ι κ : Type*} [Fintype ι]

/-- **Support of a column of a binary matrix.** The support of column `j` of a binary matrix `M`
with finitely many rows: the set of rows `i` with `M i j = true` (Hujdurović, Husić, Milanič,
Rizzi and Tomescu 2018, Section 2). -/
def colSupport (M : Matrix ι κ Bool) (j : κ) : Finset ι :=
  {i | M i j = true}

-- Membership in a column support.
@[simp]
theorem mem_colSupport {M : Matrix ι κ Bool} {j : κ} {i : ι} :
    i ∈ M.colSupport j ↔ M i j = true := by
  simp [colSupport]

end Matrix
