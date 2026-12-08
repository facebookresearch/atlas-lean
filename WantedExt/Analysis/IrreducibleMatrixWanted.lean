/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.Irreducible
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace MetaMathlibExt.Matrix

/-- **Support irreducibility and permuted block upper triangular forms, as a statement.**
A real or complex square matrix of positive dimension is support-irreducible exactly when
no permutation matrix makes it block upper triangular with two positive-size diagonal blocks.
The split `0 < k < n` gives blocks of sizes `k` and `n - k`. The reused support predicate means
that every vertex reaches every other along nonzero off-diagonal entries directed from row to
column, allowing paths of length zero; in particular every one-dimensional matrix qualifies.
The `RCLike` scalar interface includes both real and complex matrices, and `hn` retains the
source's nonempty finite dimension.

Sources: J. W. Demmel, Math 221 (Fall 2024), Lecture 12 (12 November), definition before
Theorem 2, <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>;
Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §4.2.3,
proof of Theorem 4.7, <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>. -/
theorem_wanted isSupportIrreducible_iff_no_permuted_zero_lower_block
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsSupportIrreducible A ↔
      ¬ ∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
        ∀ i j : Fin n, k ≤ i.val → j.val < k →
          (σ.permMatrix 𝕜 * A * (σ.permMatrix 𝕜).transpose) i j = 0

end MetaMathlibExt.Matrix
