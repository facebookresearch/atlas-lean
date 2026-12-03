/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.TFAE
public import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScaling

/-! # Scaling to prescribed row and column sums -/

@[expose] public section

open Finset

namespace SinkhornMargins

variable {m n : ℕ}

/-- Let $A$ be a real $m \times n$ matrix with nonnegative entries, with $m,n\ge 1$. Let the
row and column targets $r$ and $c$ be strictly positive. The following are equivalent:

1. Positive diagonal matrices $D_1,D_2$ exist such that $D_1 A D_2$ has margins $r,c$.
2. A nonnegative matrix with the same locations of positive entries as $A$ has margins $r,c$.
3. The iteration starting at $A$ that normalizes to $r$ by rows and then to $c$ by columns is
   defined at every step. The scaled matrices converge, and the accumulated row and column
   factors converge to strictly positive factors.

Whenever these conditions hold, $\sum_i r_i=\sum_j c_j$. Convergence of the scaled matrices
alone does not suffice: the triangular kernel with rows $(1,1)$ and $(0,1)$ and unit targets
converges to the identity, which loses one of its positive entries. The square case with a
strictly positive kernel and unit targets is Sinkhorn's scaling theorem.

Source: M. Idel, *A review of matrix scaling and Sinkhorn's normal form for matrices and positive
maps*, arXiv:1609.06349v1, Theorem 4.1, items 1, 2 and 5, p. 24. -/
theorem_wanted prescribedMarginScaling_tfae
    {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hm : 0 < m) (hn : 0 < n) (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    List.TFAE [HasPositiveMarginScaling A r c, HasSameSupportMargins A r c,
      MarginScalingConverges A r c] ∧ (HasSameSupportMargins A r c → ∑ i, r i = ∑ j, c j)

end SinkhornMargins
