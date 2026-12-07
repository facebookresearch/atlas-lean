/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.TensorGSVD

/-!
# Existence and basis ambiguity in the tensor GSVD

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, Mathematical Method: Tensor GSVD, “Construction” and “Existence, uniqueness and special
cases”, and its S1 Appendix, Lemmas A and B, <https://doi.org/10.1371/journal.pone.0121396>. The
Methods section cites its references [5–13] for the matrix GSVD, among them [7] C. F. Van Loan,
Generalizing the singular value decomposition, SIAM J. Numer. Anal. 13 (1976), 76–83,
<https://doi.org/10.1137/0713009>, and [8] C. C. Paige and M. A. Saunders, Towards a generalized
singular value decomposition, SIAM J. Numer. Anal. 18 (1981), 398–405,
<https://doi.org/10.1137/0718026>; the proof of Lemma A takes the existence of the matrix GSVDs from
[5, 6]. The matrix statements here use the paper's positive, unit-column convention; the block
relation below states necessary conditions in these coordinates.
-/

open Matrix

namespace Matrix.GSVD

/-- If $\operatorname{rank}A=\operatorname{rank}B=|J|$, then $(A,B)$ has a positive normalized
matrix GSVD `g` whose generalized ratios $\sigma_{1a}/\sigma_{2a}$ decrease along the given
linear order on the column labels `J`.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, Mathematical Method: Tensor GSVD, “Construction” (positive generalized singular values in
decreasing order of their ratios), and S1 Appendix, proof of Lemma A, which takes the existence of
the matrix GSVDs from its references [5, 6]: G. H. Golub and C. F. Van Loan, Matrix Computations,
4th ed., Johns Hopkins University Press (2012); R. A. Horn and C. R. Johnson, Matrix Analysis, 2nd
ed., Cambridge University Press (2012), <https://doi.org/10.1371/journal.pone.0121396>.

Sources: C. F. Van Loan, Generalizing the singular value decomposition, SIAM J. Numer. Anal. 13
(1976), 76–83, <https://doi.org/10.1137/0713009>; C. C. Paige and M. A. Saunders, Towards a
generalized singular value decomposition, SIAM J. Numer. Anal. 18 (1981), 398–405,
<https://doi.org/10.1137/0718026> (references [7] and [8] among the references [5–13] that the 2015
paper cites for the matrix GSVD). -/
public theorem_wanted exists_antitone {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]
    [LinearOrder J] (A : Matrix K J ℝ) (B : Matrix H J ℝ)
    (hA : A.rank = Fintype.card J) (hB : B.rank = Fintype.card J) :
    ∃ g : Matrix.GSVD A B, Antitone fun a => g.σ₁ a / g.σ₂ a

/-- Necessary relations between two normalized GSVDs `g` and `f` of the same matrix pair, with
frames $U_i,U_i'$, weights $\sigma_i,\sigma_i'$ and right factors $V,V'$: there are a
permutation $e$ and a matrix $Q$ with $Q^TQ=I$ such that
$\sigma_{1j}'/\sigma_{2j}'=\sigma_{1,e(j)}/\sigma_{2,e(j)}$, $Q_{ij}=0$ whenever
$\sigma_{1i}/\sigma_{2i}\ne\sigma_{1j}'/\sigma_{2j}'$, $U_i'=U_iQ$ for $i=1,2$ and
$V'\operatorname{diag}(\sigma_2')=V\operatorname{diag}(\sigma_2)Q$. So the ratios agree after
relabeling, the left frames differ by a common orthogonal change within equal-ratio blocks, and
the **weighted** common right columns transform by that change. If no other label of `g` has the
ratio of $e(j)$, then $Q_{e(j),j}=\pm1$. No converse about realizing prescribed transformations
is asserted.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, Mathematical Method: Tensor GSVD, “Existence, uniqueness and special cases”, and S1
Appendix, Lemma B: the basis vectors are unique except in degenerate subspaces of equal generalized
singular values and up to phase factors ±1. The relations here state the necessary part of that
uniqueness in these coordinates, with blocks of equal generalized ratios,
<https://doi.org/10.1371/journal.pone.0121396>. -/
public theorem_wanted unique_blocks {K H J : Type*} [Fintype K] [Fintype H]
    [Fintype J] [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g f : Matrix.GSVD A B) :
    ∃ (e : Equiv.Perm J) (Q : Matrix J J ℝ),
      (∀ j, f.σ₁ j / f.σ₂ j = g.σ₁ (e j) / g.σ₂ (e j)) ∧ Qᵀ * Q = 1 ∧
      (∀ i j, g.σ₁ i / g.σ₂ i ≠ f.σ₁ j / f.σ₂ j → Q i j = 0) ∧
      f.left₁ = g.left₁ * Q ∧ f.left₂ = g.left₂ * Q ∧
      f.right.val * diagonal f.σ₂ = g.right.val * diagonal g.σ₂ * Q ∧
      (∀ j, (∀ i, g.σ₁ i / g.σ₂ i = g.σ₁ (e j) / g.σ₂ (e j) → i = e j) →
        (Q (e j) j = 1 ∨ Q (e j) j = -1))

end Matrix.GSVD

namespace TensorGSVD

/-- Existence in any positive finite number of matched modes: if
$\operatorname{rank}A=\operatorname{rank}B=\prod_j d_j$ and, for every mode $i$, `columnMode A i`
and `columnMode B i` have rank $d_i$, then a `MultiPair A B` exists.
The factors of the result are tied to all of these matricizations; the core is obtained by
contraction.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, S1 Appendix, Lemma A, whose proof notes that it holds for tensors of higher-than-third
order, <https://doi.org/10.1371/journal.pone.0121396>. -/
public theorem_wanted exists_multiPair {K H : Type*} [Fintype K] [Fintype H] {n : ℕ}
    (d : Fin (n + 1) → ℕ) (A : Matrix K ((j : Fin (n + 1)) → Fin (d j)) ℝ)
    (B : Matrix H ((j : Fin (n + 1)) → Fin (d j)) ℝ)
    (hA : A.rank = Fintype.card ((j : Fin (n + 1)) → Fin (d j)))
    (hB : B.rank = Fintype.card ((j : Fin (n + 1)) → Fin (d j)))
    (hxA : ∀ i, (columnMode A i).rank = d i) (hxB : ∀ i, (columnMode B i).rank = d i) :
    Nonempty (MultiPair A B)

end TensorGSVD
