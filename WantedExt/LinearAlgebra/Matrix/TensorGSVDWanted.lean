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

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10 (2015),
e0121396, Mathematical Method: Tensor GSVD, “Construction” and “Existence, uniqueness and
special cases”, <https://doi.org/10.1371/journal.pone.0121396>. The Methods section uses the
classical matrix GSVD (its references [5–13]) and refers to Lemmas A and B of its S1 Appendix
for tensor existence and uniqueness. The matrix statements here use its positive, unit-column
convention; the block relation below states necessary conditions in these coordinates.
-/

open Matrix

namespace TensorGSVD

/-- Positive normalized matrix GSVD for two full-column-rank real matrices. In a prescribed
linear order on the column labels one can arrange the generalized ratios in decreasing order. -/
public theorem_wanted exists_matrixPair {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]
    [LinearOrder J] (A : Matrix K J ℝ) (B : Matrix H J ℝ)
    (hA : A.rank = Fintype.card J) (hB : B.rank = Fintype.card J) :
    ∃ g : Matrix.GSVD A B, Antitone fun a => g.σ₁ a / g.σ₂ a

/-- Existence in any positive finite number of matched modes: the row unfolding and each
column-preserving unfolding of each array must have independent columns. The factors of the
result are tied to all of these matricizations; the core is obtained by contraction. -/
public theorem_wanted exists_multiPair {K H : Type*} [Fintype K] [Fintype H] {n : ℕ}
    (d : Fin (n + 1) → ℕ) (A : Matrix K ((j : Fin (n + 1)) → Fin (d j)) ℝ)
    (B : Matrix H ((j : Fin (n + 1)) → Fin (d j)) ℝ)
    (hA : A.rank = Fintype.card ((j : Fin (n + 1)) → Fin (d j)))
    (hB : B.rank = Fintype.card ((j : Fin (n + 1)) → Fin (d j)))
    (hxA : ∀ i, (columnMode A i).rank = d i) (hxB : ∀ i, (columnMode B i).rank = d i) :
    Nonempty (MultiPair A B)

/-- Necessary relations between two normalized GSVDs of the same matrix pair: their ratios
agree after relabeling and the left frames differ by a common orthogonal change within
equal-ratio blocks. The **weighted** common right columns transform by that change. In a
simple block it is a sign. No converse about realizing prescribed transformations is asserted. -/
public theorem_wanted matrixPair_unique_blocks {K H J : Type*} [Fintype K] [Fintype H]
    [Fintype J] [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g f : Matrix.GSVD A B) :
    ∃ (e : Equiv.Perm J) (Q : Matrix J J ℝ),
      (∀ j, f.σ₁ j / f.σ₂ j = g.σ₁ (e j) / g.σ₂ (e j)) ∧ Qᵀ * Q = 1 ∧
      (∀ i j, g.σ₁ i / g.σ₂ i ≠ f.σ₁ j / f.σ₂ j → Q i j = 0) ∧
      f.left₁ = g.left₁ * Q ∧ f.left₂ = g.left₂ * Q ∧
      f.right.val * diagonal f.σ₂ = g.right.val * diagonal g.σ₂ * Q ∧
      (∀ j, (∀ i, g.σ₁ i / g.σ₂ i = g.σ₁ (e j) / g.σ₂ (e j) → i = e j) →
        (Q (e j) j = 1 ∨ Q (e j) j = -1))

end TensorGSVD
