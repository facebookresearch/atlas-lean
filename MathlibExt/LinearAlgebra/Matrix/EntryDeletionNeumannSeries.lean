/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SetFunction.Supermodular
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith

/-!
# Neumann series of nonnegative matrices under entry deletion

For real square matrices `A` and `C` with nonnegative entries and labels `ℓ i j` on the entries,
let `M P = A + C.deleteEntries ℓ P` be the matrix obtained from `A + C` by removing the part `C`
of every entry whose label lies in the set `P`. If the Neumann series `∑ₖ (A + C) ^ k` is
summable, then for every `P` the series `∑ₖ (M P) ^ k` has sum `(1 - M P)⁻¹`, and each entry of
`(1 - M P)⁻¹` is a nonnegative, non-increasing and supermodular function of `P`. Every entry of a
power of `M P` is a sum of products of entries of `M P`, each of which is the constant `A i j`
plus a term that vanishes once its label is deleted.

## Main definitions

* `Matrix.deleteEntries A ℓ P`: replace by zero the entries of `A` whose label lies in `P`.

## Main results

* `Matrix.inv_one_sub_add_deleteEntries`: Neumann series and supermodularity of
  `P ↦ (1 - (A + C.deleteEntries ℓ P))⁻¹ i j`.
* `Matrix.linfty_opNorm_le_iff_of_nonneg`: for a matrix with nonnegative entries, the `L∞`
  operator norm is at most `c ≥ 0` exactly when every row sum is at most `c`.

## References

* Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing
  Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5 and Appendix A (proof of
  Lemma 5.2).
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, equation (1.14)
  (p. 9), Theorem 1.11 (p. 21), and Section 1.10, Corollary 1.27 with inequality (1.42) (p. 28)
  and Theorem 1.29 (pp. 29–30).
-/

@[expose] public section

namespace Matrix

open MetaMathlibExt.SetFunction

variable {m n E R : Type*}

/-- **Entry deletion along a labelling.** For labels `ℓ i j : E` of the entries of a matrix `A`
and a set `P` of labels, `A.deleteEntries ℓ P` is the matrix whose `(i, j)` entry is `A i j` if
`ℓ i j ∉ P` and `0` if `ℓ i j ∈ P`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, definition of
`B₋ₚ` before Theorem 5.1, where the entry `B i j` carries the label `(j, i)`. -/
noncomputable def deleteEntries [Zero R] (A : Matrix m n R) (ℓ : m → n → E) (P : Set E) :
    Matrix m n R :=
  of fun i j => (Pᶜ).indicator (fun _ => A i j) (ℓ i j)

/-- **Deleting no entries keeps the matrix.** `A.deleteEntries ℓ ∅ = A` for every labelling `ℓ`.

Source: immediate from the definition of `B₋ₚ` in Y. Yi, L. Shan, P. E. Paré and K. H.
Johansson, arXiv:2011.11087v1 (2020), Section 5, before Theorem 5.1. -/
theorem deleteEntries_empty [Zero R] (A : Matrix m n R) (ℓ : m → n → E) :
    A.deleteEntries ℓ ∅ = A := by
  ext i j
  simp [deleteEntries]

/-- **Row scaling commutes with entry deletion.** For a vector `d`, a labelling `ℓ` and a set
`P` of labels, `diagonal d * A.deleteEntries ℓ P = (diagonal d * A).deleteEntries ℓ P`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Section 5,
definition of `M₋ₚ = I - D + (I - X(0) - R(0)) B₋ₚ` before Theorem 5.1. -/
theorem diagonal_mul_deleteEntries [Fintype m] [DecidableEq m] [NonUnitalNonAssocSemiring R]
    (d : m → R) (A : Matrix m n R) (ℓ : m → n → E) (P : Set E) :
    diagonal d * A.deleteEntries ℓ P = (diagonal d * A).deleteEntries ℓ P := by
  ext i j
  rw [diagonal_mul]
  simp only [deleteEntries, of_apply]
  by_cases h : ℓ i j ∈ P
  · have h' : ℓ i j ∉ Pᶜ := fun h'' => h'' h
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h', mul_zero]
  · have h' : ℓ i j ∈ Pᶜ := h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h', diagonal_mul]

variable [Fintype n] [DecidableEq n] {A C : Matrix n n ℝ}

omit [Fintype n] [DecidableEq n] in
private theorem entry_props (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j)
    (ℓ : n → n → E) (i j : n) :
    (∀ P, 0 ≤ (A + C.deleteEntries ℓ P) i j) ∧
      Antitone (fun P => (A + C.deleteEntries ℓ P) i j) ∧
      IsSupermodularOn (fun P => (A + C.deleteEntries ℓ P) i j) Set.univ := by
  have key : (fun P => (A + C.deleteEntries ℓ P) i j) =
      fun P => A i j + (Pᶜ).indicator (fun _ => C i j) (ℓ i j) := by
    funext P
    rw [Matrix.add_apply]
    rfl
  rw [key]
  refine ⟨fun P => add_nonneg (hA i j) (Set.indicator_nonneg (fun _ _ => hC i j) _),
    fun P₁ P₂ h => add_le_add le_rfl (antitone_indicator_compl (ℓ i j) (hC i j) h), ?_⟩
  exact (isSupermodularOn_const (A i j)).add (isSupermodularOn_indicator_compl (ℓ i j) (C i j))

private theorem pow_props (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j) (ℓ : n → n → E)
    (k : ℕ) : ∀ i j,
    (∀ P, 0 ≤ ((A + C.deleteEntries ℓ P) ^ k) i j) ∧
      Antitone (fun P => ((A + C.deleteEntries ℓ P) ^ k) i j) ∧
      IsSupermodularOn (fun P => ((A + C.deleteEntries ℓ P) ^ k) i j) Set.univ := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero]
    refine ⟨fun P => ?_, fun _ _ _ => le_rfl, isSupermodularOn_const _⟩
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    refine ⟨fun P => Finset.sum_nonneg fun l _ =>
        mul_nonneg ((ih i l).1 P) ((entry_props hA hC ℓ l j).1 P),
      fun P₁ P₂ h => Finset.sum_le_sum fun l _ =>
        mul_le_mul ((ih i l).2.1 h) ((entry_props hA hC ℓ l j).2.1 h)
          ((entry_props hA hC ℓ l j).1 _) ((ih i l).1 _), ?_⟩
    refine isSupermodularOn_sum _ fun l _ => ?_
    exact (ih i l).2.2.mul (entry_props hA hC ℓ l j).2.2 (fun P _ => (ih i l).1 P)
      (fun P _ => (entry_props hA hC ℓ l j).1 P) ((ih i l).2.1.antitoneOn _)
      ((entry_props hA hC ℓ l j).2.1.antitoneOn _)

/-- **Neumann series of an entry-deleted nonnegative matrix and supermodularity of its
inverse.** Let `A` and `C` be real square matrices with nonnegative entries, let `ℓ` label the
entries, and put `M P = A + C.deleteEntries ℓ P`. Assume that the series `∑ₖ (A + C) ^ k` is
summable. Then for every set `P` of labels the series `∑ₖ (M P) ^ k` has sum `(1 - M P)⁻¹`, and
for all indices `i, j` and every set `Q` of labels the map `P ↦ (1 - M P)⁻¹ i j` is nonnegative,
non-increasing in `P`, and supermodular on the subsets of `Q`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Appendix A, proof of
Lemma 5.2 (`H(P) = (I - M₋ₚ)⁻¹` is entrywise nonnegative, non-increasing and supermodular);
Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, Theorem 1.11
(p. 21) for the sum of the Neumann series and Section 1.10, Corollary 1.27, inequality (1.42)
(p. 28) for the entrywise comparison of powers. -/
theorem inv_one_sub_add_deleteEntries (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j)
    (ℓ : n → n → E) (hs : Summable fun k : ℕ => (A + C) ^ k) (i j : n) (Q : Set E) :
    (∀ P, HasSum (fun k : ℕ => (A + C.deleteEntries ℓ P) ^ k)
        (1 - (A + C.deleteEntries ℓ P))⁻¹) ∧
      (∀ P, 0 ≤ (1 - (A + C.deleteEntries ℓ P))⁻¹ i j) ∧
      Antitone (fun P => (1 - (A + C.deleteEntries ℓ P))⁻¹ i j) ∧
      IsSupermodularOn (fun P => (1 - (A + C.deleteEntries ℓ P))⁻¹ i j) Q := by
  have hent : ∀ P a b, Summable fun k : ℕ => ((A + C.deleteEntries ℓ P) ^ k) a b := by
    intro P a b
    refine Summable.of_nonneg_of_le (fun k => (pow_props hA hC ℓ k a b).1 P)
      (fun k => ?_) (Pi.summable.1 (Pi.summable.1 hs a) b)
    have := (pow_props hA hC ℓ k a b).2.1 (Set.empty_subset P)
    simpa [deleteEntries_empty] using this
  have hsum : ∀ P, Summable fun k : ℕ => (A + C.deleteEntries ℓ P) ^ k :=
    fun P => Pi.summable.2 fun a => Pi.summable.2 fun b => hent P a b
  have hinv : ∀ P, (1 - (A + C.deleteEntries ℓ P))⁻¹ = ∑' k : ℕ, (A + C.deleteEntries ℓ P) ^ k :=
    fun P => inv_eq_left_inv (hsum P).tsum_pow_mul_one_sub
  have hentry : ∀ P, HasSum (fun k : ℕ => ((A + C.deleteEntries ℓ P) ^ k) i j)
      ((1 - (A + C.deleteEntries ℓ P))⁻¹ i j) := by
    intro P
    have h := (hsum P).hasSum
    rw [← hinv P] at h
    exact Pi.hasSum.1 (Pi.hasSum.1 h i) j
  refine ⟨fun P => hinv P ▸ (hsum P).hasSum, fun P => (hentry P).nonneg fun k =>
    (pow_props hA hC ℓ k i j).1 P, fun P₁ P₂ h => hasSum_le (fun k =>
    (pow_props hA hC ℓ k i j).2.1 h) (hentry P₂) (hentry P₁), ?_⟩
  exact IsSupermodularOn.of_hasSum (F := fun k P => ((A + C.deleteEntries ℓ P) ^ k) i j)
    (fun k => (pow_props hA hC ℓ k i j).2.2.mono (Set.subset_univ Q)) fun P _ => hentry P

omit [DecidableEq n] in
open scoped Matrix.Norms.Operator in
/-- **`L∞` operator norm of a nonnegative matrix.** For a real matrix `K` with nonnegative
entries and a real `c ≥ 0`, `‖K‖ ≤ c` for the `L∞` operator norm (the largest row sum of
absolute values) holds exactly when `∑ j, K i j ≤ c` for every row `i`.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
Section 1.5, equation (1.14) (p. 9). -/
theorem linfty_opNorm_le_iff_of_nonneg [Fintype m] {K : Matrix m n ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {c : ℝ} (hc : 0 ≤ c) : ‖K‖ ≤ c ↔ ∀ i, ∑ j, K i j ≤ c := by
  rw [linfty_opNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine forall_congr' fun i => ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  simp only [coe_nnNorm, Real.norm_of_nonneg (hK i _), NNReal.coe_mk, Finset.mem_univ,
    true_implies]

end Matrix
