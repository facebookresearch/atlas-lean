/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.AlgebraicDecisionTree
public import MathlibExt.Algorithms.DominatedIntervalFilter
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.FinCases

/-!
# Alignment filtering is as hard as integer element distinctness

The alignment filter of `MathlibExt.Algorithms.DominatedIntervalFilter` keeps the segments that
are not covered at every position by a segment of strictly higher score. This module states the
filtering problem as a yes/no problem in the bounded-order algebraic decision-tree model of
`Cslib.Algorithms.Lean.Geometry.AlgebraicDecisionTree`: a tree on `3 * n` real coordinates reads
`n` integer segments `[b i, e i]` with `b i ≤ e i` and integer scores `w i` through
`segmentInput b e w`, and decides the all-good problem (`DecidesAllGood`) when it answers yes
exactly when no segment is redundant. Integer element distinctness
(`DecidesIntegerDistinctness`) asks whether `n` integers are pairwise distinct.

Following the proof of Theorem 2 of Jain, Koren, Dilthey, Phillippy and Aluru (2018), the integer
`x i` becomes the segment `[x i, x i]` with score `i`, so the integers are distinct exactly when
every segment is good. Substituting that affine map into the tests of a tree of order `d` gives a
tree of the same order and the same height deciding integer element distinctness
(`exists_decidesIntegerDistinctness_of_decidesAllGood`). Hence every lower bound
`c * n * Real.log n` on the height of trees of order `d` deciding integer element distinctness
for `n ≥ N₀` is also a lower bound for the all-good problem
(`le_height_of_decidesAllGood`). Lubiw and Rácz (1991) proved such a bound for every fixed order;
it is recorded in `WantedExt`.

## References

* C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for
  computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3,
  Theorem 2 and its proof, <https://doi.org/10.1093/bioinformatics/bty597>.
* A. Lubiw and A. Rácz, "A lower bound for the integer element distinctness problem",
  Information and Computation 94(1) (1991), 83–92, Theorem 1,
  <https://doi.org/10.1016/0890-5401(91)90034-Y>.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.AlignmentFilterLowerBound

open MathlibExt.Algorithms.DominatedIntervalFilter Cslib.Algorithms.Lean.Geometry

/-- **Real input vector of integer segments.** For integer starts `b`, stops `e` and scores `w`
of `n` segments, the vector on `3 * n` real coordinates whose coordinate
`finProdFinEquiv (c, i)` is `b i`, `e i` or `w i` for `c = 0`, `1` or `2`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, proof of Theorem 2, <https://doi.org/10.1093/bioinformatics/bty597>. -/
noncomputable def segmentInput {n : ℕ} (b e w : Fin n → ℤ) : Fin (3 * n) → ℝ := fun k =>
  ((![b, e, w] (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 : ℤ) : ℝ)

/-- **Integer segments of an input.** For integer starts `b`, stops `e` and scores `w` with
`b i ≤ e i`, the family of segments `[b i, e i]` with scores `w i`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def segmentsOf {n : ℕ} (b e w : Fin n → ℤ) (h : ∀ i, b i ≤ e i) : Fin n → Segment ℤ :=
  fun i => ⟨b i, e i, w i, h i⟩

/-- **Tree deciding the all-good problem.** A tree of order `d` on `3 * n` real coordinates
decides the all-good problem when, for all integer starts `b`, stops `e` and scores `w` with
`b i ≤ e i`, its answer on `segmentInput b e w` is yes exactly when no segment of
`segmentsOf b e w h` is redundant.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Theorem 2, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def DecidesAllGood {n d : ℕ} [NeZero n] [NeZero d] (T : AlgebraicDecisionTree (3 * n) d) :
    Prop :=
  ∀ (b e w : Fin n → ℤ) (h : ∀ i, b i ≤ e i),
    (T.run (segmentInput b e w)).1 = true ↔ ∀ i, ¬ IsRedundant (segmentsOf b e w h) i

/-- **Tree deciding integer element distinctness.** A tree of order `d` on `n` real coordinates
decides integer element distinctness when, for every integer vector `x`, its answer on `x`, read
as a real vector, is yes exactly when `x` is injective.

Source: A. Lubiw and A. Rácz, "A lower bound for the integer element distinctness problem",
Information and Computation 94(1) (1991), 83–92, Section 1,
<https://doi.org/10.1016/0890-5401(91)90034-Y>. -/
def DecidesIntegerDistinctness {n d : ℕ} [NeZero n] [NeZero d]
    (T : AlgebraicDecisionTree n d) : Prop :=
  ∀ x : Fin n → ℤ, (T.run fun i => (x i : ℝ)).1 = true ↔ Function.Injective x

private theorem totalDegree_bind₁_le {N M : ℕ} (σ : Fin N → MvPolynomial (Fin M) ℝ)
    (hσ : ∀ k, (σ k).totalDegree ≤ 1) (f : MvPolynomial (Fin N) ℝ) :
    (MvPolynomial.bind₁ σ f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hσ i)).trans ?_
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hm

private theorem eval_bind₁ {N M : ℕ} (x : Fin M → ℝ) (σ : Fin N → MvPolynomial (Fin M) ℝ)
    (f : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ σ f) =
      MvPolynomial.eval (fun k => MvPolynomial.eval x (σ k)) f :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) x σ f

/-- Substitute polynomials of total degree at most one into every test of a tree. -/
private noncomputable def substTree {N M d : ℕ} [NeZero N] [NeZero M] [NeZero d]
    (σ : Fin N → MvPolynomial (Fin M) ℝ) (hσ : ∀ k, (σ k).totalDegree ≤ 1) :
    AlgebraicDecisionTree N d → AlgebraicDecisionTree M d
  | .leaf a => .leaf a
  | .branch f hf neg zero pos =>
    .branch (MvPolynomial.bind₁ σ f) ((totalDegree_bind₁_le σ hσ f).trans hf)
      (substTree σ hσ neg) (substTree σ hσ zero) (substTree σ hσ pos)

private theorem run_substTree {N M d : ℕ} [NeZero N] [NeZero M] [NeZero d]
    (σ : Fin N → MvPolynomial (Fin M) ℝ) (hσ : ∀ k, (σ k).totalDegree ≤ 1)
    (T : AlgebraicDecisionTree N d) (x : Fin M → ℝ) :
    (substTree σ hσ T).run x = T.run fun k => MvPolynomial.eval x (σ k) := by
  induction T with
  | leaf a => simp [substTree]
  | branch f hf neg zero pos ihn ihz ihp =>
    simp only [substTree, AlgebraicDecisionTree.run_branch, eval_bind₁, ihn, ihz, ihp]

private theorem height_substTree {N M d : ℕ} [NeZero N] [NeZero M] [NeZero d]
    (σ : Fin N → MvPolynomial (Fin M) ℝ) (hσ : ∀ k, (σ k).totalDegree ≤ 1)
    (T : AlgebraicDecisionTree N d) : (substTree σ hσ T).height = T.height := by
  induction T with
  | leaf a => simp [substTree]
  | branch f hf neg zero pos ihn ihz ihp =>
    simp only [substTree, AlgebraicDecisionTree.height_branch, ihn, ihz, ihp]

/-- The affine map sending `x` to the segments `[x i, x i]` with scores `i`. -/
private noncomputable def reductionMap (n : ℕ) : Fin (3 * n) → MvPolynomial (Fin n) ℝ :=
  fun k => ![MvPolynomial.X (finProdFinEquiv.symm k).2, MvPolynomial.X (finProdFinEquiv.symm k).2,
    MvPolynomial.C (((finProdFinEquiv.symm k).2 : ℕ) : ℝ)] (finProdFinEquiv.symm k).1

private theorem totalDegree_reductionMap (n : ℕ) (k : Fin (3 * n)) :
    (reductionMap n k).totalDegree ≤ 1 := by
  unfold reductionMap
  generalize finProdFinEquiv.symm k = q
  obtain ⟨c, i⟩ := q
  fin_cases c
  · simp [MvPolynomial.totalDegree_X]
  · simp [MvPolynomial.totalDegree_X]
  · exact (le_of_eq (MvPolynomial.totalDegree_C _)).trans zero_le_one

private theorem eval_reductionMap {n : ℕ} (x : Fin n → ℤ) (k : Fin (3 * n)) :
    MvPolynomial.eval (fun i => (x i : ℝ)) (reductionMap n k) =
      segmentInput x x (fun i => ((i : ℕ) : ℤ)) k := by
  unfold reductionMap segmentInput
  generalize finProdFinEquiv.symm k = q
  obtain ⟨c, i⟩ := q
  fin_cases c <;> simp

private theorem allGood_iff_injective {n : ℕ} (x : Fin n → ℤ) :
    (∀ i, ¬ IsRedundant (segmentsOf x x (fun i => ((i : ℕ) : ℤ)) fun _ => le_rfl) i) ↔
      Function.Injective x := by
  constructor
  · intro h i j hij
    by_contra hne
    have key : ∀ a b : Fin n, a < b → x a = x b → False := by
      intro a b hab hxab
      refine h a fun y hy => ⟨b, ?_, ?_⟩
      · simp only [segmentsOf, Segment.Covers] at hy ⊢
        omega
      · simpa [segmentsOf] using hab
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hlt hij
    · exact key j i hlt hij.symm
  · intro hx i hred
    obtain ⟨j, hj, hlt⟩ := hred (x i) ⟨le_rfl, le_rfl⟩
    have hji : j = i := hx (by simp only [segmentsOf, Segment.Covers] at hj; omega)
    subst hji
    exact lt_irrefl _ hlt

/-- **Reduction from integer element distinctness.** For `n ≥ 1` and order `d ≥ 1`, every
algebraic decision tree of order `d` on `3 * n` real coordinates deciding the all-good problem
yields a tree of order `d` on `n` real coordinates, of the same height, deciding integer element
distinctness.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, proof of Theorem 2, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem exists_decidesIntegerDistinctness_of_decidesAllGood {n d : ℕ} [NeZero n] [NeZero d]
    (T : AlgebraicDecisionTree (3 * n) d) (hT : DecidesAllGood T) :
    ∃ T' : AlgebraicDecisionTree n d, DecidesIntegerDistinctness T' ∧ T'.height = T.height := by
  refine ⟨substTree (reductionMap n) (totalDegree_reductionMap n) T, fun x => ?_,
    height_substTree _ _ _⟩
  rw [run_substTree]
  have hin : (fun k => MvPolynomial.eval (fun i => (x i : ℝ)) (reductionMap n k)) =
      segmentInput x x (fun i => ((i : ℕ) : ℤ)) := funext (eval_reductionMap x)
  rw [hin, hT x x _ fun _ => le_rfl]
  exact allGood_iff_injective x

/-- **Theorem 2: lower bounds transfer to alignment filtering.** Let `d ≥ 1`, `c` real and `N₀`
natural. Suppose that for every `n ≥ N₀` with `n ≥ 1`, every algebraic decision tree of order
`d` on `n` real coordinates deciding integer element distinctness has height at least
`c * n * Real.log n`. Then for every `n ≥ N₀` with `n ≥ 1`, every algebraic decision tree of
order `d` on `3 * n` real coordinates deciding the all-good problem has height at least
`c * n * Real.log n`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Theorem 2 and its proof, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem le_height_of_decidesAllGood {d : ℕ} [NeZero d] {c : ℝ} {N₀ : ℕ}
    (h : ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n d),
      DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height)
    {n : ℕ} (hn : N₀ ≤ n) [NeZero n] (T : AlgebraicDecisionTree (3 * n) d)
    (hT : DecidesAllGood T) : c * n * Real.log n ≤ T.height := by
  obtain ⟨T', hT', hh⟩ := exists_decidesIntegerDistinctness_of_decidesAllGood T hT
  have := h n hn T' hT'
  rwa [hh] at this

end Domains.Biology.ComputationalBiology.AlignmentFilterLowerBound
