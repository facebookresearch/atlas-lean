/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.RepresenterTheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Representers for relaxed pairwise metric learning

The data are real vectors `x i`. A symmetric matrix `M` predicts the relationship of a
pair `(i, j)` through `(x i - x j)ᵀ M (x i - x j)`. We use the Frobenius inner product,
not the operator norm on matrices: `MatrixSpace p` is the Euclidean space on pairs
of indices, so its squared norm is the sum of the squares of all matrix entries.

`Feasible` records the two margin inequalities and the nonnegative slacks of the
relaxed problem. There is **no positive-semidefinite constraint**. Every globally
optimal matrix is a linear combination of the training pairs' rank-one matrices.
Projection onto their span preserves all the margin scores and symmetry; the
Pythagorean identity makes a nonzero orthogonal residual strictly worse.

Source: J.-P. Vert, J. Qiu and W. S. Noble, *A new pairwise kernel for biological network
inference with support vector machines*, BMC Bioinformatics 8 (Suppl 10) (2007) S8,
https://doi.org/10.1186/1471-2105-8-S10-S8, “Distance metric learning”, equations (8)–(9),
and the proof of Theorem 1, explicitly identifying the case without the PSD constraint
as the representer theorem. The theorem below is only this relaxed statement.

The proof works for every real slack penalty `C`; that extension is derived here.
No existence of an optimizer is asserted. The definitions include zero-dimensional
vectors, an empty data set and an empty training set.
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace

namespace Domains.Biology.ComputationalBiology.RelaxedMetricLearning

/-- Real square matrices with the Frobenius inner product, indexed by pairs. -/
abbrev MatrixSpace (p : ℕ) := EuclideanSpace ℝ (Fin p × Fin p)

/-- The subspace of matrices whose entries are invariant under transposition. -/
def symmetricSpace (p : ℕ) : Submodule ℝ (MatrixSpace p) where
  carrier := {M | ∀ i j, M (i, j) = M (j, i)}
  zero_mem' := by intro i j; rfl
  add_mem' := by
    intro M N hM hN i j
    change M (i, j) + N (i, j) = M (j, i) + N (j, i)
    rw [hM, hN]
  smul_mem' := by
    intro c M hM i j
    change c * M (i, j) = c * M (j, i)
    rw [hM]

/-- The rank-one matrix `(x_i - x_j)(x_i - x_j)ᵀ` of one training pair. -/
noncomputable def pairMatrix {n p : ℕ} (x : Fin n → Fin p → ℝ)
    (t : Fin n × Fin n) : MatrixSpace p :=
  WithLp.toLp 2 fun a => (x t.1 a.1 - x t.2 a.1) * (x t.1 a.2 - x t.2 a.2)

/-- The quadratic score of a pair, expressed as its Frobenius inner product with `M`. -/
noncomputable def pairDistance {n p : ℕ} (x : Fin n → Fin p → ℝ)
    (M : MatrixSpace p) (t : Fin n × Fin n) : ℝ :=
  inner ℝ (pairMatrix x t) M

/-- The Euclidean norm on the entry-indexed space is the Frobenius norm. -/
theorem norm_sq_eq {p : ℕ} (M : MatrixSpace p) :
    ‖M‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, M (i, j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

/-- The score is the ordinary quadratic form, with no positive-definiteness assumption. -/
theorem pairDistance_eq {n p : ℕ} (x : Fin n → Fin p → ℝ)
    (M : MatrixSpace p) (t : Fin n × Fin n) :
    pairDistance x M t =
      ∑ i : Fin p, ∑ j : Fin p,
        (x t.1 i - x t.2 i) * M (i, j) * (x t.1 j - x t.2 j) := by
  simp [pairDistance, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    pairMatrix, Fintype.sum_prod_type, mul_assoc, mul_left_comm, mul_comm]

private theorem pairMatrix_mem_symmetric {n p : ℕ} (x : Fin n → Fin p → ℝ)
    (t : Fin n × Fin n) : pairMatrix x t ∈ symmetricSpace p := by
  intro i j
  change (x t.1 i - x t.2 i) * (x t.1 j - x t.2 j) =
    (x t.1 j - x t.2 j) * (x t.1 i - x t.2 i)
  exact mul_comm _ _

private theorem pairSpan_le_symmetric {n p : ℕ} (x : Fin n → Fin p → ℝ)
    (T : Finset (Fin n × Fin n)) :
    Submodule.span ℝ (Set.range fun t : {t // t ∈ T} => pairMatrix x t.1) ≤
      symmetricSpace p := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t, rfl⟩
  exact pairMatrix_mem_symmetric x t.1

/-- The relaxed constraints: a symmetric matrix, nonnegative slacks for all training pairs,
upper margin scores for interacting pairs `I`, and lower scores for non-interacting pairs `N`.
The two sets need not be disjoint for this definition; the source uses a disjoint split. -/
def Feasible {n p : ℕ} (x : Fin n → Fin p → ℝ) (I N : Finset (Fin n × Fin n))
    (M : MatrixSpace p) (γ : ℝ) (ζ : (Fin n × Fin n) → ℝ) : Prop :=
  M ∈ symmetricSpace p ∧
    (∀ t ∈ I ∪ N, 0 ≤ ζ t) ∧
    (∀ t ∈ I, pairDistance x M t ≤ γ - 1 + ζ t) ∧
    (∀ t ∈ N, γ + 1 - ζ t ≤ pairDistance x M t)

/-- The squared Frobenius norm plus the sum of the training slacks with weight `C`. -/
noncomputable def objective {n p : ℕ} (T : Finset (Fin n × Fin n)) (C : ℝ)
    (M : MatrixSpace p) (ζ : (Fin n × Fin n) → ℝ) : ℝ :=
  ‖M‖ ^ 2 + C * ∑ t ∈ T, ζ t

/-- Global optimality over all relaxed feasible triples of matrix, threshold and slacks. -/
def IsOptimal {n p : ℕ} (x : Fin n → Fin p → ℝ) (I N : Finset (Fin n × Fin n))
    (C : ℝ) (M : MatrixSpace p) (γ : ℝ) (ζ : (Fin n × Fin n) → ℝ) : Prop :=
  Feasible x I N M γ ζ ∧
    ∀ M' γ' ζ', Feasible x I N M' γ' ζ' →
      objective (I ∪ N) C M ζ ≤ objective (I ∪ N) C M' ζ'

/-- **Representer theorem for relaxed metric learning.** For finitely many real vectors and
interacting and non-interacting training pairs, every globally optimal symmetric matrix for
the squared-Frobenius-norm/slack objective is a real linear combination of the rank-one
matrices of its training pairs. All thresholds and nonnegative training slacks are optimized
together. There is no PSD constraint and no assertion that a minimizer exists. Empty data,
zero dimension and an empty training set are included. The proof also allows any real `C`
and overlapping training classes, extensions derived here.

Source: Vert, Qiu and Noble (2007), equations (8)–(9), the relaxed case in the proof of
Theorem 1 and the “Relaxation” section. The projection argument reuses the general
Frobenius/Hilbert-space Pythagorean representer lemma. -/
theorem representer {n p : ℕ} (x : Fin n → Fin p → ℝ)
    (I N : Finset (Fin n × Fin n)) (C : ℝ) (M : MatrixSpace p) (γ : ℝ)
    (ζ : (Fin n × Fin n) → ℝ) (hopt : IsOptimal x I N C M γ ζ) :
    ∃ α : {t // t ∈ I ∪ N} → ℝ,
      M = ∑ t, α t • pairMatrix x t.1 := by
  classical
  let T := I ∪ N
  let L : {t // t ∈ T} → (MatrixSpace p →L[ℝ] ℝ) :=
    fun t => InnerProductSpace.toDual ℝ (MatrixSpace p) (pairMatrix x t.1)
  obtain ⟨S, hs, hvalues, hnorm⟩ :=
    MathlibExt.Analysis.InnerProductSpace.RepresenterTheorem.exists_mem_span_norm_sq_add L M
  have hsSpan : S ∈ Submodule.span ℝ (Set.range fun t : {t // t ∈ T} =>
      pairMatrix x t.1) := by
    simpa [L] using hs
  have hdist (t : Fin n × Fin n) (ht : t ∈ T) :
      pairDistance x S t = pairDistance x M t := by
    simpa [L, pairDistance] using hvalues ⟨t, ht⟩
  have hfeas : Feasible x I N S γ ζ := by
    refine ⟨pairSpan_le_symmetric x T hsSpan, hopt.1.2.1, ?_, ?_⟩
    · intro t ht
      rw [hdist t (Finset.mem_union.mpr (Or.inl ht))]
      exact hopt.1.2.2.1 t ht
    · intro t ht
      rw [hdist t (Finset.mem_union.mpr (Or.inr ht))]
      exact hopt.1.2.2.2 t ht
  have hcost := hopt.2 S γ ζ hfeas
  change ‖M‖ ^ 2 + C * ∑ t ∈ T, ζ t ≤ ‖S‖ ^ 2 + C * ∑ t ∈ T, ζ t at hcost
  have hzero : ‖M - S‖ = 0 := by
    nlinarith [sq_nonneg ‖M - S‖, norm_nonneg (M - S)]
  have hMS : M = S := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hMSpan : M ∈ Submodule.span ℝ (Set.range fun t : {t // t ∈ T} =>
      pairMatrix x t.1) := hMS.symm ▸ hsSpan
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hMSpan
  exact ⟨α, hα.symm⟩

end Domains.Biology.ComputationalBiology.RelaxedMetricLearning
