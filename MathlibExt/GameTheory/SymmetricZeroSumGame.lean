/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumMinimax

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Symmetric zero-sum games and their solutions

For a finite common action set over a linearly ordered field, a matrix game is symmetric when its
payoff matrix `P` satisfies `Pᵀ = -P`. We use Adler's convention that the row player pays the
column player: the row minimizes and the column maximizes `p.weights ⬝ᵥ (P *ᵥ q.weights)`.
A solution is a mixed strategy `z` with `P *ᵥ z.weights ≥ 0` componentwise. Such a strategy gives
both players a saddle point by playing `(z, z)`, and any saddle payoff is zero. For real matrices
indexed by `Fin n` with `0 < n`, the maximin and minimax in the existing (row-maximizing) API
both equal zero as well. Existence over arbitrary ordered fields is not asserted here.

## References

* Ilan Adler, "The equivalence of linear programs and zero-sum games",
  *International Journal of Game Theory* 42(1), 165–177 (2013), p. 166, equation (3) and the
  preceding definition (stated there over the reals).
-/

@[expose] public section

open Matrix Convexity

namespace MathlibExt.GameTheory

variable {K ι : Type*} [Field K] [Fintype ι]

private theorem payoff_swap {P : Matrix ι ι K} (hP : Pᵀ = -P) (x y : ι → K) :
    x ⬝ᵥ (P *ᵥ y) = -(y ⬝ᵥ (P *ᵥ x)) := by
  calc
    x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (Pᵀ *ᵥ x) := (dotProduct_transpose_mulVec P y x).symm
    _ = -(y ⬝ᵥ (P *ᵥ x)) := by rw [hP, neg_mulVec, dotProduct_neg]

variable [LinearOrder K]

/-- **Solution of a symmetric zero-sum game.** For a finite common action type `ι` over a
linearly ordered field `K`, `P` defines a symmetric game if `Pᵀ = -P`. A solution of that game
is a mixed strategy `z` whose nonnegative weights sum to `1` and for which `0 ≤ P *ᵥ z.weights`
componentwise. A row player facing `z` pays the column player at least zero for each pure row.
If `ι` is empty there are no mixed strategies. This is Adler's definition and equation (3),
p. 166, extended from `ℝ` to ordered fields and from numbered to arbitrary finite actions. -/
def IsSymmetricZeroSumSolution [IsStrictOrderedRing K] (P : Matrix ι ι K)
    (z : StdSimplex K ι) : Prop :=
  Pᵀ = -P ∧ 0 ≤ P *ᵥ z.weights

variable [IsStrictOrderedRing K]

/-- **Solutions guarantee nonnegative payoff against every mixed row.** Over a linearly ordered
field with a finite common action type, a mixed strategy `z` solves `P` exactly when `P` is
skew-symmetric and the payoff to the column player using `z` is nonnegative against every mixed
row strategy. The forward direction averages the pure row payoffs; the converse tests pure rows
to recover the componentwise condition in Adler's equation (3), p. 166. -/
theorem is_symmetric_zero_sum_solution_iff_forall_payoff_nonneg
    {P : Matrix ι ι K} {z : StdSimplex K ι} :
    IsSymmetricZeroSumSolution P z ↔ Pᵀ = -P ∧
      ∀ p : StdSimplex K ι, 0 ≤ p.weights ⬝ᵥ (P *ᵥ z.weights) := by
  constructor
  · rintro ⟨hP, hnonneg⟩
    exact ⟨hP, fun p => Finset.sum_nonneg fun i _ => mul_nonneg (p.weights_nonneg i) (hnonneg i)⟩
  · rintro ⟨hP, hnonneg⟩
    refine ⟨hP, fun i => ?_⟩
    classical
    change (0 : K) ≤ (P *ᵥ z.weights) i
    simpa only [StdSimplex.weights_single, Finsupp.single_eq_pi_single, single_dotProduct, one_mul]
      using hnonneg (StdSimplex.single i)

private theorem self_payoff_eq_zero {P : Matrix ι ι K} (hP : Pᵀ = -P) (x : ι → K) :
    x ⬝ᵥ (P *ᵥ x) = 0 := by
  have h := add_eq_zero_iff_eq_neg.mpr (payoff_swap hP x x)
  rw [← two_mul, mul_eq_zero] at h
  exact h.resolve_left two_ne_zero

/-- **A solution is a symmetric saddle point.** In a finite symmetric matrix game over a
linearly ordered field, if `z` solves the game then neither player gains by deviating from
`(z, z)` when the row player pays the column player. -/
theorem IsSymmetricZeroSumSolution.isSaddlePointOn {P : Matrix ι ι K} {z : StdSimplex K ι}
    (hz : IsSymmetricZeroSumSolution P z) :
    IsSaddlePointOn Set.univ Set.univ
      (fun p q : StdSimplex K ι => p.weights ⬝ᵥ (P *ᵥ q.weights)) z z := by
  obtain ⟨hP, hnonneg⟩ := is_symmetric_zero_sum_solution_iff_forall_payoff_nonneg.mp hz
  intro p _ q _
  have hnonpos : z.weights ⬝ᵥ (P *ᵥ q.weights) ≤ 0 := by
    rw [payoff_swap hP z.weights q.weights]
    exact neg_nonpos.mpr (hnonneg q)
  exact hnonpos.trans (hnonneg p)

/-- **A symmetric game's saddle payoff is zero.** Over a linearly ordered field, if `P` is
skew-symmetric on a finite common action type and `(p, q)` is a saddle point with the row player
paying the column player, its expected payoff is zero. This does not assume that a saddle point
exists without the given `p` and `q`. -/
theorem symmetric_zero_sum_saddle_payoff_eq_zero {P : Matrix ι ι K} (hP : Pᵀ = -P)
    {p q : StdSimplex K ι} (h : IsSaddlePointOn Set.univ Set.univ
      (fun p' q' : StdSimplex K ι => p'.weights ⬝ᵥ (P *ᵥ q'.weights)) p q) :
    p.weights ⬝ᵥ (P *ᵥ q.weights) = 0 := by
  apply le_antisymm
  · simpa only [self_payoff_eq_zero hP] using h q (Set.mem_univ q) q (Set.mem_univ q)
  · simpa only [self_payoff_eq_zero hP] using h p (Set.mem_univ p) p (Set.mem_univ p)

/-- **Real symmetric zero-sum games have value zero.** For a skew-symmetric real `n × n` payoff
matrix with `0 < n`, both the row player's maximin and the column player's minimax equal zero,
in the convention of `matrixGame_minimax` where the row player receives the payoff. -/
theorem symmetric_zero_sum_real_value_eq_zero {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = -P) :
    (⨆ p : StdSimplex ℝ (Fin n), ⨅ q : StdSimplex ℝ (Fin n),
      p.weights ⬝ᵥ (P *ᵥ q.weights)) = 0 ∧
    (⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin n),
      p.weights ⬝ᵥ (P *ᵥ q.weights)) = 0 := by
  have hInf (f : StdSimplex ℝ (Fin n) → ℝ) : (⨅ q, -f q) = -(⨆ q, f q) := by
    change sInf (Set.range (Neg.neg ∘ f)) = -sSup (Set.range f)
    rw [Set.range_comp, Set.image_neg_eq_neg, Real.sInf_neg]
  have hSup (f : StdSimplex ℝ (Fin n) → ℝ) : (⨆ p, -f p) = -(⨅ p, f p) := by
    change sSup (Set.range (Neg.neg ∘ f)) = -sInf (Set.range f)
    rw [Set.range_comp, Set.image_neg_eq_neg, Real.sSup_neg]
  have hneg :
      (⨆ p : StdSimplex ℝ (Fin n), ⨅ q : StdSimplex ℝ (Fin n),
        p.weights ⬝ᵥ (P *ᵥ q.weights)) =
      -(⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin n),
        p.weights ⬝ᵥ (P *ᵥ q.weights)) := calc
    _ = ⨆ p : StdSimplex ℝ (Fin n), ⨅ q : StdSimplex ℝ (Fin n),
          -(q.weights ⬝ᵥ (P *ᵥ p.weights)) := by
        congr with p
        congr with q
        exact payoff_swap hP p.weights q.weights
    _ = _ := by simp only [hInf, hSup]
  have heq := matrixGame_minimax hn hn P
  have h := add_eq_zero_iff_eq_neg.mpr (heq.symm.trans hneg)
  rw [← two_mul, mul_eq_zero] at h
  exact ⟨heq.trans (h.resolve_left two_ne_zero), h.resolve_left two_ne_zero⟩

end MathlibExt.GameTheory
