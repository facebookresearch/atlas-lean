/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CumulativeBestResponse
public import MathlibExt.GameTheory.OptimisticHedgeFixedPoint
public import MathlibExt.GameTheory.Regret
public import MathlibExt.GameTheory.SupportEnumeration

/-!
# Regrets, duality gaps and cycling in matrix games

Two players repeatedly play the matrix game `A : Matrix (Fin m) (Fin n) ℝ` (row maximizes
`u(p, q) = p.weights ⬝ᵥ (A *ᵥ q.weights)`, column minimizes) with mixed strategies `p t`, `q t`
in rounds `t < T`. The cumulative regret of the row player against the pure row `i` is
`rowRegret A p q i = ∑ₜ u(i, q t) - ∑ₜ u(p t, q t)` and that of the column player against the
pure column `j` is `colRegret A p q j = ∑ₜ u(p t, q t) - ∑ₜ u(p t, j)`. Regrets against pure
comparators control regrets against mixed ones, because payoffs are linear. In the canonical
regret vocabulary of `MathlibExt.GameTheory.Regret`, these are expected loss minus cumulative loss
with opposite signs: the row player, who maximizes, has the losses `-(A *ᵥ q t)`, and the column
player, who minimizes, has the losses `p t ᵥ* A`. So a bound on every pure-comparator regret is
exactly a bound on the external regret `Regret.externalRegret`.

The *duality gap* of a pair `(p, q)` is `maxᵢ u(i, q) - minⱼ u(p, j)`; it is nonnegative.
`MathlibExt.GameTheory.OptimisticHedge.dualityGap` uses the opposite convention, a loss matrix
whose row player minimizes: the same game in the convention here has the transposed matrix and
the players swapped (`dualityGap_transpose_eq_optimisticHedge`). Summing
the two regrets, the stage payoffs `u(p t, q t)` cancel, since they enter the two regrets with
opposite signs, and the gap of the average strategies is at most `(Rrow + Rcol) / T`. The proof
reuses `NoRegretEquilibrium.no_regret_approx_saddle`.

Small regret controls the averages, not the play itself. In matching pennies (the matrix
`SupportEnumeration.matchingPenniesA` with real entries) the deterministic
cycle `(0, 0), (0, 1), (1, 1), (1, 0), …` through all four pure profiles has, on *every* prefix,
regret at most `0` for the row player and at most `2` for the column player against every fixed
action, and regret `0` at the end of each block of four rounds. The duality gap of the average
strategies after `T > 0` rounds is `0` when `4` divides `T` and `2 / T` otherwise. Yet every
profile actually played is pure, with duality gap `2`, so the gap of the last iterate does not
tend to `0`. This is a play path chosen to exhibit the phenomenon, not the orbit of a specific
learning algorithm such as Hedge or fictitious play.

## Main results

* `rowRegret`, `colRegret`, `dualityGap`.
* `rowRegret_add_colRegret_div`: the exact identity
  `(rowRegret i + colRegret j) / T = u(i, q̄) - u(p̄, j)`.
* `le_of_rowRegret_le`, `le_of_colRegret_le`: pure comparators control mixed ones.
* `rowRegret_eq_expectedLoss_sub_cumulativeLoss`, `colRegret_eq_expectedLoss_sub_cumulativeLoss`,
  `rowRegret_le_iff_externalRegret_le`, `colRegret_le_iff_externalRegret_le`: the bridge to
  `Regret.expectedLoss`, `Regret.cumulativeLoss` and `Regret.externalRegret`.
* `payoff_avg_sub_le`, `dualityGap_avg_le`, `dualityGap_avg_le_of_externalRegret_le`: the gap of
  the averages is at most `(Rrow + Rcol) / T`, from pure-comparator or external regret bounds.
* `dualityGap_nonneg`, `sub_le_dualityGap`.
* `dualityGap_transpose_eq_optimisticHedge`: `dualityGap Aᵀ q p` is
  `OptimisticHedge.dualityGap A (p, q)`.
* `cycle_rowRegret_bounds`, `cycle_colRegret_bounds`, `cycle_rowRegret_of_mod_four_eq_zero`,
  `cycle_colRegret_of_mod_four_eq_zero`: bounded regrets on every prefix of the matching-pennies
  cycle, zero at block ends.
* `cycle_dualityGap_avg_eq`: the gap of the averages after `T > 0` rounds is `0` when `4` divides
  `T` and `2 / T` otherwise; `cycle_dualityGap_avg_le` is the upper bound `2 / T` and
  `cycle_dualityGap_avg_block` the block-end specialization.
* `dualityGap_matchingPennies_single`, `cycle_dualityGap_last`: every pure profile, in particular
  each one played, has gap `2`.

## References

* A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan et al.
  (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 4, §4.4, the
  minimax argument after Theorem 4.9 (`v_max - v_min ≤ 2 R / T`).
* Y. Freund and R. E. Schapire, *Adaptive game playing using multiplicative weights*, Games and
  Economic Behavior 29 (1999), 79–103.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MatrixGameCycling

open Matrix Convexity Finset
open MathlibExt.Probability.LearningTheory.NoRegretEquilibrium
open MathlibExt.GameTheory.CumulativeBestResponse

/-! ### Regrets against pure comparators -/

/-- The row player's cumulative regret against the pure row `i`. -/
noncomputable def rowRegret {m n T : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin T → StdSimplex ℝ (Fin m)) (q : Fin T → StdSimplex ℝ (Fin n)) (i : Fin m) : ℝ :=
  ∑ t, (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ (q t).weights) -
    ∑ t, (p t).weights ⬝ᵥ (A *ᵥ (q t).weights)

/-- The column player's cumulative regret against the pure column `j`. -/
noncomputable def colRegret {m n T : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin T → StdSimplex ℝ (Fin m)) (q : Fin T → StdSimplex ℝ (Fin n)) (j : Fin n) : ℝ :=
  ∑ t, (p t).weights ⬝ᵥ (A *ᵥ (q t).weights) -
    ∑ t, (p t).weights ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights)

/-- **Stage payoffs cancel.** The sum of the two pure regrets, divided by `T`, is exactly the
advantage of the pure row `i` against the average column strategy over the average row strategy
against the pure column `j`. -/
theorem rowRegret_add_colRegret_div {m n T : ℕ} (hT : 0 < T) (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin T → StdSimplex ℝ (Fin m)) (q : Fin T → StdSimplex ℝ (Fin n)) (i : Fin m)
    (j : Fin n) :
    (rowRegret A p q i + colRegret A p q j) / T =
      (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ (avgStrategy hT q).weights) -
        (avgStrategy hT p).weights ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) := by
  rw [dotProduct_mulVec_avgStrategy_right, dotProduct_mulVec_avgStrategy_left, rowRegret,
    colRegret]
  ring

/-- Regret bounds against all pure rows give the same bound against every mixed row. -/
theorem le_of_rowRegret_le {m n T : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin T → StdSimplex ℝ (Fin m)) (q : Fin T → StdSimplex ℝ (Fin n)) {R : ℝ}
    (h : ∀ i, rowRegret A p q i ≤ R) (x : StdSimplex ℝ (Fin m)) :
    (∑ t, x.weights ⬝ᵥ (A *ᵥ (q t).weights)) / T -
      (∑ t, (p t).weights ⬝ᵥ (A *ᵥ (q t).weights)) / T ≤ R / T := by
  have hx : ∑ t, x.weights ⬝ᵥ (A *ᵥ (q t).weights) =
      ∑ i, x.weights i * ∑ t, (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ
        (A *ᵥ (q t).weights) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => payoff_eq_sum_rows A x _
  have key : ∑ t, x.weights ⬝ᵥ (A *ᵥ (q t).weights) -
      ∑ t, (p t).weights ⬝ᵥ (A *ᵥ (q t).weights) = ∑ i, x.weights i * rowRegret A p q i := by
    rw [hx]
    simp only [rowRegret, mul_sub, sum_sub_distrib]
    rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (key ▸ sum_weights_mul_le x h) (Nat.cast_nonneg T)

/-- Regret bounds against all pure columns give the same bound against every mixed column. -/
theorem le_of_colRegret_le {m n T : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin T → StdSimplex ℝ (Fin m)) (q : Fin T → StdSimplex ℝ (Fin n)) {R : ℝ}
    (h : ∀ j, colRegret A p q j ≤ R) (y : StdSimplex ℝ (Fin n)) :
    (∑ t, (p t).weights ⬝ᵥ (A *ᵥ (q t).weights)) / T -
      (∑ t, (p t).weights ⬝ᵥ (A *ᵥ y.weights)) / T ≤ R / T := by
  have hy : ∑ t, (p t).weights ⬝ᵥ (A *ᵥ y.weights) =
      ∑ j, y.weights j * ∑ t, (p t).weights ⬝ᵥ
        (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => payoff_eq_sum_cols A _ y
  have key : ∑ t, (p t).weights ⬝ᵥ (A *ᵥ (q t).weights) -
      ∑ t, (p t).weights ⬝ᵥ (A *ᵥ y.weights) = ∑ j, y.weights j * colRegret A p q j := by
    rw [hy]
    simp only [colRegret, mul_sub, sum_sub_distrib]
    rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (key ▸ sum_weights_mul_le y h) (Nat.cast_nonneg T)

/-- **Small pure regrets give an approximate saddle point of the averages**, via
`no_regret_approx_saddle`: for all mixed `x` and `y`,
`u(x, q̄) - u(p̄, y) ≤ (Rrow + Rcol) / T`. -/
theorem payoff_avg_sub_le {m n T : ℕ} (hT : 0 < T) (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin T → StdSimplex ℝ (Fin m)) (q : Fin T → StdSimplex ℝ (Fin n)) {Rrow Rcol : ℝ}
    (hrow : ∀ i, rowRegret A p q i ≤ Rrow) (hcol : ∀ j, colRegret A p q j ≤ Rcol)
    (x : StdSimplex ℝ (Fin m)) (y : StdSimplex ℝ (Fin n)) :
    x.weights ⬝ᵥ (A *ᵥ (avgStrategy hT q).weights) -
      (avgStrategy hT p).weights ⬝ᵥ (A *ᵥ y.weights) ≤ (Rrow + Rcol) / T := by
  rw [add_div]
  exact no_regret_approx_saddle hT A p q _ _ (le_of_rowRegret_le A p q hrow)
    (le_of_colRegret_le A p q hcol) x y

/-! ### The canonical external regret -/

/-- **The row regret in the canonical regret vocabulary.** With the row player's played weights
`p t` and its losses `-(A *ᵥ q t)`, the negated payoffs since the row player maximizes, the regret
against the pure row `i` is the expected loss minus the cumulative loss of `i`. -/
theorem rowRegret_eq_expectedLoss_sub_cumulativeLoss {m n T : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin T → StdSimplex ℝ (Fin m))
    (q : Fin T → StdSimplex ℝ (Fin n)) (i : Fin m) :
    rowRegret A p q i =
      Regret.expectedLoss (fun t => ⇑(p t).weights) (fun t => -(A *ᵥ (q t).weights)) -
        Regret.cumulativeLoss (fun t => -(A *ᵥ (q t).weights)) i := by
  simp only [rowRegret, ZeroSumBestResponse.single_weights_dotProduct]
  simp only [Regret.expectedLoss, Regret.cumulativeLoss, Pi.neg_apply, mul_neg, sum_neg_distrib,
    dotProduct]
  ring

/-- **The column regret in the canonical regret vocabulary.** With the column player's played
weights `q t` and its losses `p t ᵥ* A`, the payoffs it pays since it minimizes, the regret against
the pure column `j` is the expected loss minus the cumulative loss of `j`. -/
theorem colRegret_eq_expectedLoss_sub_cumulativeLoss {m n T : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin T → StdSimplex ℝ (Fin m))
    (q : Fin T → StdSimplex ℝ (Fin n)) (j : Fin n) :
    colRegret A p q j =
      Regret.expectedLoss (fun t => ⇑(q t).weights) (fun t => ⇑(p t).weights ᵥ* A) -
        Regret.cumulativeLoss (fun t => ⇑(p t).weights ᵥ* A) j := by
  have h1 : ∀ t, (p t).weights ⬝ᵥ (A *ᵥ (q t).weights) =
      ∑ a, (q t).weights a * ((p t).weights ᵥ* A) a := fun t => by
    rw [dotProduct_mulVec, dotProduct_comm]
    rfl
  have h2 : ∀ t, (p t).weights ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) =
      ((p t).weights ᵥ* A) j := fun t => by
    rw [dotProduct_mulVec, dotProduct_comm, ZeroSumBestResponse.single_weights_dotProduct]
  simp only [colRegret, Regret.expectedLoss, Regret.cumulativeLoss, h1, h2]

/-- Every pure-row regret is at most `R` exactly when the row player's external regret, for its
losses `-(A *ᵥ q t)`, is at most `R`. -/
theorem rowRegret_le_iff_externalRegret_le {m n T : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin T → StdSimplex ℝ (Fin m))
    (q : Fin T → StdSimplex ℝ (Fin n)) (R : ℝ) :
    (∀ i, rowRegret A p q i ≤ R) ↔
      Regret.externalRegret (fun t => ⇑(p t).weights) (fun t => -(A *ᵥ (q t).weights)) ≤ R := by
  rw [Regret.externalRegret, sub_le_comm, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun i => by rw [rowRegret_eq_expectedLoss_sub_cumulativeLoss, sub_le_comm]

/-- Every pure-column regret is at most `R` exactly when the column player's external regret, for
its losses `p t ᵥ* A`, is at most `R`. -/
theorem colRegret_le_iff_externalRegret_le {m n T : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin T → StdSimplex ℝ (Fin m))
    (q : Fin T → StdSimplex ℝ (Fin n)) (R : ℝ) :
    (∀ j, colRegret A p q j ≤ R) ↔
      Regret.externalRegret (fun t => ⇑(q t).weights) (fun t => ⇑(p t).weights ᵥ* A) ≤ R := by
  rw [Regret.externalRegret, sub_le_comm, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun j => by rw [colRegret_eq_expectedLoss_sub_cumulativeLoss, sub_le_comm]

/-! ### Duality gap -/

/-- The duality gap `maxᵢ u(i, q) - minⱼ u(p, j)` of the pair `(p, q)`. -/
noncomputable def dualityGap {m n : ℕ} [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) : ℝ :=
  univ.sup' univ_nonempty (fun i => (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ q.weights)) -
    univ.inf' univ_nonempty fun j => p.weights ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights)

/-- The duality gap is nonnegative. -/
theorem dualityGap_nonneg {m n : ℕ} [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) : 0 ≤ dualityGap A p q := by
  obtain ⟨i, hi⟩ := ZeroSumBestResponse.exists_pure_best_response A q
  have h1 : p.weights ⬝ᵥ (A *ᵥ q.weights) ≤
      univ.sup' univ_nonempty fun i => (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ
        (A *ᵥ q.weights) :=
    (hi p).trans (le_sup' (fun i => (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ
      (A *ᵥ q.weights)) (mem_univ i))
  have h2 : (univ.inf' univ_nonempty fun j => p.weights ⬝ᵥ
      (A *ᵥ (StdSimplex.single (R := ℝ) j).weights)) ≤ p.weights ⬝ᵥ (A *ᵥ q.weights) := by
    rw [payoff_eq_sum_cols]
    exact le_sum_weights_mul q fun j => inf'_le _ (mem_univ j)
  rw [dualityGap]
  linarith

/-- The duality gap is at least the payoff of any pure row against `q` minus the payoff of `p`
against any pure column. -/
theorem sub_le_dualityGap {m n : ℕ} [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ q.weights) -
        p.weights ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) ≤ dualityGap A p q := by
  rw [dualityGap]
  exact sub_le_sub (le_sup' (fun i => (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ
    (A *ᵥ q.weights)) (mem_univ i)) (inf'_le (fun j => p.weights ⬝ᵥ
      (A *ᵥ (StdSimplex.single (R := ℝ) j).weights)) (mem_univ j))

/-- **The loss convention of `OptimisticHedge`.** In `OptimisticHedge.dualityGap A (p, q)` the
row player of the loss matrix `A` minimizes and the column player maximizes. The same game in the
row-maximizing convention here has the matrix `Aᵀ`, with the column player's `q` as rows and the
row player's `p` as columns, and the two duality gaps agree. -/
theorem dualityGap_transpose_eq_optimisticHedge {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) :
    dualityGap A.transpose q p = OptimisticHedge.dualityGap A (p.weights, q.weights) := by
  have col (j : Fin n) :
      (StdSimplex.single (R := ℝ) j).weights ⬝ᵥ (A.transpose *ᵥ p.weights) =
        OptimisticHedge.colGain A p.weights j := by
    rw [ZeroSumBestResponse.single_weights_dotProduct]
    rfl
  have row (i : Fin m) :
      q.weights ⬝ᵥ (A.transpose *ᵥ (StdSimplex.single (R := ℝ) i).weights) =
        OptimisticHedge.rowLoss A q.weights i := by
    rw [dotProduct_mulVec, dotProduct_comm, ZeroSumBestResponse.single_weights_dotProduct]
    simp only [vecMul, dotProduct, Matrix.transpose_apply, OptimisticHedge.rowLoss, mul_comm]
  simp only [dualityGap, OptimisticHedge.dualityGap, col, row]

/-- **Gap of the averages.** If every pure row regret is at most `Rrow` and every pure column
regret at most `Rcol`, the duality gap of the average strategies is at most `(Rrow + Rcol) / T`.
-/
theorem dualityGap_avg_le {m n T : ℕ} [NeZero m] [NeZero n] (hT : 0 < T)
    (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin T → StdSimplex ℝ (Fin m))
    (q : Fin T → StdSimplex ℝ (Fin n)) {Rrow Rcol : ℝ} (hrow : ∀ i, rowRegret A p q i ≤ Rrow)
    (hcol : ∀ j, colRegret A p q j ≤ Rcol) :
    dualityGap A (avgStrategy hT p) (avgStrategy hT q) ≤ (Rrow + Rcol) / T := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin m))
    fun i => (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ (avgStrategy hT q).weights)
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin n))
    fun j => (avgStrategy hT p).weights ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights)
  rw [dualityGap, hi, hj]
  exact payoff_avg_sub_le hT A p q hrow hcol _ _

/-- **Small external regret gives an approximate saddle point of the averages**, in the canonical
regret vocabulary: if the row player's external regret for its losses `-(A *ᵥ q t)` is at most
`Rrow` and the column player's for its losses `p t ᵥ* A` is at most `Rcol`, the duality gap of the
average strategies is at most `(Rrow + Rcol) / T`. -/
theorem dualityGap_avg_le_of_externalRegret_le {m n T : ℕ} [NeZero m] [NeZero n] (hT : 0 < T)
    (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin T → StdSimplex ℝ (Fin m))
    (q : Fin T → StdSimplex ℝ (Fin n)) {Rrow Rcol : ℝ}
    (hrow : Regret.externalRegret (fun t => ⇑(p t).weights) (fun t => -(A *ᵥ (q t).weights)) ≤
      Rrow)
    (hcol : Regret.externalRegret (fun t => ⇑(q t).weights) (fun t => ⇑(p t).weights ᵥ* A) ≤
      Rcol) :
    dualityGap A (avgStrategy hT p) (avgStrategy hT q) ≤ (Rrow + Rcol) / T :=
  dualityGap_avg_le hT A p q ((rowRegret_le_iff_externalRegret_le A p q Rrow).2 hrow)
    ((colRegret_le_iff_externalRegret_le A p q Rcol).2 hcol)

/-! ### Matching pennies -/

open MathlibExt.GameTheory.SupportEnumeration (realMatrix matchingPenniesA)

/-- Matching pennies, `SupportEnumeration.matchingPenniesA` with real entries, as a matrix game:
the row player wins `1` when the actions match and loses `1` otherwise. -/
local notation "MP" => Matrix.of (realMatrix matchingPenniesA)

/-- Matching pennies pays the row player `1` on the diagonal and `-1` off it. -/
theorem realMatrix_matchingPenniesA_apply (i j : Fin 2) :
    realMatrix matchingPenniesA i j = if i = j then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [realMatrix, matchingPenniesA]

/-- **Every pure profile of matching pennies has duality gap `2`.** -/
theorem dualityGap_matchingPennies_single (a b : Fin 2) :
    dualityGap MP (StdSimplex.single a) (StdSimplex.single b) = 2 := by
  have hsup : (univ.sup' univ_nonempty fun i => (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ
      (MP *ᵥ (StdSimplex.single (R := ℝ) b).weights)) = 1 := by
    simp only [single_payoff_single, Matrix.of_apply, realMatrix_matchingPenniesA_apply]
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) ?_
    · split_ifs <;> norm_num
    · exact le_trans (by simp) (le_sup' (fun i => if i = b then (1 : ℝ) else -1) (mem_univ b))
  have hinf : (univ.inf' univ_nonempty fun j => (StdSimplex.single (R := ℝ) a).weights ⬝ᵥ
      (MP *ᵥ (StdSimplex.single (R := ℝ) j).weights)) = -1 := by
    simp only [single_payoff_single, Matrix.of_apply, realMatrix_matchingPenniesA_apply]
    refine le_antisymm ?_ (le_inf' _ _ fun j _ => ?_)
    · refine le_trans (inf'_le (fun j => if a = j then (1 : ℝ) else -1)
        (mem_univ (a + 1))) ?_
      fin_cases a <;> simp
    · split_ifs <;> norm_num
  rw [dualityGap, hsup, hinf]
  norm_num

/-! ### The four-profile cycle -/

/-- A `4`-periodic sum over the first `4 k + r` rounds. -/
private theorem sum_range_periodic (f : ℕ → ℝ) (hf : ∀ t, f (t + 4) = f t) (k r : ℕ) :
    ∑ t ∈ range (4 * k + r), f t = k * ∑ t ∈ range 4, f t + ∑ t ∈ range r, f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) + r = 4 + (4 * k + r) by ring, sum_range_add]
    simp only [fun x => show f (4 + x) = f x by rw [add_comm]; exact hf x, ih]
    push_cast
    ring

/-- A `4`-periodic sum with zero block sum reduces to the incomplete last block. -/
private theorem sum_range_periodic_of_block_zero (f : ℕ → ℝ) (hf : ∀ t, f (t + 4) = f t)
    (hB : ∑ t ∈ range 4, f t = 0) (T : ℕ) : ∑ t ∈ range T, f t = ∑ t ∈ range (T % 4), f t := by
  conv_lhs => rw [← Nat.div_add_mod T 4]
  rw [sum_range_periodic f hf, hB, mul_zero, zero_add]

/-- The row moves `0, 0, 1, 1, 0, 0, 1, 1, …`. -/
def cycleRow (t : ℕ) : Fin 2 :=
  if t % 4 < 2 then 0 else 1

/-- The column moves `0, 1, 1, 0, 0, 1, 1, 0, …`. -/
def cycleCol (t : ℕ) : Fin 2 :=
  if t % 4 = 1 ∨ t % 4 = 2 then 1 else 0

/-- The cycle visits the four distinct pure profiles in its first four rounds. -/
theorem cycle_profiles :
    (cycleRow 0, cycleCol 0) = (0, 0) ∧ (cycleRow 1, cycleCol 1) = (0, 1) ∧
      (cycleRow 2, cycleCol 2) = (1, 1) ∧ (cycleRow 3, cycleCol 3) = (1, 0) := by
  decide

/-- The row moves of the cycle have period `4`. -/
theorem cycleRow_add_four (t : ℕ) : cycleRow (t + 4) = cycleRow t := by
  simp [cycleRow]

/-- The column moves of the cycle have period `4`. -/
theorem cycleCol_add_four (t : ℕ) : cycleCol (t + 4) = cycleCol t := by
  simp [cycleCol]

/-- The row player's strategies along the cycle, as point masses. -/
noncomputable def cycleP (T : ℕ) : Fin T → StdSimplex ℝ (Fin 2) :=
  fun t => StdSimplex.single (cycleRow t)

/-- The column player's strategies along the cycle, as point masses. -/
noncomputable def cycleQ (T : ℕ) : Fin T → StdSimplex ℝ (Fin 2) :=
  fun t => StdSimplex.single (cycleCol t)

/-- The row player's regret along the cycle as a sum over the first `T` rounds. -/
theorem cycle_rowRegret_eq (T : ℕ) (i : Fin 2) :
    rowRegret MP (cycleP T) (cycleQ T) i =
      ∑ t ∈ range T, (MP i (cycleCol t) -
        MP (cycleRow t) (cycleCol t)) := by
  simp only [rowRegret, cycleP, cycleQ, single_payoff_single, ← sum_sub_distrib]
  exact Fin.sum_univ_eq_sum_range (fun t => MP i (cycleCol t) -
    MP (cycleRow t) (cycleCol t)) T

/-- The column player's regret along the cycle as a sum over the first `T` rounds. -/
theorem cycle_colRegret_eq (T : ℕ) (j : Fin 2) :
    colRegret MP (cycleP T) (cycleQ T) j =
      ∑ t ∈ range T, (MP (cycleRow t) (cycleCol t) -
        MP (cycleRow t) j) := by
  simp only [colRegret, cycleP, cycleQ, single_payoff_single, ← sum_sub_distrib]
  exact Fin.sum_univ_eq_sum_range (fun t => MP (cycleRow t) (cycleCol t) -
    MP (cycleRow t) j) T

private theorem cases_mod_four (T : ℕ) :
    T % 4 = 0 ∨ T % 4 = 1 ∨ T % 4 = 2 ∨ T % 4 = 3 := by
  omega

/-- The row regret after `T` rounds of the cycle depends only on `T % 4`. -/
private theorem cycle_rowRegret_mod (T : ℕ) (i : Fin 2) :
    rowRegret MP (cycleP T) (cycleQ T) i =
      ∑ t ∈ range (T % 4), (MP i (cycleCol t) - MP (cycleRow t) (cycleCol t)) := by
  rw [cycle_rowRegret_eq,
    sum_range_periodic_of_block_zero _ (fun t => by rw [cycleRow_add_four, cycleCol_add_four])
      (by fin_cases i <;>
        simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply])]

/-- The column regret after `T` rounds of the cycle depends only on `T % 4`. -/
private theorem cycle_colRegret_mod (T : ℕ) (j : Fin 2) :
    colRegret MP (cycleP T) (cycleQ T) j =
      ∑ t ∈ range (T % 4), (MP (cycleRow t) (cycleCol t) - MP (cycleRow t) j) := by
  rw [cycle_colRegret_eq,
    sum_range_periodic_of_block_zero _ (fun t => by rw [cycleRow_add_four, cycleCol_add_four])
      (by fin_cases j <;>
        simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply])]

/-- On every prefix of the cycle the row player's regret against each fixed row is between `-2`
and `0`. -/
theorem cycle_rowRegret_bounds (T : ℕ) (i : Fin 2) :
    -2 ≤ rowRegret MP (cycleP T) (cycleQ T) i ∧
      rowRegret MP (cycleP T) (cycleQ T) i ≤ 0 := by
  rw [cycle_rowRegret_mod]
  rcases cases_mod_four T with h | h | h | h <;> rw [h] <;> fin_cases i <;>
    simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply] <;> norm_num

/-- On every prefix of the cycle the column player's regret against each fixed column is between
`-2` and `2`. -/
theorem cycle_colRegret_bounds (T : ℕ) (j : Fin 2) :
    -2 ≤ colRegret MP (cycleP T) (cycleQ T) j ∧
      colRegret MP (cycleP T) (cycleQ T) j ≤ 2 := by
  rw [cycle_colRegret_mod]
  rcases cases_mod_four T with h | h | h | h <;> rw [h] <;> fin_cases j <;>
    simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply] <;> norm_num

/-- **Bounded comparator regret on every prefix** (row player): at most `0`. -/
theorem cycle_rowRegret_le (T : ℕ) (i : Fin 2) :
    rowRegret MP (cycleP T) (cycleQ T) i ≤ 0 :=
  (cycle_rowRegret_bounds T i).2

/-- **Bounded comparator regret on every prefix** (column player): at most `2`. -/
theorem cycle_colRegret_le (T : ℕ) (j : Fin 2) :
    colRegret MP (cycleP T) (cycleQ T) j ≤ 2 :=
  (cycle_colRegret_bounds T j).2

/-- When `4` divides `T`, the row regrets after `T` rounds of the cycle vanish. -/
theorem cycle_rowRegret_of_mod_four_eq_zero {T : ℕ} (h : T % 4 = 0) (i : Fin 2) :
    rowRegret MP (cycleP T) (cycleQ T) i = 0 := by
  rw [cycle_rowRegret_mod, h]
  simp

/-- When `4` divides `T`, the column regrets after `T` rounds of the cycle vanish. -/
theorem cycle_colRegret_of_mod_four_eq_zero {T : ℕ} (h : T % 4 = 0) (j : Fin 2) :
    colRegret MP (cycleP T) (cycleQ T) j = 0 := by
  rw [cycle_colRegret_mod, h]
  simp

/-- At the end of each block of four rounds the row regrets vanish. -/
theorem cycle_rowRegret_block (k : ℕ) (i : Fin 2) :
    rowRegret MP (cycleP (4 * k)) (cycleQ (4 * k)) i = 0 :=
  cycle_rowRegret_of_mod_four_eq_zero (by omega) i

/-- At the end of each block of four rounds the column regrets vanish. -/
theorem cycle_colRegret_block (k : ℕ) (j : Fin 2) :
    colRegret MP (cycleP (4 * k)) (cycleQ (4 * k)) j = 0 :=
  cycle_colRegret_of_mod_four_eq_zero (by omega) j

/-- When `4` does not divide `T`, after `T` rounds of the cycle some row regret plus the column
regret against column `1` is `2`. -/
private theorem cycle_exists_rowRegret_add_colRegret_eq_two {T : ℕ} (h : T % 4 ≠ 0) :
    ∃ i, rowRegret MP (cycleP T) (cycleQ T) i + colRegret MP (cycleP T) (cycleQ T) 1 = 2 := by
  simp only [cycle_rowRegret_mod, cycle_colRegret_mod]
  rcases cases_mod_four T with h' | h' | h' | h'
  · exact absurd h' h
  · rw [h']
    exact ⟨0, by norm_num [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply]⟩
  · rw [h']
    exact ⟨0, by norm_num [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply]⟩
  · rw [h']
    exact ⟨1, by norm_num [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply]⟩

/-- Along the cycle the duality gap of the average strategies is at most `2 / T`. -/
theorem cycle_dualityGap_avg_le {T : ℕ} (hT : 0 < T) :
    dualityGap MP (avgStrategy hT (cycleP T)) (avgStrategy hT (cycleQ T)) ≤ 2 / T := by
  have := dualityGap_avg_le hT MP (cycleP T) (cycleQ T) (cycle_rowRegret_le T)
    (cycle_colRegret_le T)
  simpa using this

/-- **The gap of the averages along the cycle.** After `T > 0` rounds, the duality gap of the
average strategies is `0` when `4` divides `T` and exactly `2 / T` otherwise. -/
theorem cycle_dualityGap_avg_eq {T : ℕ} (hT : 0 < T) :
    dualityGap MP (avgStrategy hT (cycleP T)) (avgStrategy hT (cycleQ T)) =
      if T % 4 = 0 then (0 : ℝ) else 2 / (T : ℝ) := by
  split_ifs with h
  · refine le_antisymm ?_ (dualityGap_nonneg _ _ _)
    have := dualityGap_avg_le hT MP (cycleP T) (cycleQ T)
      (fun i => (cycle_rowRegret_of_mod_four_eq_zero h i).le)
      (fun j => (cycle_colRegret_of_mod_four_eq_zero h j).le)
    simpa using this
  · refine le_antisymm (cycle_dualityGap_avg_le hT) ?_
    obtain ⟨i, hi⟩ := cycle_exists_rowRegret_add_colRegret_eq_two h
    have := sub_le_dualityGap MP (avgStrategy hT (cycleP T)) (avgStrategy hT (cycleQ T)) i 1
    rwa [← rowRegret_add_colRegret_div hT, hi] at this

/-- At the end of each block of four rounds the duality gap of the average strategies is `0`. -/
theorem cycle_dualityGap_avg_block {k : ℕ} (hk : 0 < k) :
    dualityGap MP (avgStrategy (by omega : 0 < 4 * k) (cycleP (4 * k)))
      (avgStrategy (by omega : 0 < 4 * k) (cycleQ (4 * k))) = 0 := by
  rw [cycle_dualityGap_avg_eq]
  simp

/-- **The gap of the last iterate does not tend to `0`.** The profile played in every round has
duality gap `2`. -/
theorem cycle_dualityGap_last (t : ℕ) :
    dualityGap MP (StdSimplex.single (cycleRow t))
      (StdSimplex.single (cycleCol t)) = 2 :=
  dualityGap_matchingPennies_single _ _

end MathlibExt.GameTheory.MatrixGameCycling

end
