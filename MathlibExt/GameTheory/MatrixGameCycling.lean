/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CumulativeBestResponse
public import MathlibExt.GameTheory.SupportEnumeration

/-!
# Regrets, duality gaps and cycling in matrix games

Two players repeatedly play the matrix game `A : Matrix (Fin m) (Fin n) ℝ` (row maximizes
`u(p, q) = p.weights ⬝ᵥ (A *ᵥ q.weights)`, column minimizes) with mixed strategies `p t`, `q t`
in rounds `t < T`. The cumulative regret of the row player against the pure row `i` is
`rowRegret A p q i = ∑ₜ u(i, q t) - ∑ₜ u(p t, q t)` and that of the column player against the
pure column `j` is `colRegret A p q j = ∑ₜ u(p t, q t) - ∑ₜ u(p t, j)`. Regrets against pure
comparators control regrets against mixed ones, because payoffs are linear.

The *duality gap* of a pair `(p, q)` is `maxᵢ u(i, q) - minⱼ u(p, j)`; it is nonnegative. Summing
the two regrets, the stage payoffs `u(p t, q t)` cancel, since they enter the two regrets with
opposite signs, and the gap of the average strategies is at most `(Rrow + Rcol) / T`. The proof
reuses `NoRegretEquilibrium.no_regret_approx_saddle`.

Small regret controls the averages, not the play itself. In matching pennies (the matrix
`SupportEnumeration.matchingPenniesA` with real entries) the deterministic
cycle `(0, 0), (0, 1), (1, 1), (1, 0), …` through all four pure profiles has, on *every* prefix,
regret at most `2` for both players against every fixed action, and regret `0` at the end of
each block of four rounds, where the duality gap of the average strategies is `0`. Yet every
profile actually played is pure, with duality gap `2`, so the gap of the last iterate does not
tend to `0`. This is a play path chosen to exhibit the phenomenon, not the orbit of a specific
learning algorithm such as Hedge or fictitious play.

## Main results

* `rowRegret`, `colRegret`, `dualityGap`.
* `rowRegret_add_colRegret_div`: the exact identity
  `(rowRegret i + colRegret j) / T = u(i, q̄) - u(p̄, j)`.
* `le_of_rowRegret_le`, `le_of_colRegret_le`: pure comparators control mixed ones.
* `payoff_avg_sub_le`, `dualityGap_avg_le`: the gap of the averages is at most
  `(Rrow + Rcol) / T`.
* `dualityGap_nonneg`.
* `cycle_rowRegret_le`, `cycle_colRegret_le`, `cycle_rowRegret_block`, `cycle_colRegret_block`:
  bounded regrets on every prefix of the matching-pennies cycle, zero at block ends.
* `cycle_dualityGap_avg_le`, `cycle_dualityGap_avg_block`: gap of the averages at most `4 / T`,
  and `0` at block ends.
* `dualityGap_matchingPennies_single`, `cycle_dualityGap_last`: every pure profile, in particular
  each one played, has gap `2`.

## References

* A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan et al.
  (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 4, §4.4 and
  Theorem 4.9.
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
theorem sum_range_periodic (f : ℕ → ℝ) (hf : ∀ t, f (t + 4) = f t) (k r : ℕ) :
    ∑ t ∈ range (4 * k + r), f t = k * ∑ t ∈ range 4, f t + ∑ t ∈ range r, f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) + r = 4 + (4 * k + r) by ring, sum_range_add]
    simp only [fun x => show f (4 + x) = f x by rw [add_comm]; exact hf x, ih]
    push_cast
    ring

/-- A `4`-periodic sum with zero block sum reduces to the incomplete last block. -/
theorem sum_range_periodic_of_block_zero (f : ℕ → ℝ) (hf : ∀ t, f (t + 4) = f t)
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

/-- On every prefix of the cycle the row player's regret against each fixed row is between `-2`
and `0`. -/
theorem cycle_rowRegret_bounds (T : ℕ) (i : Fin 2) :
    -2 ≤ rowRegret MP (cycleP T) (cycleQ T) i ∧
      rowRegret MP (cycleP T) (cycleQ T) i ≤ 0 := by
  rw [cycle_rowRegret_eq,
    sum_range_periodic_of_block_zero _ (fun t => by rw [cycleRow_add_four, cycleCol_add_four])
      (by fin_cases i <;>
        simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply])]
  rcases cases_mod_four T with h | h | h | h <;> rw [h] <;> fin_cases i <;>
    simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply] <;> norm_num

/-- On every prefix of the cycle the column player's regret against each fixed column is between
`-2` and `2`. -/
theorem cycle_colRegret_bounds (T : ℕ) (j : Fin 2) :
    -2 ≤ colRegret MP (cycleP T) (cycleQ T) j ∧
      colRegret MP (cycleP T) (cycleQ T) j ≤ 2 := by
  rw [cycle_colRegret_eq,
    sum_range_periodic_of_block_zero _ (fun t => by rw [cycleRow_add_four, cycleCol_add_four])
      (by fin_cases j <;>
        simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply])]
  rcases cases_mod_four T with h | h | h | h <;> rw [h] <;> fin_cases j <;>
    simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply] <;> norm_num

/-- **Bounded comparator regret on every prefix** (row player). -/
theorem cycle_rowRegret_le (T : ℕ) (i : Fin 2) :
    rowRegret MP (cycleP T) (cycleQ T) i ≤ 2 := by
  linarith [(cycle_rowRegret_bounds T i).2]

/-- **Bounded comparator regret on every prefix** (column player). -/
theorem cycle_colRegret_le (T : ℕ) (j : Fin 2) :
    colRegret MP (cycleP T) (cycleQ T) j ≤ 2 :=
  (cycle_colRegret_bounds T j).2

/-- At the end of each block of four rounds the row regrets vanish. -/
theorem cycle_rowRegret_block (k : ℕ) (i : Fin 2) :
    rowRegret MP (cycleP (4 * k)) (cycleQ (4 * k)) i = 0 := by
  rw [cycle_rowRegret_eq,
    sum_range_periodic_of_block_zero _ (fun t => by rw [cycleRow_add_four, cycleCol_add_four])
      (by fin_cases i <;>
        simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply])]
  simp

/-- At the end of each block of four rounds the column regrets vanish. -/
theorem cycle_colRegret_block (k : ℕ) (j : Fin 2) :
    colRegret MP (cycleP (4 * k)) (cycleQ (4 * k)) j = 0 := by
  rw [cycle_colRegret_eq,
    sum_range_periodic_of_block_zero _ (fun t => by rw [cycleRow_add_four, cycleCol_add_four])
      (by fin_cases j <;>
        simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply])]
  simp

/-- Along the cycle the duality gap of the average strategies is at most `4 / T`. -/
theorem cycle_dualityGap_avg_le {T : ℕ} (hT : 0 < T) :
    dualityGap MP (avgStrategy hT (cycleP T)) (avgStrategy hT (cycleQ T)) ≤
      4 / T := by
  have := dualityGap_avg_le hT MP (cycleP T) (cycleQ T) (cycle_rowRegret_le T)
    (cycle_colRegret_le T)
  norm_num at this
  exact this

/-- At the end of each block of four rounds the duality gap of the average strategies is `0`. -/
theorem cycle_dualityGap_avg_block (k : ℕ) (hk : 0 < 4 * k) :
    dualityGap MP (avgStrategy hk (cycleP (4 * k))) (avgStrategy hk (cycleQ (4 * k)))
      = 0 := by
  refine le_antisymm ?_ (dualityGap_nonneg _ _ _)
  have := dualityGap_avg_le hk MP (cycleP (4 * k)) (cycleQ (4 * k))
    (fun i => (cycle_rowRegret_block k i).le) (fun j => (cycle_colRegret_block k j).le)
  simpa using this

/-- **The gap of the last iterate does not tend to `0`.** The profile played in every round has
duality gap `2`. -/
theorem cycle_dualityGap_last (t : ℕ) :
    dualityGap MP (StdSimplex.single (cycleRow t))
      (StdSimplex.single (cycleCol t)) = 2 :=
  dualityGap_matchingPennies_single _ _

end MathlibExt.GameTheory.MatrixGameCycling

end
