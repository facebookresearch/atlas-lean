/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Hedge
public import MathlibExt.GameTheory.ApproximateNash
public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.Probability.LearningTheory.NoRegretEquilibrium
public import Mathlib.Data.Matrix.Mul
import CSLibExt.MachineLearning.HedgeHoeffding
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.MatrixGameCycling
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Multiplicative weights diverge from interior equilibria in zero-sum games

In a two-player constant-sum game with a fully mixed Nash equilibrium, both players running
multiplicative weights (Hedge) with a constant step size `η` move away from the equilibrium: the
Kullback–Leibler divergence from it never decreases, and from every start that is not an
equilibrium the iterates converge to the boundary of the simplices, so the last iterate does not
converge to the equilibrium. Hedge's regret bound makes the time averages approximate
equilibria: for payoffs in `[a, b]` the tolerance after `T` rounds tends to `η (b - a)² / 4` as
`T → ∞`, so with a fixed step size the time averages approach the `η (b - a)² / 4`-approximate
equilibria (`multiplicativeWeights_diverge_zeroSum`).

The theorem takes a run as two sequences of mixed strategies satisfying the update equations;
the tests construct one from every start, as the updates keep positive mixed strategies. With a
single row (`m = 1`), or a single column, a fully mixed equilibrium makes every action of the
other player equally good, so every start is an equilibrium and the convergence to the boundary
says nothing.

## Main results

* `multiplicativeWeights_diverge_zeroSum`: the divergence, the convergence to the boundary, and
  the time averages.

## Implementation notes

The undocumented results, which the main theorem collects:

* `kl_succ`: one step of multiplicative weights adds to the divergence from a fully mixed
  equalizing profile its growth `growth`, the sum of the two players' log-sum-exp terms minus
  `η c`, because the first-order terms cancel by the constant-sum structure.
  `growth_nonneg`: the growth is nonnegative, by `exp u ≥ 1 + u`;
  `equalizing_of_growth_le`: it vanishes only at an equalizing profile, which is a Nash
  equilibrium (`isBimatrixNash_of_equalizing`). A fully mixed equilibrium is equalizing
  (`rowPay_eq_of_isBimatrixNash`, `colPay_eq_of_isBimatrixNash`).
* `IsRun.tendsto_min`: if the smallest coordinate does not tend to zero, the divergence stays
  bounded, the coordinates stay above a positive bound (`exp_le_of_kl_le`), and a subsequence
  converges to a point with positive coordinates at which the growth vanishes, hence a fully mixed
  equilibrium. The divergence from that point is also nondecreasing and tends to zero along the
  subsequence, so it vanishes at time zero and the start is that equilibrium. Derived here: this
  version of the argument of Bailey and Piliouras does not need the equilibrium to be unique.
* `algLoss_ofFn`, `algLoss_ofFn_le`: for payoffs in `[a, b]`, each player's play is Hedge with
  step size `η (b - a)` from its initial weights on its losses rescaled to `[0, 1]`, whose regret
  bound `log (1 / w₀ᵢ) / (η (b - a)) + η (b - a) T / 8` comes from `total_weights_le_hoeffding`
  (Gibbs' inequality, `kl_nonneg` and `eq_of_kl_le_zero`, comes from
  `csiszar_kullback_pinsker_of_support`). In payoff units the two regrets are at most
  `log (1 / w₀ᵢ) / η + η (b - a)² T / 8`, and `MatrixGameCycling.payoff_avg_sub_le` turns them
  into the approximate equilibrium of the time averages; the value `sup_x inf_y xᵀ A y` lies
  within `ε_T` of their payoff by the definitions alone. The minimax theorem is not needed: the
  same bracket holds for `inf_y sup_x xᵀ A y`, so the two differ by at most `2 ε_T`, which is the
  regret proof of the minimax theorem.

## References

* J. P. Bailey and G. Piliouras, "Multiplicative Weights Update in Zero-Sum Games", Proceedings
  of the 2018 ACM Conference on Economics and Computation (EC '18), 321–338,
  https://doi.org/10.1145/3219166.3219235, Sect. 3, Theorems 3.1 and 3.3 and footnote 5.
-/

@[expose] public section

namespace Cslib.GameTheory.MultiplicativeWeightsZeroSum

open Finset Filter Real Convexity
open MathlibExt.GameTheory.LemkeHowsonWanted
open scoped Topology

variable {m n : ℕ}

/-! ### Payoff vectors and divergences -/

-- The row payoffs against `y` and the column payoffs against `x`.
private def rowPay (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin m) : ℝ := ∑ j, A i j * y j

private def colPay (B : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (j : Fin n) : ℝ := ∑ i, x i * B i j

-- The Kullback–Leibler divergence of `q` from `p`.
private noncomputable def kl {d : ℕ} (p q : Fin d → ℝ) : ℝ := ∑ k, p k * Real.log (p k / q k)

-- The log-sum-exp of `z` under the weights `p` lies above the mean `∑ p z` (Jensen), strictly
-- unless `z` is constant on the support.
private theorem mean_le_log_sum_exp {d : ℕ} {p : Fin d → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hs : ∑ k, p k = 1) (z : Fin d → ℝ) :
    ∑ k, p k * z k ≤ Real.log (∑ k, p k * Real.exp (z k)) := by
  have h := convexOn_exp.map_sum_le (t := univ) (w := p) (p := z) (fun k _ => hp k) hs
    fun k _ => Set.mem_univ _
  simp only [smul_eq_mul] at h
  calc ∑ k, p k * z k = Real.log (Real.exp (∑ k, p k * z k)) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) h

private theorem eq_mean_of_log_sum_exp_le {d : ℕ} {p : Fin d → ℝ} (hp : ∀ k, 0 < p k)
    (hs : ∑ k, p k = 1) {z : Fin d → ℝ}
    (h : Real.log (∑ k, p k * Real.exp (z k)) ≤ ∑ k, p k * z k) (k : Fin d) :
    z k = ∑ l, p l * z l := by
  have hJ := convexOn_exp.map_sum_le (t := univ) (w := p) (p := z) (fun k _ => (hp k).le) hs
    fun k _ => Set.mem_univ _
  simp only [smul_eq_mul] at hJ
  have hS : 0 < ∑ k, p k * Real.exp (z k) := lt_of_lt_of_le (Real.exp_pos _) hJ
  have hle : ∑ k, p k * Real.exp (z k) ≤ Real.exp (∑ k, p k * z k) := by
    rw [← Real.exp_log hS]
    exact Real.exp_le_exp.2 h
  have heq := (strictConvexOn_exp.map_sum_eq_iff (t := univ) (w := p) (p := z)
    (fun k _ => hp k) hs fun k _ => Set.mem_univ _).1 (by
      simp only [smul_eq_mul]
      exact le_antisymm hJ hle) k (mem_univ k)
  simpa only [smul_eq_mul] using heq

-- Gibbs' inequality, from the Csiszár–Kullback–Pinsker inequality: the divergence between two
-- positive probability vectors is nonnegative, and zero only if they agree.
private theorem kl_nonneg {d : ℕ} {p q : Fin d → ℝ} (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    (hps : ∑ k, p k = 1) (hqs : ∑ k, q k = 1) : 0 ≤ kl p q := by
  have h := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support p q
    (fun k => (hp k).le) (fun k => (hq k).le) hps hqs fun k hk => absurd hk (hq k).ne'
  unfold kl
  nlinarith [sq_nonneg (∑ k, |p k - q k|)]

private theorem eq_of_kl_le_zero {d : ℕ} {p q : Fin d → ℝ} (hp : ∀ k, 0 < p k)
    (hq : ∀ k, 0 < q k) (hps : ∑ k, p k = 1) (hqs : ∑ k, q k = 1) (h : kl p q ≤ 0) : p = q := by
  have h1 := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support p q
    (fun k => (hp k).le) (fun k => (hq k).le) hps hqs fun k hk => absurd hk (hq k).ne'
  unfold kl at h
  have h2 : ∑ k, |p k - q k| = 0 := by
    have h3 : (∑ k, |p k - q k|) ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
  funext k
  have := (sum_eq_zero_iff_of_nonneg fun l _ => abs_nonneg (p l - q l)).1 h2 k (mem_univ k)
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

/-! ### Equalizing equilibria -/

-- At a Nash equilibrium whose row strategy is fully mixed, every row earns the equilibrium payoff.
private theorem rowPay_eq_of_isBimatrixNash {A B : Fin m → Fin n → ℝ}
    {xs : StdSimplex ℝ (Fin m)} {ys : StdSimplex ℝ (Fin n)} (hNE : IsBimatrixNash A B xs ys)
    (hxs : ∀ i, 0 < xs.weights i) (i : Fin m) :
    rowPay A (fun j => ys.weights j) i = bilinPayoff A xs ys := by
  classical
  have hle : ∀ k, rowPay A (fun j => ys.weights j) k ≤ bilinPayoff A xs ys := fun k => by
    have := ((isBimatrixNash_iff_forall_pure_deviation_le A B xs ys).1 hNE).1 k
    simpa [bilinPayoff_eq_left, Finsupp.single_apply, ite_mul, rowPay] using this
  have hsum : ∑ k, xs.weights k * (bilinPayoff A xs ys - rowPay A (fun j => ys.weights j) k) =
      0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, xs.total_of_fintype, one_mul]
    rw [bilinPayoff_eq_left]
    simp [rowPay]
  have h0 := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (xs.nonneg k)
    (sub_nonneg.2 (hle k))).1 hsum i (mem_univ i)
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (hxs i).ne'
  · linarith

private theorem colPay_eq_of_isBimatrixNash {A B : Fin m → Fin n → ℝ}
    {xs : StdSimplex ℝ (Fin m)} {ys : StdSimplex ℝ (Fin n)} (hNE : IsBimatrixNash A B xs ys)
    (hys : ∀ j, 0 < ys.weights j) (j : Fin n) :
    colPay B (fun i => xs.weights i) j = bilinPayoff B xs ys := by
  classical
  have hle : ∀ k, colPay B (fun i => xs.weights i) k ≤ bilinPayoff B xs ys := fun k => by
    have := ((isBimatrixNash_iff_forall_pure_deviation_le A B xs ys).1 hNE).2 k
    simpa [bilinPayoff_eq_right, Finsupp.single_apply, mul_ite, colPay] using this
  have hsum : ∑ k, ys.weights k * (bilinPayoff B xs ys - colPay B (fun i => xs.weights i) k) =
      0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ys.total_of_fintype, one_mul]
    rw [bilinPayoff_eq_right]
    simp [colPay]
  have h0 := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (ys.nonneg k)
    (sub_nonneg.2 (hle k))).1 hsum j (mem_univ j)
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (hys j).ne'
  · linarith

/-! ### One step of multiplicative weights -/

section Dynamics

variable {A B : Fin m → Fin n → ℝ} {c η : ℝ}

-- The normalizers of the two updates, and the one-step growth of the divergence.
private noncomputable def zRow (A : Fin m → Fin n → ℝ) (η : ℝ) (x : Fin m → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ∑ k, x k * Real.exp (η * rowPay A y k)

private noncomputable def zCol (B : Fin m → Fin n → ℝ) (η : ℝ) (x : Fin m → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ∑ k, y k * Real.exp (η * colPay B x k)

private noncomputable def growth (A B : Fin m → Fin n → ℝ) (c η : ℝ) (x : Fin m → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  Real.log (zRow A η x y) + Real.log (zCol B η x y) - η * c

private theorem zRow_pos {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) [Nonempty (Fin m)]
    (y : Fin n → ℝ) : 0 < zRow A η x y :=
  sum_pos (fun k _ => mul_pos (hx k) (Real.exp_pos _)) univ_nonempty

private theorem zCol_pos {y : Fin n → ℝ} (hy : ∀ j, 0 < y j) [Nonempty (Fin n)]
    (x : Fin m → ℝ) : 0 < zCol B η x y :=
  sum_pos (fun k _ => mul_pos (hy k) (Real.exp_pos _)) univ_nonempty

-- In a constant-sum game the two players' expected payoffs add up to `c`.
private theorem sum_rowPay_add_sum_colPay (hAB : ∀ i j, A i j + B i j = c) {x : Fin m → ℝ}
    {y : Fin n → ℝ} (hxs : ∑ i, x i = 1) (hys : ∑ j, y j = 1) :
    ∑ i, x i * rowPay A y i + ∑ j, y j * colPay B x j = c := by
  have h : ∑ i, x i * rowPay A y i + ∑ j, y j * colPay B x j =
      ∑ i, ∑ j, x i * (A i j + B i j) * y j := by
    simp only [rowPay, colPay, mul_sum, mul_add, add_mul, sum_add_distrib]
    rw [sum_comm (f := fun j i => y j * (x i * B i j))]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h]
  simp only [hAB, mul_comm _ c, mul_assoc, ← mul_sum, hys, mul_one, hxs]

-- The growth is nonnegative.
private theorem growth_nonneg (hAB : ∀ i j, A i j + B i j = c) {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxs : ∑ i, x i = 1) (hy : ∀ j, 0 ≤ y j) (hys : ∑ j, y j = 1) :
    0 ≤ growth A B c η x y := by
  have h1 := mean_le_log_sum_exp hx hxs fun k => η * rowPay A y k
  have h2 := mean_le_log_sum_exp hy hys fun k => η * colPay B x k
  have h3 := sum_rowPay_add_sum_colPay hAB hxs hys
  have e1 : ∑ k, x k * (η * rowPay A y k) = η * ∑ k, x k * rowPay A y k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, y k * (η * colPay B x k) = η * ∑ k, y k * colPay B x k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  unfold growth zRow zCol
  rw [e1] at h1
  rw [e2] at h2
  have : η * c = η * ∑ k, x k * rowPay A y k + η * ∑ k, y k * colPay B x k := by
    rw [← mul_add, h3]
  linarith

-- A profile of positive mixed strategies with no growth is equalizing.
private theorem equalizing_of_growth_le (hAB : ∀ i j, A i j + B i j = c) (hη : η ≠ 0)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hxs : ∑ i, x i = 1)
    (hy : ∀ j, 0 < y j) (hys : ∑ j, y j = 1) (h : growth A B c η x y ≤ 0) :
    (∀ i, rowPay A y i = ∑ k, x k * rowPay A y k) ∧
      ∀ j, colPay B x j = ∑ k, y k * colPay B x k := by
  have h1 := mean_le_log_sum_exp (fun k => (hx k).le) hxs fun k => η * rowPay A y k
  have h2 := mean_le_log_sum_exp (fun k => (hy k).le) hys fun k => η * colPay B x k
  have h3 := sum_rowPay_add_sum_colPay hAB hxs hys
  have e1 : ∑ k, x k * (η * rowPay A y k) = η * ∑ k, x k * rowPay A y k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, y k * (η * colPay B x k) = η * ∑ k, y k * colPay B x k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hc : η * c = η * ∑ k, x k * rowPay A y k + η * ∑ k, y k * colPay B x k := by
    rw [← mul_add, h3]
  unfold growth zRow zCol at h
  rw [e1] at h1
  rw [e2] at h2
  have hr : Real.log (∑ k, x k * Real.exp (η * rowPay A y k)) ≤
      ∑ k, x k * (η * rowPay A y k) := by rw [e1]; linarith
  have hc' : Real.log (∑ k, y k * Real.exp (η * colPay B x k)) ≤
      ∑ k, y k * (η * colPay B x k) := by rw [e2]; linarith
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have := eq_mean_of_log_sum_exp_le hx hxs hr i
    rw [e1] at this
    exact mul_left_cancel₀ hη this
  · have := eq_mean_of_log_sum_exp_le hy hys hc' j
    rw [e2] at this
    exact mul_left_cancel₀ hη this

-- An equalizing profile is a Nash equilibrium.
private theorem isBimatrixNash_of_equalizing {x : StdSimplex ℝ (Fin m)} {y : StdSimplex ℝ (Fin n)}
    (hrow : ∀ i, rowPay A (fun j => y.weights j) i =
      ∑ k, x.weights k * rowPay A (fun j => y.weights j) k)
    (hcol : ∀ j, colPay B (fun i => x.weights i) j =
      ∑ k, y.weights k * colPay B (fun i => x.weights i) k) :
    IsBimatrixNash A B x y := by
  classical
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  refine ⟨fun i => le_of_eq ?_, fun j => le_of_eq ?_⟩
  · have := hrow i
    simp only [rowPay] at this
    simp [bilinPayoff_eq_left, Finsupp.single_apply, ite_mul, this]
  · have := hcol j
    simp only [colPay] at this
    simp [bilinPayoff_eq_right, Finsupp.single_apply, this]

-- The logarithm of an updated weight.
private theorem log_update {x : ℝ} {a Z : ℝ} (hx : 0 < x) (hZ : 0 < Z) :
    Real.log (x * Real.exp a / Z) = Real.log x + a - Real.log Z := by
  rw [Real.log_div (mul_pos hx (Real.exp_pos a)).ne' hZ.ne',
    Real.log_mul hx.ne' (Real.exp_pos a).ne', Real.log_exp]

-- **The divergence identity**: one step adds the growth to the divergence from a fully mixed
-- equalizing profile.
private theorem kl_succ (hAB : ∀ i j, A i j + B i j = c) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hps : ∑ i, p i = 1) (hq : ∀ j, 0 < q j) (hqs : ∑ j, q j = 1) {v w : ℝ}
    (hrow : ∀ i, rowPay A q i = v) (hcol : ∀ j, colPay B p j = w) (hvw : v + w = c)
    {x x' : Fin m → ℝ} {y y' : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hxs : ∑ i, x i = 1)
    (hy : ∀ j, 0 < y j) (hys : ∑ j, y j = 1)
    (hx' : ∀ i, x' i = x i * Real.exp (η * rowPay A y i) / zRow A η x y)
    (hy' : ∀ j, y' j = y j * Real.exp (η * colPay B x j) / zCol B η x y) :
    kl p x' + kl q y' = kl p x + kl q y + growth A B c η x y := by
  have : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hps
  have : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hqs
  have hZr := zRow_pos (A := A) (η := η) hx y
  have hZc := zCol_pos (B := B) (η := η) hy x
  have k1 : kl p x' = kl p x + Real.log (zRow A η x y) - η * ∑ i, p i * rowPay A y i := by
    unfold kl
    have : ∀ i, p i * Real.log (p i / x' i) =
        p i * Real.log (p i / x i) + p i * Real.log (zRow A η x y) -
          η * (p i * rowPay A y i) := fun i => by
      rw [hx', Real.log_div (hp i).ne' (div_pos (mul_pos (hx i) (Real.exp_pos _)) hZr).ne',
        log_update (hx i) hZr, Real.log_div (hp i).ne' (hx i).ne']
      ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← sum_mul, hps, one_mul, ← mul_sum]
  have k2 : kl q y' = kl q y + Real.log (zCol B η x y) - η * ∑ j, q j * colPay B x j := by
    unfold kl
    have : ∀ j, q j * Real.log (q j / y' j) =
        q j * Real.log (q j / y j) + q j * Real.log (zCol B η x y) -
          η * (q j * colPay B x j) := fun j => by
      rw [hy', Real.log_div (hq j).ne' (div_pos (mul_pos (hy j) (Real.exp_pos _)) hZc).ne',
        log_update (hy j) hZc, Real.log_div (hq j).ne' (hy j).ne']
      ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← sum_mul, hqs, one_mul, ← mul_sum]
  -- the first-order terms
  have f1 : ∑ i, p i * rowPay A y i = c - w := by
    have : ∑ i, p i * rowPay A y i = ∑ j, y j * (c - colPay B p j) := by
      simp only [rowPay, colPay, mul_sum, mul_sub, sum_sub_distrib]
      rw [sum_comm]
      have hc : ∀ j, y j * c = ∑ i, y j * (p i * (A i j + B i j)) := fun j => by
        simp only [hAB, ← sum_mul, ← mul_sum, hps]
        ring
      simp only [hc, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    rw [this]
    simp only [hcol, ← sum_mul, hys, one_mul]
  have f2 : ∑ j, q j * colPay B x j = c - v := by
    have : ∑ j, q j * colPay B x j = ∑ i, x i * (c - rowPay A q i) := by
      simp only [rowPay, colPay, mul_sum, mul_sub, sum_sub_distrib]
      rw [sum_comm]
      have hc : ∀ i, x i * c = ∑ j, x i * (q j * (A i j + B i j)) := fun i => by
        simp only [hAB, ← sum_mul, ← mul_sum, hqs]
        ring
      simp only [hc, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [this]
    simp only [hrow, ← sum_mul, hxs, one_mul]
  rw [k1, k2, f1, f2]
  unfold growth
  have : η * (c - w) + η * (c - v) = η * c := by
    rw [← mul_add]
    congr 1
    linarith
  linarith

end Dynamics

/-! ### Runs of multiplicative weights -/

section Run

variable {A B : Fin m → Fin n → ℝ} {c η : ℝ} {X : ℕ → Fin m → ℝ} {Y : ℕ → Fin n → ℝ}

-- A run of multiplicative weights from positive mixed strategies.
private structure IsRun (A B : Fin m → Fin n → ℝ) (η : ℝ) (X : ℕ → Fin m → ℝ)
    (Y : ℕ → Fin n → ℝ) : Prop where
  x0 : ∀ i, 0 < X 0 i
  y0 : ∀ j, 0 < Y 0 j
  xs : ∀ t, ∑ i, X t i = 1
  ys : ∀ t, ∑ j, Y t j = 1
  x : ∀ t i, X (t + 1) i = X t i * Real.exp (η * rowPay A (Y t) i) / zRow A η (X t) (Y t)
  y : ∀ t j, Y (t + 1) j = Y t j * Real.exp (η * colPay B (X t) j) / zCol B η (X t) (Y t)

private theorem IsRun.nonempty_m (h : IsRun A B η X Y) : Nonempty (Fin m) := by
  by_contra hm
  rw [not_nonempty_iff] at hm
  have := h.xs 0
  simp at this

private theorem IsRun.nonempty_n (h : IsRun A B η X Y) : Nonempty (Fin n) := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  have := h.ys 0
  simp at this

private theorem IsRun.pos (h : IsRun A B η X Y) : ∀ t, (∀ i, 0 < X t i) ∧ ∀ j, 0 < Y t j := by
  have := h.nonempty_m
  have := h.nonempty_n
  intro t
  induction t with
  | zero => exact ⟨h.x0, h.y0⟩
  | succ t ih =>
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [h.x t i]
      exact div_pos (mul_pos (ih.1 i) (Real.exp_pos _)) (zRow_pos ih.1 _)
    · rw [h.y t j]
      exact div_pos (mul_pos (ih.2 j) (Real.exp_pos _)) (zCol_pos ih.2 _)

-- The divergence from a fully mixed equalizing profile is nondecreasing along a run.
private theorem IsRun.kl_succ (h : IsRun A B η X Y) (hAB : ∀ i j, A i j + B i j = c)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hps : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (hqs : ∑ j, q j = 1) {v w : ℝ} (hrow : ∀ i, rowPay A q i = v)
    (hcol : ∀ j, colPay B p j = w) (hvw : v + w = c) (t : ℕ) :
    kl p (X (t + 1)) + kl q (Y (t + 1)) =
      kl p (X t) + kl q (Y t) + growth A B c η (X t) (Y t) :=
  MultiplicativeWeightsZeroSum.kl_succ hAB hp hps hq hqs hrow hcol hvw ((h.pos t).1) (h.xs t)
    ((h.pos t).2) (h.ys t) (h.x t) (h.y t)

private theorem IsRun.monotone_kl (h : IsRun A B η X Y) (hAB : ∀ i j, A i j + B i j = c)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hps : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (hqs : ∑ j, q j = 1) {v w : ℝ} (hrow : ∀ i, rowPay A q i = v)
    (hcol : ∀ j, colPay B p j = w) (hvw : v + w = c) :
    Monotone fun t => kl p (X t) + kl q (Y t) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [h.kl_succ hAB hp hps hq hqs hrow hcol hvw t]
  have := growth_nonneg (η := η) hAB (fun i => ((h.pos t).1 i).le) (h.xs t)
    (fun j => ((h.pos t).2 j).le) (h.ys t)
  linarith

-- A coordinate is bounded below by the divergence.
private theorem exp_le_of_kl_le {d : ℕ} {p x : Fin d → ℝ} (hp : ∀ k, 0 < p k)
    (hx : ∀ k, 0 < x k) (hx1 : ∀ k, x k ≤ 1) {W : ℝ} (h : kl p x ≤ W) (i : Fin d) :
    Real.exp (-(W - ∑ k, p k * Real.log (p k)) / p i) ≤ x i := by
  have hterm : ∀ k, 0 ≤ -(p k * Real.log (x k)) := fun k =>
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hp k).le (Real.log_nonpos (hx k).le (hx1 k)))
  have hsum : -∑ k, p k * Real.log (x k) = kl p x - ∑ k, p k * Real.log (p k) := by
    unfold kl
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.log_div (hp k).ne' (hx k).ne']
    ring
  have hi : -(p i * Real.log (x i)) ≤ W - ∑ k, p k * Real.log (p k) := by
    have := single_le_sum (fun k _ => hterm k) (mem_univ i)
    rw [sum_neg_distrib, hsum] at this
    linarith
  rw [← Real.exp_log (hx i)]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ (hp i)]
  linarith

-- **Convergence to the boundary**: if the start is not equalizing, the smallest coordinate of
-- the two players' strategies tends to zero.
private theorem IsRun.tendsto_min (h : IsRun A B η X Y) (hAB : ∀ i j, A i j + B i j = c)
    (hη : η ≠ 0) {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hps : ∑ i, p i = 1)
    (hq : ∀ j, 0 < q j) (hqs : ∑ j, q j = 1) {v w : ℝ} (hrow : ∀ i, rowPay A q i = v)
    (hcol : ∀ j, colPay B p j = w) (hvw : v + w = c)
    (hstart : ¬ ((∀ i, rowPay A (Y 0) i = ∑ k, X 0 k * rowPay A (Y 0) k) ∧
      ∀ j, colPay B (X 0) j = ∑ k, Y 0 k * colPay B (X 0) k)) :
    Tendsto (fun t => min (⨅ i, X t i) (⨅ j, Y t j)) atTop (𝓝 0) := by
  have := h.nonempty_m
  have := h.nonempty_n
  have hpos := h.pos
  have hX1 : ∀ t i, X t i ≤ 1 := fun t i => by
    rw [← h.xs t]
    exact single_le_sum (fun k _ => ((hpos t).1 k).le) (mem_univ i)
  have hY1 : ∀ t j, Y t j ≤ 1 := fun t j => by
    rw [← h.ys t]
    exact single_le_sum (fun k _ => ((hpos t).2 k).le) (mem_univ j)
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℝ, K = fun t => kl p (X t) + kl q (Y t) := ⟨_, rfl⟩
  have hmono : Monotone K := hK ▸ h.monotone_kl hAB hp hps hq hqs hrow hcol hvw
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  simp only [not_forall, not_exists, not_lt] at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  -- the divergence stays bounded
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ i, p i * Real.log (p i / ε) + ∑ j, q j * Real.log (q j / ε) :=
    ⟨_, rfl⟩
  have hKW : ∀ t, K t ≤ W := by
    intro t
    obtain ⟨s, hst, hs⟩ := hfreq t
    have hs : ε ≤ dist (min (⨅ i, X s i) (⨅ j, Y s j)) 0 := hs
    have hmin : ε ≤ min (⨅ i, X s i) (⨅ j, Y s j) := by
      have hnn : 0 ≤ min (⨅ i, X s i) (⨅ j, Y s j) :=
        le_min (le_ciInf fun i => ((hpos s).1 i).le) (le_ciInf fun j => ((hpos s).2 j).le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hs
      exact hs
    have hXe : ∀ i, ε ≤ X s i := fun i =>
      (hmin.trans (min_le_left _ _)).trans (ciInf_le (Set.finite_range _).bddBelow i)
    have hYe : ∀ j, ε ≤ Y s j := fun j =>
      (hmin.trans (min_le_right _ _)).trans (ciInf_le (Set.finite_range _).bddBelow j)
    refine (hmono hst).trans ?_
    rw [hK, hW]
    simp only [kl]
    refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun j _ => ?_)
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hp i) ((hpos s).1 i)) ?_)
        (hp i).le
      exact div_le_div_of_nonneg_left (hp i).le hε (hXe i)
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hq j) ((hpos s).2 j)) ?_)
        (hq j).le
      exact div_le_div_of_nonneg_left (hq j).le hε (hYe j)
  -- so every coordinate stays bounded away from zero
  have hklx : ∀ t, kl p (X t) ≤ W := fun t => by
    have := kl_nonneg hq (hpos t).2 hqs (h.ys t)
    have := hKW t
    rw [hK] at this
    linarith
  have hkly : ∀ t, kl q (Y t) ≤ W := fun t => by
    have := kl_nonneg hp (hpos t).1 hps (h.xs t)
    have := hKW t
    rw [hK] at this
    linarith
  obtain ⟨δx, hδxd⟩ : ∃ δx : Fin m → ℝ,
      δx = fun i => Real.exp (-(W - ∑ k, p k * Real.log (p k)) / p i) := ⟨_, rfl⟩
  obtain ⟨δy, hδyd⟩ : ∃ δy : Fin n → ℝ,
      δy = fun j => Real.exp (-(W - ∑ k, q k * Real.log (q k)) / q j) := ⟨_, rfl⟩
  have hδx : ∀ t i, δx i ≤ X t i := fun t i => by
    rw [hδxd]
    exact exp_le_of_kl_le hp (hpos t).1 (hX1 t) (hklx t) i
  have hδy : ∀ t j, δy j ≤ Y t j := fun t j => by
    rw [hδyd]
    exact exp_le_of_kl_le hq (hpos t).2 (hY1 t) (hkly t) j
  have hδxpos : ∀ i, 0 < δx i := fun i => by rw [hδxd]; exact Real.exp_pos _
  have hδypos : ∀ j, 0 < δy j := fun j => by rw [hδyd]; exact Real.exp_pos _
  obtain ⟨S, hSd⟩ : ∃ S : Set ((Fin m → ℝ) × (Fin n → ℝ)),
      S = {z | ∀ i, z.1 i ∈ Set.Icc (δx i) 1} ∩ ({z | ∀ j, z.2 j ∈ Set.Icc (δy j) 1} ∩
        ({z | ∑ i, z.1 i = 1} ∩ {z | ∑ j, z.2 j = 1})) := ⟨_, rfl⟩
  have hScpt : IsCompact S := by
    have hbox : IsCompact ((Set.univ.pi fun i => Set.Icc (δx i) 1) ×ˢ
        (Set.univ.pi fun j => Set.Icc (δy j) 1)) :=
      (isCompact_univ_pi fun i => isCompact_Icc).prod (isCompact_univ_pi fun j => isCompact_Icc)
    rw [hSd]
    refine hbox.of_isClosed_subset ?_ ?_
    · refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_Icc.preimage
          ((continuous_apply i).comp continuous_fst)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun j => isClosed_Icc.preimage
          ((continuous_apply j).comp continuous_snd)
      · exact isClosed_eq (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).comp continuous_fst) continuous_const
      · exact isClosed_eq (continuous_finsetSum _ fun j _ =>
          (continuous_apply j).comp continuous_snd) continuous_const
    · rintro z ⟨hz1, hz2, -, -⟩
      exact ⟨fun i _ => hz1 i, fun j _ => hz2 j⟩
  have hmem : ∀ t, (X t, Y t) ∈ S := fun t => by
    rw [hSd]
    exact ⟨fun i => ⟨hδx t i, hX1 t i⟩, fun j => ⟨hδy t j, hY1 t j⟩, h.xs t, h.ys t⟩
  obtain ⟨a, haS, φ, hφ, hlim⟩ := hScpt.tendsto_subseq hmem
  rw [hSd] at haS
  obtain ⟨ha1, ha2, has1, has2⟩ := haS
  simp only [Set.mem_ofPred_eq] at ha1 ha2 has1 has2
  have hlim : Tendsto (fun k => (X (φ k), Y (φ k))) atTop (𝓝 a) := hlim
  have hapos1 : ∀ i, 0 < a.1 i := fun i => (hδxpos i).trans_le (ha1 i).1
  have hapos2 : ∀ j, 0 < a.2 j := fun j => (hδypos j).trans_le (ha2 j).1
  -- the growth vanishes at the limit point
  have hKconv : Tendsto K atTop (𝓝 (⨆ t, K t)) :=
    tendsto_atTop_ciSup hmono ⟨W, Set.forall_mem_range.2 hKW⟩
  have hgrowth0 : Tendsto (fun t => growth A B c η (X t) (Y t)) atTop (𝓝 0) := by
    have hstep : ∀ t, growth A B c η (X t) (Y t) = K (t + 1) - K t := fun t => by
      rw [hK]
      simp only
      rw [h.kl_succ hAB hp hps hq hqs hrow hcol hvw t]
      ring
    simp only [hstep]
    have := (hKconv.comp (tendsto_add_atTop_nat 1)).sub hKconv
    simpa using this
  have hGcont : ContinuousAt (fun z : (Fin m → ℝ) × (Fin n → ℝ) => growth A B c η z.1 z.2) a := by
    unfold growth zRow zCol rowPay colPay
    have h1 : Continuous fun z : (Fin m → ℝ) × (Fin n → ℝ) =>
        ∑ k, z.1 k * Real.exp (η * ∑ j, A k j * z.2 j) := by fun_prop
    have h2 : Continuous fun z : (Fin m → ℝ) × (Fin n → ℝ) =>
        ∑ k, z.2 k * Real.exp (η * ∑ i, z.1 i * B i k) := by fun_prop
    have hz1 : 0 < ∑ k, a.1 k * Real.exp (η * ∑ j, A k j * a.2 j) :=
      sum_pos (fun k _ => mul_pos (hapos1 k) (Real.exp_pos _)) univ_nonempty
    have hz2 : 0 < ∑ k, a.2 k * Real.exp (η * ∑ i, a.1 i * B i k) :=
      sum_pos (fun k _ => mul_pos (hapos2 k) (Real.exp_pos _)) univ_nonempty
    exact ((h1.continuousAt.log hz1.ne').add (h2.continuousAt.log hz2.ne')).sub
      continuousAt_const
  have hGa : growth A B c η a.1 a.2 = 0 := by
    have h1 := hGcont.tendsto.comp hlim
    have h2 := hgrowth0.comp hφ.tendsto_atTop
    simp only [Function.comp_def] at h1 h2
    exact tendsto_nhds_unique h1 h2
  -- the limit point is a fully mixed equalizing profile
  obtain ⟨hrowa, hcola⟩ := equalizing_of_growth_le hAB hη hapos1 has1 hapos2 has2 hGa.le
  have hvwa := sum_rowPay_add_sum_colPay hAB has1 has2 (A := A) (B := B)
  -- and the divergence from it is nondecreasing and tends to zero along the subsequence
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ → ℝ, K' = fun t => kl a.1 (X t) + kl a.2 (Y t) := ⟨_, rfl⟩
  have hmono' : Monotone K' := hK' ▸ h.monotone_kl hAB hapos1 has1 hapos2 has2 hrowa hcola hvwa
  have hKcont : ContinuousAt (fun z : (Fin m → ℝ) × (Fin n → ℝ) => kl a.1 z.1 + kl a.2 z.2) a := by
    unfold kl
    refine (tendsto_finsetSum _ fun i _ => ?_).add (tendsto_finsetSum _ fun j _ => ?_)
    · have h1 : ContinuousAt (fun z : (Fin m → ℝ) × (Fin n → ℝ) => z.1 i) a :=
        ((continuous_apply i).comp continuous_fst).continuousAt
      have hc : ContinuousAt (fun z : (Fin m → ℝ) × (Fin n → ℝ) =>
          a.1 i * Real.log (a.1 i / z.1 i)) a :=
        continuousAt_const.mul ((continuousAt_const.div h1 (hapos1 i).ne').log
          (div_pos (hapos1 i) (hapos1 i)).ne')
      exact hc.tendsto
    · have h1 : ContinuousAt (fun z : (Fin m → ℝ) × (Fin n → ℝ) => z.2 j) a :=
        ((continuous_apply j).comp continuous_snd).continuousAt
      have hc : ContinuousAt (fun z : (Fin m → ℝ) × (Fin n → ℝ) =>
          a.2 j * Real.log (a.2 j / z.2 j)) a :=
        continuousAt_const.mul ((continuousAt_const.div h1 (hapos2 j).ne').log
          (div_pos (hapos2 j) (hapos2 j)).ne')
      exact hc.tendsto
  have hK'lim : Tendsto (fun k => K' (φ k)) atTop (𝓝 0) := by
    have := hKcont.tendsto.comp hlim
    simp only [Function.comp_def] at this
    have h0 : kl a.1 a.1 + kl a.2 a.2 = 0 := by
      simp [kl, div_self (hapos1 _).ne', div_self (hapos2 _).ne']
    rw [h0] at this
    rw [hK']
    exact this
  have hK'0 : K' 0 ≤ 0 := by
    refine ge_of_tendsto hK'lim (Eventually.of_forall fun k => hmono' (Nat.zero_le _))
  have hx0 : a.1 = X 0 := by
    have := kl_nonneg hapos2 (hpos 0).2 has2 (h.ys 0)
    exact eq_of_kl_le_zero hapos1 (hpos 0).1 has1 (h.xs 0) (by rw [hK'] at hK'0; linarith)
  have hy0 : a.2 = Y 0 := by
    have := kl_nonneg hapos1 (hpos 0).1 has1 (h.xs 0)
    exact eq_of_kl_le_zero hapos2 (hpos 0).2 has2 (h.ys 0) (by rw [hK'] at hK'0; linarith)
  rw [hx0, hy0] at hrowa hcola
  exact hstart ⟨hrowa, hcola⟩

end Run

/-! ### Hedge's regret along a run -/

section HedgeRun

open Cslib.MachineLearning.Hedge

variable {d : ℕ} {η : ℝ}

-- The cases of `algLoss_append` and `weights_append` with one last round.
private theorem algLoss_concat (ls : List (Fin d → ℝ)) (ℓ : Fin d → ℝ) (w : Fin d → ℝ) :
    algLoss η (ls ++ [ℓ]) w = algLoss η ls w + roundLoss (weights η ls w) ℓ := by
  rw [algLoss_append]
  simp [algLoss]

private theorem weights_concat (ls : List (Fin d → ℝ)) (ℓ : Fin d → ℝ) (w : Fin d → ℝ) :
    weights η (ls ++ [ℓ]) w = update η (weights η ls w) ℓ := by
  rw [weights_append]
  rfl

-- Hedge from the weights `V 0` plays the run `V` (normalized Hedge), up to positive factors.
private theorem weights_ofFn {V : ℕ → Fin d → ℝ} {L : ℕ → Fin d → ℝ} (hV0 : ∀ i, 0 < V 0 i)
    (_hVs : ∀ t, ∑ i, V t i = 1)
    (hV : ∀ t i, V (t + 1) i = V t i * Real.exp (-η * L t i) /
      ∑ k, V t k * Real.exp (-η * L t k)) :
    ∀ T, ∃ κ : ℝ, 0 < κ ∧
      weights η (List.ofFn fun t : Fin T => L t) (V 0) = fun i => κ * V T i := by
  have hpos : ∀ t i, 0 < V t i := by
    intro t
    induction t with
    | zero => exact hV0
    | succ t ih =>
      intro i
      rw [hV t i]
      have : Nonempty (Fin d) := ⟨i⟩
      exact div_pos (mul_pos (ih i) (Real.exp_pos _))
        (sum_pos (fun k _ => mul_pos (ih k) (Real.exp_pos _)) univ_nonempty)
  intro T
  induction T with
  | zero => exact ⟨1, one_pos, by simp [weights]⟩
  | succ T ih =>
    obtain ⟨κ, hκ, hw⟩ := ih
    rw [List.ofFn_succ', List.concat_eq_append, weights_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hw]
    by_cases hd : Nonempty (Fin d)
    · have hZ : 0 < ∑ k, V T k * Real.exp (-η * L T k) :=
        sum_pos (fun k _ => mul_pos (hpos T k) (Real.exp_pos _)) univ_nonempty
      refine ⟨κ * ∑ k, V T k * Real.exp (-η * L T k), mul_pos hκ hZ, ?_⟩
      funext i
      have hZne : ∑ k, V T k * Real.exp (-(η * L T k)) ≠ 0 := by
        simpa only [neg_mul] using hZ.ne'
      rw [update, hV T i]
      simp only [neg_mul] at hZne ⊢
      field_simp
    · rw [not_nonempty_iff] at hd
      exact ⟨κ, hκ, funext fun i => isEmptyElim i⟩

private theorem roundLoss_smul {κ : ℝ} (hκ : κ ≠ 0) {v : Fin d → ℝ} (hv : ∑ i, v i = 1)
    (ℓ : Fin d → ℝ) : roundLoss (fun i => κ * v i) ℓ = ∑ i, v i * ℓ i := by
  rw [roundLoss, total, ← mul_sum, hv, mul_one]
  have e : ∑ i, κ * v i * ℓ i = κ * ∑ i, v i * ℓ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  field_simp

-- **Hedge's loss along a run** is the expected loss of the run.
private theorem algLoss_ofFn {V : ℕ → Fin d → ℝ} {L : ℕ → Fin d → ℝ} (hV0 : ∀ i, 0 < V 0 i)
    (hVs : ∀ t, ∑ i, V t i = 1)
    (hV : ∀ t i, V (t + 1) i = V t i * Real.exp (-η * L t i) /
      ∑ k, V t k * Real.exp (-η * L t k)) (T : ℕ) :
    algLoss η (List.ofFn fun t : Fin T => L t) (V 0) = ∑ t : Fin T, ∑ i, V t i * L t i := by
  induction T with
  | zero => simp [algLoss]
  | succ T ih =>
    rw [List.ofFn_succ', List.concat_eq_append, algLoss_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Fin.sum_univ_castSucc]
    obtain ⟨κ, hκ, hw⟩ := weights_ofFn hV0 hVs hV T
    rw [hw, roundLoss_smul hκ.ne' (hVs T)]
    simp

-- **Hedge's regret along a run**, from Hoeffding's bound for losses in `[0, 1]`.
private theorem algLoss_ofFn_le (hη : 0 < η) {V : ℕ → Fin d → ℝ} {L : ℕ → Fin d → ℝ}
    (hV0 : ∀ i, 0 < V 0 i) (hVs : ∀ t, ∑ i, V t i = 1)
    (_hV : ∀ t i, V (t + 1) i = V t i * Real.exp (-η * L t i) /
      ∑ k, V t k * Real.exp (-η * L t k))
    (hL : ∀ t i, 0 ≤ L t i ∧ L t i ≤ 1) (T : ℕ) (i : Fin d) :
    algLoss η (List.ofFn fun t : Fin T => L t) (V 0) ≤
      expertLoss i (List.ofFn fun t : Fin T => L t) + Real.log (1 / V 0 i) / η + η * T / 8 := by
  have hd : 0 < d := Fin.pos i
  set ls := List.ofFn fun t : Fin T => L t
  have hb : Bounded ls := by
    intro ℓ hℓ k
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hℓ
    exact hL t k
  have hup := total_weights_le_hoeffding hd hη.le ls (V 0) hV0 hb
  have htot : total (V 0) = 1 := hVs 0
  rw [htot, one_mul] at hup
  have hlow : weights η ls (V 0) i ≤ total (weights η ls (V 0)) := by
    refine single_le_sum (f := weights η ls (V 0)) (fun j _ => ?_) (mem_univ i)
    rw [weights_apply]
    exact mul_nonneg (hV0 j).le (Real.exp_pos _).le
  rw [weights_apply] at hlow
  have hlen : (ls.length : ℝ) = T := by simp [ls]
  rw [hlen] at hup
  have h1 := hlow.trans hup
  have h2 := Real.log_le_log (mul_pos (hV0 i) (Real.exp_pos _)) h1
  rw [Real.log_mul (hV0 i).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h2
  rw [one_div, Real.log_inv, neg_div, ← sub_eq_add_neg]
  have e : η * (Real.log (V 0 i) / η) = Real.log (V 0 i) := by field_simp
  have key : η * algLoss η ls (V 0) ≤
      η * (expertLoss i ls - Real.log (V 0 i) / η + η * T / 8) := by
    rw [mul_add, mul_sub, e]
    nlinarith
  exact le_of_mul_le_mul_left key hη

private theorem expertLoss_ofFn {T : ℕ} (L : ℕ → Fin d → ℝ) (i : Fin d) :
    expertLoss i (List.ofFn fun t : Fin T => L t) = ∑ t : Fin T, L t i := by
  rw [expertLoss, List.map_ofFn, Fin.sum_ofFn]
  rfl

end HedgeRun

/-! ### Time averages -/

section Averages

open MathlibExt.GameTheory.LemkeHowsonWanted Matrix

private theorem dotProduct_mulVec_eq_bilinPayoff (A : Fin m → Fin n → ℝ)
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) :
    p.weights ⬝ᵥ (Matrix.of A *ᵥ q.weights) = bilinPayoff A p q := by
  simp [dotProduct, mulVec, bilinPayoff, mul_sum, mul_assoc]

private theorem bilinPayoff_single_left (A : Fin m → Fin n → ℝ) (i : Fin m)
    (q : StdSimplex ℝ (Fin n)) :
    bilinPayoff A (StdSimplex.single i) q = ∑ j, A i j * q.weights j := by
  rw [bilinPayoff_eq_left]
  simp [Finsupp.single_apply]

private theorem bilinPayoff_single_right (A : Fin m → Fin n → ℝ) (p : StdSimplex ℝ (Fin m))
    (j : Fin n) : bilinPayoff A p (StdSimplex.single j) = ∑ i, p.weights i * A i j := by
  rw [bilinPayoff_eq_right]
  simp [Finsupp.single_apply]

private theorem bilinPayoff_of_add_eq {A B : Fin m → Fin n → ℝ} {c : ℝ}
    (hAB : ∀ i j, A i j + B i j = c) (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) :
    bilinPayoff B p q = c - bilinPayoff A p q := by
  have : ∀ i j, p.weights i * B i j * q.weights j =
      p.weights i * c * q.weights j - p.weights i * A i j * q.weights j := fun i j => by
    rw [← sub_mul, ← mul_sub, ← hAB i j]
    ring
  simp only [bilinPayoff, this, sum_sub_distrib, mul_assoc, ← mul_sum, q.total_of_fintype,
    mul_one, ← sum_mul, p.total_of_fintype, one_mul]

end Averages

/-! ### The theorem -/

open Cslib.MachineLearning.Hedge Matrix MathlibExt.GameTheory
open MathlibExt.Probability.LearningTheory.NoRegretEquilibrium in
/-- **Multiplicative weights diverge from interior equilibria in zero-sum games.** Let `A` and
`B` be the row and column players' payoff matrices of a constant-sum game, `A i j + B i j = c`
(zero-sum when `c = 0`), on `m` rows and `n` columns, and let `(x*, y*)` be a Nash equilibrium
(`IsBimatrixNash A B x* y*`) in which both strategies are fully mixed. Both players run
multiplicative weights simultaneously with the same constant step size `η > 0`, each
maximizing its own payoff: from mixed strategies `x⁰` and `y⁰` with positive coordinates,
$$x^{t+1}_i = \frac{x^t_i\, e^{\eta (A y^t)_i}}{\sum_k x^t_k\, e^{\eta (A y^t)_k}}, \qquad
y^{t+1}_j = \frac{y^t_j\, e^{\eta (B^\top x^t)_j}}{\sum_k y^t_k\, e^{\eta (B^\top x^t)_k}}.$$
Then:
1. the Kullback–Leibler divergence $\mathrm{KL}(x^\star \Vert x^t) + \mathrm{KL}(y^\star \Vert y^t)$
   is nondecreasing in `t`;
2. if `(x⁰, y⁰)` is not a Nash equilibrium, the smallest coordinate of `xᵗ` and `yᵗ` taken
   together tends to `0`, and `(xᵗ, yᵗ)` does not converge to `(x*, y*)`;
3. if the entries of `A` lie in `[a, b]` with `a < b`, then for every `T`, Hedge with step size
   `η (b - a)` from the weights `x⁰` on the losses `(b - (A yᵗ)ᵢ) / (b - a)` of the rounds
   `t < T` has loss `algLoss` equal to the row player's expected loss
   `∑_{t<T} ∑_i xᵗᵢ (b - (A yᵗ)ᵢ) / (b - a)`, which exceeds the loss `expertLoss` of every fixed
   action `i` by at most `log (1 / x⁰ᵢ) / (η (b - a)) + η (b - a) T / 8`; likewise for the column
   player, from the weights `y⁰` on the losses `(((xᵗ)ᵀ A)ⱼ - a) / (b - a)`, with `log (1 / y⁰ⱼ)`;
4. for such entries, the time averages `x̄ = (1/T) ∑_{t<T} xᵗ` and `ȳ` over `T ≥ 1` rounds
   (`avgStrategy`) form an additive `ε_T`-approximate Nash equilibrium
   (`IsAdditiveApproxBimatrixNash`), no unilateral deviation to a pure strategy gaining more than
   `ε_T = (log (1 / min x⁰) + log (1 / min y⁰)) / (η T) + η (b - a)² / 4`; their payoff
   `x̄ᵀ A ȳ` is within `ε_T` of `sup_x inf_y xᵀ A y` over mixed strategies, and `ε_T` tends to
   `η (b - a)² / 4` as `T → ∞`;
5. from the uniform starts, `log (1 / min x⁰) = log m` and `log (1 / min y⁰) = log n`.

Source: J. P. Bailey and G. Piliouras, "Multiplicative Weights Update in Zero-Sum Games", ACM
EC 2018, Sect. 3: Theorem 3.1 (item 1, for exponential multiplicative weights in two-player
constant-sum games, with the step size written `η = ln (1 + ε)`) and Theorem 3.3 (item 2, when
there is an interior equilibrium; its convergence to the boundary is the divergence tending to
infinity). Their footnote 5 says that the time averages of an `O(ε)`-regret dynamics form an
`O(ε)`-approximate equilibrium; the explicit regret bound of item 3, the tolerance `ε_T` of item 4
and its bracket on `sup_x inf_y xᵀ A y` are derived here, the regret bound by the argument of
N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (Cambridge University Press,
2006), Theorem 2.2, which bounds the Hedge weights with Hoeffding's lemma. -/
theorem multiplicativeWeights_diverge_zeroSum (A B : Fin m → Fin n → ℝ) (c : ℝ)
    (hAB : ∀ i j, A i j + B i j = c) (xs : StdSimplex ℝ (Fin m)) (ys : StdSimplex ℝ (Fin n))
    (hNE : IsBimatrixNash A B xs ys) (hxs : ∀ i, 0 < xs.weights i)
    (hys : ∀ j, 0 < ys.weights j) {η : ℝ} (hη : 0 < η) (x : ℕ → StdSimplex ℝ (Fin m))
    (y : ℕ → StdSimplex ℝ (Fin n)) (hx0 : ∀ i, 0 < (x 0).weights i)
    (hy0 : ∀ j, 0 < (y 0).weights j)
    (hx : ∀ t i, (x (t + 1)).weights i = (x t).weights i *
      Real.exp (η * ∑ j, A i j * (y t).weights j) /
        ∑ k, (x t).weights k * Real.exp (η * ∑ j, A k j * (y t).weights j))
    (hy : ∀ t j, (y (t + 1)).weights j = (y t).weights j *
      Real.exp (η * ∑ i, (x t).weights i * B i j) /
        ∑ k, (y t).weights k * Real.exp (η * ∑ i, (x t).weights i * B i k)) :
    Monotone (fun t => ∑ i, xs.weights i * Real.log (xs.weights i / (x t).weights i) +
      ∑ j, ys.weights j * Real.log (ys.weights j / (y t).weights j)) ∧
    (¬ IsBimatrixNash A B (x 0) (y 0) →
      Tendsto (fun t => min (⨅ i, (x t).weights i) (⨅ j, (y t).weights j)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t => ((fun i => (x t).weights i), fun j => (y t).weights j)) atTop
        (𝓝 ((fun i => xs.weights i), fun j => ys.weights j))) ∧
    (∀ a b : ℝ, a < b → (∀ i j, a ≤ A i j ∧ A i j ≤ b) →
      (∀ T : ℕ,
        algLoss (η * (b - a))
            (List.ofFn fun t : Fin T => fun k => (b - ∑ j, A k j * (y t).weights j) / (b - a))
            (fun k => (x 0).weights k) =
          ∑ t : Fin T, ∑ k, (x t).weights k * ((b - ∑ j, A k j * (y t).weights j) / (b - a)) ∧
        (∀ i, algLoss (η * (b - a))
            (List.ofFn fun t : Fin T => fun k => (b - ∑ j, A k j * (y t).weights j) / (b - a))
            (fun k => (x 0).weights k) ≤
          expertLoss i
            (List.ofFn fun t : Fin T => fun k => (b - ∑ j, A k j * (y t).weights j) / (b - a)) +
            Real.log (1 / (x 0).weights i) / (η * (b - a)) + η * (b - a) * T / 8) ∧
        algLoss (η * (b - a))
            (List.ofFn fun t : Fin T => fun k => (∑ i, (x t).weights i * A i k - a) / (b - a))
            (fun k => (y 0).weights k) =
          ∑ t : Fin T, ∑ k, (y t).weights k * ((∑ i, (x t).weights i * A i k - a) / (b - a)) ∧
        ∀ j, algLoss (η * (b - a))
            (List.ofFn fun t : Fin T => fun k => (∑ i, (x t).weights i * A i k - a) / (b - a))
            (fun k => (y 0).weights k) ≤
          expertLoss j
            (List.ofFn fun t : Fin T => fun k => (∑ i, (x t).weights i * A i k - a) / (b - a)) +
            Real.log (1 / (y 0).weights j) / (η * (b - a)) + η * (b - a) * T / 8) ∧
      (∀ (T : ℕ) (hT : 0 < T),
        let ε : ℝ := (Real.log (1 / ⨅ i, (x 0).weights i) +
          Real.log (1 / ⨅ j, (y 0).weights j)) / (η * T) + η * (b - a) ^ 2 / 4
        IsAdditiveApproxBimatrixNash ε A B (avgStrategy hT fun t => x t)
            (avgStrategy hT fun t => y t) ∧
          |bilinPayoff A (avgStrategy hT fun t => x t) (avgStrategy hT fun t => y t) -
            ⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n), bilinPayoff A p q| ≤ ε) ∧
      Tendsto (fun T : ℕ => (Real.log (1 / ⨅ i, (x 0).weights i) +
        Real.log (1 / ⨅ j, (y 0).weights j)) / (η * T) + η * (b - a) ^ 2 / 4) atTop
        (𝓝 (η * (b - a) ^ 2 / 4))) ∧
    ((∀ i, (x 0).weights i = 1 / m) → (∀ j, (y 0).weights j = 1 / n) →
      Real.log (1 / ⨅ i, (x 0).weights i) = Real.log m ∧
        Real.log (1 / ⨅ j, (y 0).weights j) = Real.log n) := by
  classical
  set X : ℕ → Fin m → ℝ := fun t i => (x t).weights i with hXd
  set Y : ℕ → Fin n → ℝ := fun t j => (y t).weights j with hYd
  have hrun : IsRun A B η X Y :=
    ⟨hx0, hy0, fun t => (x t).total_of_fintype, fun t => (y t).total_of_fintype,
      fun t i => hx t i, fun t j => hy t j⟩
  have := hrun.nonempty_m
  have := hrun.nonempty_n
  have hxss : ∑ i, xs.weights i = 1 := xs.total_of_fintype
  have hyss : ∑ j, ys.weights j = 1 := ys.total_of_fintype
  have hrowE := rowPay_eq_of_isBimatrixNash hNE hxs
  have hcolE := colPay_eq_of_isBimatrixNash hNE hys
  have hvw : bilinPayoff A xs ys + bilinPayoff B xs ys = c := by
    have h := sum_rowPay_add_sum_colPay (A := A) (B := B) hAB hxss hyss
    simp only [hrowE, hcolE, ← sum_mul, hxss, hyss, one_mul] at h
    exact h
  have hmin : ¬ IsBimatrixNash A B (x 0) (y 0) →
      Tendsto (fun t => min (⨅ i, (x t).weights i) (⨅ j, (y t).weights j)) atTop (𝓝 0) := by
    intro hnot
    refine hrun.tendsto_min hAB hη.ne' hxs hxss hys hyss hrowE hcolE hvw ?_
    rintro ⟨h1, h2⟩
    exact hnot (isBimatrixNash_of_equalizing h1 h2)
  refine ⟨hrun.monotone_kl hAB hxs hxss hys hyss hrowE hcolE hvw, fun hnot => ⟨hmin hnot, ?_⟩, ?_,
    ?_⟩
  · -- the iterates do not converge to the equilibrium
    intro hlim
    have hX : ∀ i, Tendsto (fun t => (x t).weights i) atTop (𝓝 (xs.weights i)) := fun i =>
      ((continuous_apply i).tendsto _).comp hlim.fst_nhds
    have hY : ∀ j, Tendsto (fun t => (y t).weights j) atTop (𝓝 (ys.weights j)) := fun j =>
      ((continuous_apply j).tendsto _).comp hlim.snd_nhds
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := fun i => xs.weights i)
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j => ys.weights j)
    set κ := min (xs.weights i₀) (ys.weights j₀) / 2
    have hκ : 0 < κ := half_pos (lt_min (hxs i₀) (hys j₀))
    have hevX : ∀ᶠ t in atTop, ∀ i, κ < (x t).weights i :=
      Filter.eventually_all.2 fun i => (hX i).eventually_const_lt (by
        have : xs.weights i₀ ≤ xs.weights i := by
          rw [hi₀]; exact ciInf_le (Set.finite_range _).bddBelow i
        have := min_le_left (xs.weights i₀) (ys.weights j₀)
        have := hxs i
        simp only [κ]
        linarith)
    have hevY : ∀ᶠ t in atTop, ∀ j, κ < (y t).weights j :=
      Filter.eventually_all.2 fun j => (hY j).eventually_const_lt (by
        have : ys.weights j₀ ≤ ys.weights j := by
          rw [hj₀]; exact ciInf_le (Set.finite_range _).bddBelow j
        have := min_le_right (xs.weights i₀) (ys.weights j₀)
        have := hys j
        simp only [κ]
        linarith)
    have hsmall := (hmin hnot).eventually (gt_mem_nhds hκ)
    obtain ⟨t, ht1, ht2, ht3⟩ := (hevX.and (hevY.and hsmall)).exists
    have : κ ≤ min (⨅ i, (x t).weights i) (⨅ j, (y t).weights j) :=
      le_min (le_ciInf fun i => (ht1 i).le) (le_ciInf fun j => (ht2 j).le)
    linarith
  · intro a b hab hA
    have hba : 0 < b - a := sub_pos.2 hab
    set η' := η * (b - a) with hη'
    have hη'pos : 0 < η' := mul_pos hη hba
    have hXs : ∀ t, ∑ i, X t i = 1 := hrun.xs
    have hYs : ∀ t, ∑ j, Y t j = 1 := hrun.ys
    have hpos := hrun.pos
    have hrowab : ∀ t k, a ≤ ∑ j, A k j * (y t).weights j ∧ ∑ j, A k j * (y t).weights j ≤ b :=
      fun t k => by
        have h1 : ∑ j, a * (y t).weights j = a := by rw [← mul_sum]; exact (hYs t).symm ▸ mul_one a
        have h2 : ∑ j, b * (y t).weights j = b := by rw [← mul_sum]; exact (hYs t).symm ▸ mul_one b
        exact ⟨h1 ▸ sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA k j).1 ((hpos t).2 j).le,
          h2 ▸ sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA k j).2 ((hpos t).2 j).le⟩
    have hcolab : ∀ t k, a ≤ ∑ i, (x t).weights i * A i k ∧ ∑ i, (x t).weights i * A i k ≤ b :=
      fun t k => by
        have h1 : ∑ i, (x t).weights i * a = a := by rw [← sum_mul]; exact (hXs t).symm ▸ one_mul a
        have h2 : ∑ i, (x t).weights i * b = b := by rw [← sum_mul]; exact (hXs t).symm ▸ one_mul b
        exact ⟨h1 ▸ sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA i k).1 ((hpos t).1 i).le,
          h2 ▸ sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA i k).2 ((hpos t).1 i).le⟩
    -- the two updates are Hedge updates with step size `η (b - a)` for the rescaled losses
    obtain ⟨RL, hRL⟩ : ∃ RL : ℕ → Fin m → ℝ,
        RL = fun t k => (b - ∑ j, A k j * (y t).weights j) / (b - a) := ⟨_, rfl⟩
    obtain ⟨CL, hCL⟩ : ∃ CL : ℕ → Fin n → ℝ,
        CL = fun t k => (∑ i, (x t).weights i * A i k - a) / (b - a) := ⟨_, rfl⟩
    have hXh : ∀ t i, X (t + 1) i = X t i * Real.exp (-η' * RL t i) /
        ∑ k, X t k * Real.exp (-η' * RL t k) := by
      intro t i
      have e : ∀ k, Real.exp (η * ∑ j, A k j * (y t).weights j) =
          Real.exp (η * b) * Real.exp (-η' * RL t k) := fun k => by
        rw [← Real.exp_add, hRL, hη']
        congr 1
        field_simp
        ring
      simp only [hXd]
      rw [hx t i, e i]
      simp only [e, mul_left_comm _ (Real.exp (η * b)), ← mul_sum]
      rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
    have hYh : ∀ t j, Y (t + 1) j = Y t j * Real.exp (-η' * CL t j) /
        ∑ k, Y t k * Real.exp (-η' * CL t k) := by
      intro t j
      have e : ∀ k, Real.exp (η * ∑ i, (x t).weights i * B i k) =
          Real.exp (η * (c - a)) * Real.exp (-η' * CL t k) := fun k => by
        rw [← Real.exp_add, hCL, hη']
        congr 1
        have hB : ∑ i, (x t).weights i * B i k = c - ∑ i, (x t).weights i * A i k := by
          have : ∀ i, (x t).weights i * B i k = (x t).weights i * c - (x t).weights i * A i k :=
            fun i => by rw [← mul_sub, ← hAB i k]; ring
          rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← sum_mul, hXs t, one_mul]
        rw [hB]
        field_simp
        ring
      simp only [hYd]
      rw [hy t j, e j]
      simp only [e, mul_left_comm _ (Real.exp (η * (c - a))), ← mul_sum]
      rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
    have hRL01 : ∀ t k, 0 ≤ RL t k ∧ RL t k ≤ 1 := fun t k => by
      rw [hRL]
      exact ⟨div_nonneg (by linarith [(hrowab t k).2]) hba.le,
        (div_le_one hba).2 (by linarith [(hrowab t k).1])⟩
    have hCL01 : ∀ t k, 0 ≤ CL t k ∧ CL t k ≤ 1 := fun t k => by
      rw [hCL]
      exact ⟨div_nonneg (by linarith [(hcolab t k).1]) hba.le,
        (div_le_one hba).2 (by linarith [(hcolab t k).2])⟩
    have hX0 : ∀ i, 0 < X 0 i := hx0
    have hY0 : ∀ j, 0 < Y 0 j := hy0
    -- Hedge's losses and regrets
    have hrowId : ∀ T, algLoss η' (List.ofFn fun t : Fin T => RL t) (X 0) =
        ∑ t : Fin T, ∑ i, X t i * RL t i := algLoss_ofFn hX0 hXs hXh
    have hcolId : ∀ T, algLoss η' (List.ofFn fun t : Fin T => CL t) (Y 0) =
        ∑ t : Fin T, ∑ j, Y t j * CL t j := algLoss_ofFn hY0 hYs hYh
    have hrowR : ∀ T i, algLoss η' (List.ofFn fun t : Fin T => RL t) (X 0) ≤
        expertLoss i (List.ofFn fun t : Fin T => RL t) + Real.log (1 / X 0 i) / η' +
          η' * T / 8 :=
      algLoss_ofFn_le hη'pos hX0 hXs hXh hRL01
    have hcolR : ∀ T j, algLoss η' (List.ofFn fun t : Fin T => CL t) (Y 0) ≤
        expertLoss j (List.ofFn fun t : Fin T => CL t) + Real.log (1 / Y 0 j) / η' +
          η' * T / 8 :=
      algLoss_ofFn_le hη'pos hY0 hYs hYh hCL01
    refine ⟨fun T => ?_, fun T hT => ?_, ?_⟩
    · subst hRL hCL
      exact ⟨hrowId T, hrowR T, hcolId T, hcolR T⟩
    · intro ε
      obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := fun i => (x 0).weights i)
      obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j => (y 0).weights j)
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
      -- the regrets in payoff units
      set Rx := Real.log (1 / ⨅ i, (x 0).weights i) / η + η * (b - a) ^ 2 * T / 8
      set Ry := Real.log (1 / ⨅ j, (y 0).weights j) / η + η * (b - a) ^ 2 * T / 8
      have hlogx : ∀ i, Real.log (1 / X 0 i) ≤ Real.log (1 / ⨅ i, (x 0).weights i) := by
        intro i
        rw [← hi₀]
        refine Real.log_le_log (by simpa using hX0 i) ?_
        refine one_div_le_one_div_of_le (hx0 i₀) ?_
        rw [hi₀]
        exact ciInf_le (Set.finite_range _).bddBelow i
      have hlogy : ∀ j, Real.log (1 / Y 0 j) ≤ Real.log (1 / ⨅ j, (y 0).weights j) := by
        intro j
        rw [← hj₀]
        refine Real.log_le_log (by simpa using hY0 j) ?_
        refine one_div_le_one_div_of_le (hy0 j₀) ?_
        rw [hj₀]
        exact ciInf_le (Set.finite_range _).bddBelow j
      set P := ∑ t : Fin T, ∑ k, X t k * ∑ j, A k j * Y t j
      have hrow : ∀ i, ∑ t : Fin T, ∑ j, A i j * Y t j ≤ P + Rx := by
        intro i
        have h := hrowR T i
        rw [hrowId, expertLoss_ofFn] at h
        have e1 : ∑ t : Fin T, ∑ k, X t k * RL t k = (T * b - P) / (b - a) := by
          have : ∀ t : Fin T, ∑ k, X t k * RL t k = (b - ∑ k, X t k * ∑ j, A k j * Y t j) /
              (b - a) := fun t => by
            simp only [hRL, hYd, mul_div_assoc', ← sum_div, mul_sub, sum_sub_distrib, ← sum_mul,
              hXs t, one_mul]
          rw [sum_congr rfl fun t _ => this t, ← sum_div, sum_sub_distrib]
          simp [P]
        have e2 : ∑ t : Fin T, RL t i = (T * b - ∑ t : Fin T, ∑ j, A i j * Y t j) / (b - a) := by
          simp only [hRL, hYd, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        rw [e1, e2] at h
        have h3 := mul_le_mul_of_nonneg_left h hba.le
        have k1 : (b - a) * ((T * b - P) / (b - a)) = T * b - P := mul_div_cancel₀ _ hba.ne'
        have k2 : (b - a) * ((T * b - ∑ t : Fin T, ∑ j, A i j * Y t j) / (b - a) +
            Real.log (1 / X 0 i) / η' + η' * T / 8) = T * b - ∑ t : Fin T, ∑ j, A i j * Y t j +
              (Real.log (1 / X 0 i) / η + η * (b - a) ^ 2 * T / 8) := by
          rw [hη']
          field_simp
          ring
        rw [k1, k2] at h3
        have := hlogx i
        have := div_le_div_of_nonneg_right this hη.le
        simp only [Rx]
        linarith
      have hcol : ∀ j, P ≤ ∑ t : Fin T, ∑ i, X t i * A i j + Ry := by
        intro j
        have h := hcolR T j
        rw [hcolId, expertLoss_ofFn] at h
        have hPt : ∀ t, ∑ k, Y t k * ∑ i, X t i * A i k = ∑ k, X t k * ∑ j, A k j * Y t j :=
          fun t => by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
        have e1 : ∑ t : Fin T, ∑ k, Y t k * CL t k = (P - T * a) / (b - a) := by
          have : ∀ t : Fin T, ∑ k, Y t k * CL t k =
              (∑ k, Y t k * ∑ i, X t i * A i k - a) / (b - a) := fun t => by
            simp only [hCL, mul_div_assoc', ← sum_div, mul_sub, sum_sub_distrib, ← sum_mul,
              hYs t, one_mul]
            rfl
          rw [sum_congr rfl fun t _ => this t, ← sum_div, sum_sub_distrib]
          simp [P, hPt]
        have e2 : ∑ t : Fin T, CL t j = (∑ t : Fin T, ∑ i, X t i * A i j - T * a) / (b - a) := by
          simp only [hCL, hXd, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        rw [e1, e2] at h
        have h3 := mul_le_mul_of_nonneg_left h hba.le
        have k1 : (b - a) * ((P - T * a) / (b - a)) = P - T * a := mul_div_cancel₀ _ hba.ne'
        have k2 : (b - a) * ((∑ t : Fin T, ∑ i, X t i * A i j - T * a) / (b - a) +
            Real.log (1 / Y 0 j) / η' + η' * T / 8) = ∑ t : Fin T, ∑ i, X t i * A i j - T * a +
              (Real.log (1 / Y 0 j) / η + η * (b - a) ^ 2 * T / 8) := by
          rw [hη']
          field_simp
          ring
        rw [k1, k2] at h3
        have := hlogy j
        have := div_le_div_of_nonneg_right this hη.le
        simp only [Ry]
        linarith
      -- the time averages, from main's regret-to-averages bound
      have hrowReg : ∀ i, MathlibExt.GameTheory.MatrixGameCycling.rowRegret (Matrix.of A)
          (fun t : Fin T => x t) (fun t : Fin T => y t) i ≤ Rx := fun i => by
        rw [MathlibExt.GameTheory.MatrixGameCycling.rowRegret]
        simp only [dotProduct_mulVec_eq_bilinPayoff, bilinPayoff_single_left]
        simp only [bilinPayoff_eq_left]
        have := hrow i
        simp only [P, hXd, hYd] at this
        linarith
      have hcolReg : ∀ j, MathlibExt.GameTheory.MatrixGameCycling.colRegret (Matrix.of A)
          (fun t : Fin T => x t) (fun t : Fin T => y t) j ≤ Ry := fun j => by
        rw [MathlibExt.GameTheory.MatrixGameCycling.colRegret]
        simp only [dotProduct_mulVec_eq_bilinPayoff, bilinPayoff_single_right]
        simp only [bilinPayoff_eq_left]
        have := hcol j
        simp only [P, hXd, hYd] at this
        linarith
      have hsaddle : ∀ p q, bilinPayoff A p (avgStrategy hT fun t => y t) -
          bilinPayoff A (avgStrategy hT fun t => x t) q ≤ ε := fun p q => by
        have h := MathlibExt.GameTheory.MatrixGameCycling.payoff_avg_sub_le hT (Matrix.of A)
          (fun t : Fin T => x t) (fun t : Fin T => y t) hrowReg hcolReg p q
        simp only [dotProduct_mulVec_eq_bilinPayoff] at h
        have hε : (Rx + Ry) / T = ε := by
          simp only [Rx, Ry, ε]
          field_simp
          ring
        rwa [hε] at h
      have hx1 : ⨅ i, (x 0).weights i ≤ 1 :=
        (ciInf_le (Set.finite_range _).bddBelow i₀).trans
          ((single_le_sum (fun i _ => (hx0 i).le) (mem_univ i₀)).trans (le_of_eq (hrun.xs 0)))
      have hy1 : ⨅ j, (y 0).weights j ≤ 1 :=
        (ciInf_le (Set.finite_range _).bddBelow j₀).trans
          ((single_le_sum (fun j _ => (hy0 j).le) (mem_univ j₀)).trans (le_of_eq (hrun.ys 0)))
      have hε0 : 0 ≤ ε := by
        have hpx : 0 < ⨅ i, (x 0).weights i := hi₀ ▸ hx0 i₀
        have hpy : 0 < ⨅ j, (y 0).weights j := hj₀ ▸ hy0 j₀
        have h1 : 0 ≤ Real.log (1 / ⨅ i, (x 0).weights i) :=
          Real.log_nonneg (one_le_one_div hpx hx1)
        have h2 : 0 ≤ Real.log (1 / ⨅ j, (y 0).weights j) :=
          Real.log_nonneg (one_le_one_div hpy hy1)
        have : 0 ≤ η * (b - a) ^ 2 / 4 := by positivity
        have : 0 ≤ (Real.log (1 / ⨅ i, (x 0).weights i) + Real.log (1 / ⨅ j, (y 0).weights j)) /
            (η * T) := div_nonneg (by linarith) (by positivity)
        simp only [ε]
        linarith
      refine ⟨⟨hε0, fun i => ?_, fun j => ?_⟩, ?_⟩
      · have := hsaddle (StdSimplex.single i) (avgStrategy hT fun t => y t)
        linarith
      · have := hsaddle (avgStrategy hT fun t => x t) (StdSimplex.single j)
        rw [bilinPayoff_of_add_eq hAB, bilinPayoff_of_add_eq hAB]
        linarith
      · -- the value of the game
        set xS := avgStrategy hT fun t => x t
        set yS := avgStrategy hT fun t => y t
        have hfab : ∀ p q, a ≤ bilinPayoff A p q ∧ bilinPayoff A p q ≤ b := fun p q => by
          rw [bilinPayoff_eq_left]
          have hq : ∀ i, a ≤ ∑ j, A i j * q.weights j ∧ ∑ j, A i j * q.weights j ≤ b := fun i => by
            have h1 : ∑ j, a * q.weights j = a := by rw [← mul_sum, q.total_of_fintype, mul_one]
            have h2 : ∑ j, b * q.weights j = b := by rw [← mul_sum, q.total_of_fintype, mul_one]
            exact ⟨h1 ▸ sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j).1 (q.nonneg j),
              h2 ▸ sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j).2 (q.nonneg j)⟩
          have h1 : ∑ i, p.weights i * a = a := by rw [← sum_mul, p.total_of_fintype, one_mul]
          have h2 : ∑ i, p.weights i * b = b := by rw [← sum_mul, p.total_of_fintype, one_mul]
          exact ⟨h1 ▸ sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i).1 (p.nonneg i),
            h2 ▸ sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i).2 (p.nonneg i)⟩
        have hbB : ∀ p, BddBelow (Set.range fun q => bilinPayoff A p q) := fun p =>
          ⟨a, Set.forall_mem_range.2 fun q => (hfab p q).1⟩
        have hbA' : BddAbove (Set.range fun p => ⨅ q, bilinPayoff A p q) :=
          ⟨b, Set.forall_mem_range.2 fun p => (ciInf_le (hbB p) yS).trans (hfab p yS).2⟩
        have hup : (⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n), bilinPayoff A p q) ≤
            bilinPayoff A xS yS + ε :=
          ciSup_le fun p => (ciInf_le (hbB p) yS).trans (by linarith [hsaddle p yS])
        have hlo : bilinPayoff A xS yS - ε ≤
            ⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n), bilinPayoff A p q :=
          le_trans (le_ciInf fun q => by linarith [hsaddle xS q]) (le_ciSup hbA' xS)
        rw [abs_sub_le_iff]
        constructor <;> linarith
    · have h := tendsto_const_div_atTop_nhds_zero_nat
        ((Real.log (1 / ⨅ i, (x 0).weights i) + Real.log (1 / ⨅ j, (y 0).weights j)) / η)
      have h2 := h.add_const (η * (b - a) ^ 2 / 4)
      rw [zero_add] at h2
      refine h2.congr fun T => ?_
      rw [div_div, mul_comm η]
  · intro hxu hyu
    simp [hxu, hyu, ciInf_const]

end Cslib.GameTheory.MultiplicativeWeightsZeroSum
