/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.MCMCConvergence
public import MathlibExt.Probability.ProbabilityMassFunction.SeparationDistance
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixing and spectrum of the finite Metropolis independence sampler

Draw each proposal from a fixed law $q$, independently of the current state, for a
target $\pi$ of full support. This is the existing `mhStep`/`mhMatrix`, not a new
transition rule. Write $c=\min_x q(x)/\pi(x)$. For at least two states, separation
from **every** point start after $t$ steps is exactly $(1-c)^t$; so is the largest
TV distance between two time-$t$ rows. From any state attaining the minimum ratio
its TV distance to the target is instead $(1-\pi(x))(1-c)^t$.

Subtracting the common $c\pi$ part leaves a nonnegative residual matrix with row
sums $1-c$. At a minimizing state its row and column have only the diagonal entry.
These facts propagate to every power, including the independent-sampling case $c=1$,
without division by $1-c$. When the ratio is used to order states, nested contrasts
give a full eigenbasis and a transition formula that permits repeated eigenvalues.

Source: D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on
Graphs* (2002, recompiled 2014), §11.4.2, Proposition 11.2 and its proof,
pp. 377–378. They give the TV coupling bound and relaxation time, and attribute the
eigenvalue analysis to Liu (1996). The all-start separation and exact row-diameter
arguments are derived here.
-/

noncomputable section
open Finset Matrix MetaMathlibExt
open Cslib.MachineLearning.Sampling
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.Probability.FiniteMarkovChainConvergence (tvDist_pow_le_of_minorization)
open scoped ENNReal Matrix
namespace Cslib.MachineLearning.Sampling.IndependenceSampler
variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "M[" π ", " q "]" => mhMatrix π (fun _ ↦ q)

/-- **Proposal-to-target ratio.** At state $x$ take $q(x)/\pi(x)$. With both laws of
full support, a minimizer of this ratio maximizes the importance weight $\pi(x)/q(x)$.
At such a start the minimum ratio is the acceptance probability averaged over proposals.

Source: reciprocal of the importance weights in Aldous–Fill,
[§11.4.2, p. 377](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377). -/
@[expose] public def ratio (π q : PMF S) (x : S) := pmfReal q x / pmfReal π x

/-- **Common refresh mass.** The minimum proposal-to-target ratio on a nonempty
finite state space. Every transition row dominates this multiple of the target.

Source: $1-\rho$ in Aldous–Fill,
[Proposition 11.2, p. 377](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377). -/
@[expose] public def common [Nonempty S] (π q : PMF S) := univ.inf' univ_nonempty (ratio π q)

/-- **Law after a specified number of steps.** Start at $x$ and iterate the existing
Metropolis–Hastings step with proposal independent of the current state.

Source: the chain in Aldous–Fill,
[§11.4.2, p. 377](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377). -/
@[expose] public def run (π q : PMF S) (x : S) : ℕ → PMF S
  | 0 => PMF.pure x
  | t + 1 => (run π q x t).bind (mhStep π (fun _ ↦ q))

/-- **Matrix powers are the sampler laws.** Each entry of the independence proposal
Metropolis matrix raised to the $t$th power is the corresponding probability in `run`.

Source: discrete-time iteration in Aldous–Fill,
[Proposition 11.2](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377). -/
public theorem run_apply (π q : PMF S) (x y : S) (t : ℕ) :
    pmfReal (run π q x t) y = (M[π, q] ^ t) x y := by
  induction t generalizing y with
  | zero => by_cases e : x = y <;> simp [run, pmfReal, e, eq_comm]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]; change (PMF.bind _ _ y).toReal = _
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun i _ ↦
      ENNReal.mul_ne_top ((run π q x t).apply_ne_top i)
      ((mhStep π (fun _ ↦ q) i).apply_ne_top y))]
    apply sum_congr rfl; intro j _; rw [ENNReal.toReal_mul]
    change pmfReal (run π q x t) j * _ = _; rw [ih]; rfl

omit [Fintype S] [DecidableEq S] in
private lemma off (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) {x y : S} (ne : x ≠ y) :
    M[π, q] x y = pmfReal π y * min (ratio π q x) (ratio π q y) := by
  have id : π x * mhStep π (fun _ ↦ q) x y = min (π x * q y) (π y * q x) := by
    rw [mhStep_apply_of_ne ne, mhAccept, ← mul_assoc,
      mul_min_one_div (ENNReal.mul_ne_top (π.apply_ne_top _) (q.apply_ne_top _))]
  have r := congrArg ENNReal.toReal id
  rw [ENNReal.toReal_min (ENNReal.mul_ne_top (π.apply_ne_top _) (q.apply_ne_top _))
    (ENNReal.mul_ne_top (π.apply_ne_top _) (q.apply_ne_top _))] at r
  simp only [ENNReal.toReal_mul] at r
  change pmfReal π x * M[π, q] x y =
    min (pmfReal π x * pmfReal q y) (pmfReal π y * pmfReal q x) at r
  apply mul_left_cancel₀ (hp x).ne'
  rw [r, ← mul_assoc, mul_min_of_nonneg _ _ (mul_nonneg (hp x).le (hp y).le),
    min_comm]
  unfold ratio; congr 1 <;> field_simp [(hp x).ne', (hp y).ne']

private def acc (π q : PMF S) (x y : S) := pmfReal π y * min (ratio π q x) (ratio π q y)
private def rej (π q : PMF S) (x : S) := 1 - ∑ y, acc π q x y
omit [Fintype S] [DecidableEq S] in
private lemma r_cancel (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) (i : S) :
    pmfReal π i * ratio π q i = pmfReal q i := by
  unfold ratio; field_simp [(hp i).ne']
omit [Fintype S] [DecidableEq S] in
private lemma r_nonneg (π q : PMF S) (x : S) : 0 ≤ ratio π q x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
omit [DecidableEq S] in
private lemma rej_nonneg (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) (x : S) : 0 ≤ rej π q x := by
  apply sub_nonneg.mpr; rw [← pmfReal_sum q]; apply sum_le_sum
  intro j _; rw [← r_cancel π q hp j]
  exact mul_le_mul_of_nonneg_left (min_le_right ..) (hp j).le
private lemma entry (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) (x y : S) :
    M[π, q] x y = acc π q x y + (if x = y then rej π q x else 0) := by
  by_cases ne : x = y
  · subst y; simp only [ite_true]
    have z : ∑ y, M[π, q] x y = 1 :=
      sum_row_of_mem_rowStochastic (mhMatrix_mem_rowStochastic π (fun _ ↦ q)) x
    have d : ∑ y ∈ univ.erase x, M[π, q] x y = ∑ y ∈ univ.erase x, acc π q x y :=
      sum_congr rfl (fun j hj ↦ off π q hp (Ne.symm (mem_erase.mp hj).1))
    rw [← sum_erase_add _ _ (mem_univ x), d] at z
    unfold rej; rw [← sum_erase_add _ _ (mem_univ x)]; linarith only [z]
  · simp [ne, off π q hp ne, acc]
omit [DecidableEq S] in
private lemma min_le [Nonempty S] (π q : PMF S) (x : S) : common π q ≤ ratio π q x :=
  inf'_le _ (mem_univ x)
omit [DecidableEq S] in
private lemma pick [Nonempty S] (π q : PMF S) : ∃ a, ratio π q a = common π q := by
  obtain ⟨a, _, e⟩ := exists_min_image univ (ratio π q) univ_nonempty
  exact ⟨a, le_antisymm (le_inf' _ _ (e · ·)) (min_le ..)⟩
omit [DecidableEq S] in
private lemma c_nonneg [Nonempty S] (π q : PMF S) : 0 ≤ common π q :=
  le_inf' _ _ (fun i _ ↦ r_nonneg π q i)
omit [DecidableEq S] in
private lemma c_le_one [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) : common π q ≤ 1 := by
  calc _ = ∑ i, pmfReal π i * common π q := by rw [← sum_mul, pmfReal_sum, one_mul]
       _ ≤ ∑ i, pmfReal q i :=
         sum_le_sum (fun i _ ↦ (mul_le_mul_of_nonneg_left (min_le π q i) (hp i).le).trans_eq
           (r_cancel π q hp i))
       _ = _ := pmfReal_sum q
omit [DecidableEq S] in
private lemma low [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) (x y : S) :
    common π q * pmfReal π y ≤ M[π, q] x y := by
  classical
  rw [entry π q hp]
  have h := mul_le_mul_of_nonneg_left (le_min (min_le π q x) (min_le π q y)) (hp y).le
  have z : 0 ≤ (if x = y then rej π q x else 0) := by
    split_ifs
    · exact rej_nonneg π q hp x
    · exact le_rfl
  unfold acc; rw [mul_comm (common π q)]; linarith only [h, z]

omit [DecidableEq S] in
/-- **The sharp one-step common mass.** If the target has full support, $c=\min q/\pi$
is in $[0,1]$ and is the greatest $d$ for which every row dominates $d\pi$ when there
are at least two states. A zero proposal probability is allowed; then $c=0$.

Source: the maximal-weight row and rejection rate in Aldous–Fill,
[Proposition 11.2, pp. 377–378](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377);
sharpness derived here. -/
public theorem common_mass [Nontrivial S] (π q : PMF S) (hp : ∀ i, 0 < pmfReal π i) :
    0 ≤ common π q ∧ common π q ≤ 1 ∧
      ∀ d : ℝ, (∀ x y, d * pmfReal π y ≤ M[π, q] x y) ↔ d ≤ common π q := by
  classical
  refine ⟨c_nonneg π q, c_le_one π q hp, ?_⟩; intro d; constructor
  · intro h; obtain ⟨a, ha⟩ := pick π q; obtain ⟨y, hy⟩ := exists_ne a
    have e := h a y
    rw [off π q hp (Ne.symm hy), ha, min_eq_left (min_le π q y),
      mul_comm (pmfReal π y)] at e
    exact (mul_le_mul_iff_left₀ (hp y)).mp e
  · intro h x y; exact (mul_le_mul_of_nonneg_right h (hp y).le).trans (low π q hp x y)

omit [DecidableEq S] in
/-- **Positive-proposal geometric factor.** If the target and proposal have full
support, the common mass is strictly positive, and the factor $1-c$ lies in $[0,1)$.

Source: rejection probability in Aldous–Fill,
[§11.4.2, Proposition 11.2](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377). -/
public theorem factor_bounds [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x)
    (hq : ∀ x, 0 < pmfReal q x) :
    0 ≤ 1 - common π q ∧ 1 - common π q < 1 := by
  obtain ⟨a, h⟩ := pick π q; have c : 0 < common π q := h ▸ div_pos (hq a) (hp a)
  exact ⟨sub_nonneg.mpr (c_le_one π q hp), sub_lt_self _ c⟩

private def remM [Nonempty S] (π q : PMF S) : Matrix S S ℝ :=
  fun x y ↦ M[π, q] x y - common π q * pmfReal π y
omit [DecidableEq S] in
private lemma sum_rem [Nonempty S] (π q : PMF S) (x : S) : ∑ y, remM π q x y = 1 - common π q := by
  classical
  simp only [remM, sum_sub_distrib, ← mul_sum, pmfReal_sum, mul_one]
  rw [sum_row_of_mem_rowStochastic (mhMatrix_mem_rowStochastic π (fun _ ↦ q))]
private lemma sum_pow [Nonempty S] (π q : PMF S) (t : ℕ) (x : S) :
    ∑ y, (remM π q ^ t) x y = (1 - common π q) ^ t := by
  induction t generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ', pow_succ']; simp_rw [Matrix.mul_apply]; rw [sum_comm]
    simp_rw [← mul_sum, ih, ← sum_mul, sum_rem]
private lemma pow_nn [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x)
    (t : ℕ) (x y : S) : 0 ≤ (remM π q ^ t) x y := by
  induction t generalizing x with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg (fun j _ ↦ mul_nonneg (sub_nonneg.mpr (low π q hp x j)) (ih j))
private lemma power [Nonempty S] (π q : PMF S) (t : ℕ) (x y : S) :
    (M[π, q] ^ t) x y = (remM π q ^ t) x y + (1 - (1 - common π q) ^ t) * pmfReal π y := by
  induction t generalizing x y with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ (remM π q), Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [ih, add_mul, sum_add_distrib]
    have e (z) : (remM π q ^ t) x z * M[π, q] z y =
      (remM π q ^ t) x z * remM π q z y +
        (remM π q ^ t) x z * (common π q * pmfReal π y) := by
      unfold remM; ring
    have stat := congrFun (vecMul_mhMatrix π (fun _ ↦ q)) y
    change ∑ z, pmfReal π z * M[π, q] z y = pmfReal π y at stat
    simp_rw [e, sum_add_distrib, ← sum_mul, mul_assoc, ← mul_sum]
    rw [stat, sum_pow, pow_succ]; ring

private lemma special [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) {a : S}
    (ha : ratio π q a = common π q) :
    (∀ j, remM π q a j = if a = j then 1 - common π q else 0) ∧
      (∀ i, remM π q i a = if i = a then 1 - common π q else 0) := by
  have v (j) : acc π q a j = pmfReal π j * common π q := by rw [acc, ha, min_eq_left (min_le ..)]
  have rejEq : rej π q a = 1 - common π q := by
    unfold rej; simp_rw [v]; rw [← sum_mul, pmfReal_sum, one_mul]
  constructor
  · intro j; rw [remM, entry π q hp, v, rejEq]; ring
  · intro i; by_cases eq : i = a
    · subst i; rw [remM, entry π q hp, v, rejEq]; ring
    · rw [remM, off π q hp eq, ha, min_eq_right (min_le ..), ite_eq_right eq]; ring
private lemma special_pow [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) {a : S}
    (ha : ratio π q a = common π q) (t : ℕ) :
    (∀ j, (remM π q ^ t) a j = if a = j then (1 - common π q) ^ t else 0) ∧
      (∀ i, (remM π q ^ t) i a = if i = a then (1 - common π q) ^ t else 0) := by
  obtain ⟨row, col⟩ := special π q hp ha
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    constructor
    · intro j; rw [pow_succ, Matrix.mul_apply]; simp_rw [ih.1, ite_mul, zero_mul]
      simp [row, mul_ite, pow_succ]
    · intro i; rw [pow_succ, Matrix.mul_apply]; simp_rw [col, mul_ite, mul_zero]
      simp [ih.2, ite_mul, pow_succ]

/-- **Exact law at a minimizing ratio.** For a positive target, write $c=\min_x q(x)/\pi(x)$.
From a state $a$ attaining this minimum, the time-$t$ law is $(1-(1-c)^t)\pi+(1-c)^t\delta_a$.
This atom formula covers time zero, tied extrema and $q=\pi$.

Source: iterating the one-step extremal row in Aldous–Fill,
[proof of Proposition 11.2](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=378). -/
public theorem extremal_row [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) {a : S}
    (ha : ratio π q a = common π q) (t : ℕ) (y : S) :
    pmfReal (run π q a t) y = (1 - (1 - common π q) ^ t) * pmfReal π y +
      if a = y then (1 - common π q) ^ t else 0 := by
  rw [run_apply, power, (special_pow π q hp ha t).1, add_comm]

omit [DecidableEq S] in
/-- **Exact separation for every starting state.** On at least two states with
positive target, separation from the target at time $t$ is $(1-\min q/\pi)^t$,
regardless of the start. With full proposal support the factor is less than one;
if any proposal mass vanishes, separation stays one.

Source: all-start separation argument derived here from the extremal row of Aldous–Fill,
[Proposition 11.2, pp. 377–378](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377). -/
public theorem separation [Nontrivial S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) (x : S)
    (t : ℕ) :
    separationDistance (run π q x t) π = (1 - common π q) ^ t := by
  classical
  let b := (1 - common π q) ^ t; let s (y : S) := 1 - pmfReal (run π q x t) y / pmfReal π y
  have eq y : s y = b - (remM π q ^ t) x y / pmfReal π y := by
    dsimp [s, b]; rw [run_apply, power]; field_simp [(hp y).ne']; ring
  obtain ⟨a, ha⟩ := pick π q; obtain ⟨row, col⟩ := special_pow π q hp ha t
  have witness : ∃ y, s y = b := by
    by_cases h : x = a
    · subst x; obtain ⟨y, hy⟩ := exists_ne a
      exact ⟨y, by rw [eq, row, ite_eq_right (Ne.symm hy), zero_div, sub_zero]⟩
    · exact ⟨a, by rw [eq, col, ite_eq_right h, zero_div, sub_zero]⟩
  unfold separationDistance; apply le_antisymm
  · apply max'_le; intro z hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz; change s y ≤ b; rw [eq]
    exact sub_le_self _ (div_nonneg (pow_nn π q hp ..) (hp y).le)
  · obtain ⟨y, hy⟩ := witness; apply le_max'
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, (hp _).ne'⟩, hy⟩

omit [DecidableEq S] in
/-- **Minorization bound in total variation.** With a positive target, the independent
proposal gives the one-step minorization $P(x,y)\ge c\pi(y)$, hence TV distance to the target
from any start is at most $(1-c)^t$. This is a bound, not an asserted equality.

Source: Aldous–Fill,
[§11.4.2, Proposition 11.2(a)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377)
here the Doeblin bound is applied to the actual MH matrix. -/
public theorem tv_bound [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) (t : ℕ)
    (x : S) :
    tvDist (pmfReal (run π q x t)) (pmfReal π) ≤ (1 - common π q) ^ t := by
  classical
  have h := tvDist_pow_le_of_minorization
    (mhMatrix_mem_rowStochastic π (fun _ ↦ q)) (pmfReal_nonneg π)
    (pmfReal_sum π) (vecMul_mhMatrix π (fun _ ↦ q))
    (r := 1) (δ := common π q) (by simpa using low π q hp) t x
  simpa only [Nat.div_one, show pmfReal (run π q x t) = fun y ↦ (M[π, q] ^ t) x y
    from funext fun y ↦ run_apply π q x y t] using h

omit [DecidableEq S] in
private lemma tv_formula (p q : S → ℝ) : tvDist p q = (∑ i, |p i - q i|) / 2 := by rw [tvDist]; ring
omit [DecidableEq S] in
/-- **TV profile from a minimizing ratio.** For a positive target, let $a$ minimize
$q(x)/\pi(x)$ and let $c$ be that minimum. The time-$t$ law from $a$ has TV distance
$(1-\pi(a))(1-c)^t$ to the target. This need not be the largest distance to the
target over all starting states.

Source: derived by iterating the row in Aldous–Fill,
[proof of Proposition 11.2, p. 378](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=378). -/
public theorem extremal_tv [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x) {a : S}
    (ha : ratio π q a = common π q) (t : ℕ) :
    tvDist (pmfReal (run π q a t)) (pmfReal π) = (1 - pmfReal π a) * (1 - common π q) ^ t := by
  classical
  let b := (1 - common π q) ^ t; have pos : 0 ≤ b := pow_nonneg (sub_nonneg.mpr (c_le_one π q hp)) _
  have aa : pmfReal π a ≤ 1 := by
    rw [← pmfReal_sum π]; exact single_le_sum (fun i _ ↦ pmfReal_nonneg π i) (mem_univ a)
  have p y : |pmfReal (run π q a t) y - pmfReal π y|=
      if a = y then (1 - pmfReal π y) * b else pmfReal π y * b := by
    rw [extremal_row π q hp ha]; change |(1 - b) * _ + (if a = y then b else 0) - _|=_
    by_cases h : a = y
    · subst y
      rw [ite_eq_left rfl, ite_eq_left rfl,
        show (1 - b) * pmfReal π a + b - pmfReal π a = (1 - pmfReal π a) * b by ring,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr aa) pos)]
    · rw [ite_eq_right h, ite_eq_right h, add_zero,
        show (1 - b) * pmfReal π y - pmfReal π y = -(pmfReal π y * b) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (hp y).le pos)]
  rw [tv_formula]; simp_rw [p]; rw [← sum_erase_add _ _ (mem_univ a)]; simp only [ite_true]
  have e := sum_erase_add univ (pmfReal π) (mem_univ a); rw [pmfReal_sum] at e
  have k :
      (∑ x ∈ univ.erase a, if a = x then (1 - pmfReal π x) * b else pmfReal π x * b) =
        (∑ x ∈ univ.erase a, pmfReal π x) * b := by
    rw [sum_mul]; apply sum_congr rfl; intro x hx; rw [ite_eq_right (Ne.symm (mem_erase.mp hx).1)]
  rw [k]; change _ = (1 - pmfReal π a) * b; nlinarith only [congrArg (·*b) e]

omit [DecidableEq S] in
/-- **Pairwise TV distances between time-$t$ rows.** For a positive target, put
$c=\min_x q(x)/\pi(x)$. The distance of any two rows is at most $(1-c)^t$. On at least
two states this is the diameter: a minimizer paired with any different start attains it.
On one state the only pair has distance zero, including at time zero.

Source: sharp all-time diameter derived here from Aldous–Fill,
[Proposition 11.2(a) and its proof](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377). -/
public theorem diameter [Nonempty S] (π q : PMF S) (hp : ∀ i, 0 < pmfReal π i) (t : ℕ) :
    (∀ x y, tvDist (pmfReal (run π q x t)) (pmfReal (run π q y t)) ≤ (1 - common π q) ^ t) ∧
    ∀ a y, ratio π q a = common π q → a ≠ y →
      tvDist (pmfReal (run π q a t)) (pmfReal (run π q y t)) = (1 - common π q) ^ t := by
  classical
  let R := remM π q ^ t; let b := (1 - common π q) ^ t
  have val x y : tvDist (pmfReal (run π q x t)) (pmfReal (run π q y t)) =
      (∑ j, |R x j - R y j|) / 2 := by
    rw [tv_formula]; congr 1; apply sum_congr rfl; intro j _
    rw [run_apply, run_apply, power, power, add_sub_add_right_eq_sub]
  have sums x y : (∑ j, (R x j + R y j)) = 2 * b := by
    rw [sum_add_distrib]
    change (∑ j, (remM π q ^ t) x j) + (∑ j, (remM π q ^ t) y j) = _
    rw [sum_pow, sum_pow]; ring
  constructor
  · intro x y; rw [val]; apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [mul_comm _ 2, ← sums x y]; apply sum_le_sum; intro j _
    exact abs_sub_le_iff.mpr ⟨by linarith only [pow_nn π q hp t y j],
      by linarith only [pow_nn π q hp t x j]⟩
  · intro a y ha ne; rw [val]; have e (j) : |R a j - R y j| = R a j + R y j := by
      obtain ⟨row, col⟩ := special_pow π q hp ha t
      change |(remM π q ^ t) a j - (remM π q ^ t) y j|=_
      by_cases eq : j = a
      · subst j; have z := col y; rw [ite_eq_right (Ne.symm ne)] at z
        change _ = (remM π q ^ t) a a + (remM π q ^ t) y a
        rw [z, sub_zero, add_zero, abs_of_nonneg (pow_nn π q hp t _ _)]
      · have z := row j; rw [ite_eq_right (Ne.symm eq)] at z
        change _ = (remM π q ^ t) a j + (remM π q ^ t) y j
        rw [z, zero_sub, abs_neg, zero_add, abs_of_nonneg (pow_nn π q hp t _ _)]
    simp_rw [e]; rw [sums]; ring

omit [DecidableEq S] in
/-- **Sharp TV contraction for arbitrary initial laws.** With a positive target and
$c=\min_x q(x)/\pi(x)$, applying $t$ independent-proposal Metropolis steps contracts
the TV distance between any two starting laws by a factor at most $(1-c)^t$. On at
least two states the point starts in `diameter` attain the bound.

Source: contraction proof derived here from the extremal row in Aldous–Fill,
[Proposition 11.2](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377). -/
public theorem contraction [Nonempty S] (π q : PMF S) (hp : ∀ x, 0 < pmfReal π x)
    (t : ℕ) (μ ν : PMF S) :
    let evolve (p : PMF S) := p.bind (fun x ↦ run π q x t)
    tvDist (pmfReal (evolve μ)) (pmfReal (evolve ν)) ≤
      (1 - common π q) ^ t * tvDist (pmfReal μ) (pmfReal ν) := by
  classical
  intro evolve; let R := remM π q ^ t; let b := (1 - common π q) ^ t
  have law (p : PMF S) (y : S) : pmfReal (evolve p) y =
      (∑ x, pmfReal p x * R x y) + (1 - b) * pmfReal π y := by
    change ((p.bind _) y).toReal = _
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x)
        ((run π q x t).apply_ne_top y))]
    simp_rw [ENNReal.toReal_mul]
    change (∑ x, pmfReal p x * pmfReal (run π q x t) y) = _
    simp_rw [run_apply, power, mul_add, sum_add_distrib, ← sum_mul, pmfReal_sum, one_mul]; rfl
  have d (y : S) : pmfReal (evolve μ) y - pmfReal (evolve ν) y=
      ∑ x, (pmfReal μ x - pmfReal ν x) * R x y := by
    rw [law, law, add_sub_add_right_eq_sub]; simp_rw [sub_mul, sum_sub_distrib]
  have bound : ∑ y, |∑ x, (pmfReal μ x - pmfReal ν x) * R x y| ≤
      (∑ x, |pmfReal μ x - pmfReal ν x|) * b := calc
    _ ≤ ∑ y, ∑ x, |(pmfReal μ x - pmfReal ν x) * R x y| :=
      sum_le_sum fun y _ ↦ abs_sum_le_sum_abs ..
    _ = _ := by
      rw [sum_comm]
      simp_rw [abs_mul, show ∀ x y, |R x y| = R x y
        from fun x y ↦ abs_of_nonneg (pow_nn π q hp t x y)]
      rw [sum_mul]; apply sum_congr rfl; intro x _; rw [← mul_sum]
      exact congrArg (_ * ·) (sum_pow π q t x)
  rw [tv_formula, tv_formula]; simp_rw [d]; dsimp only [b] at bound; linarith only [bound]

section Ordered
variable {n : ℕ}
local notation "V" => Fin (n + 1)
private def above (π : PMF V) (i : V) : ℝ := ∑ j, if i < j then pmfReal π j else 0

/-- **Ordered tail contrasts.** Index states by nondecreasing proposal-to-target
ratio. Column $i$ is zero before $i$, the mass above $i$ at $i$, and $-\pi(i)$
after $i$. The last column is the constant one instead. Distinct columns are
orthogonal for the target-weighted inner product, even when ratios coincide.

Source: finite diagonalization derived here; Aldous–Fill,
[§11.4.2, p. 377](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377),
attributes the eigenvalue analysis to Liu (1996). -/
@[expose] public def contrast (π : PMF V) (i x : V) : ℝ :=
  if i = Fin.last n then 1 else
    (if x = i then ∑ j, if i < j then pmfReal π j else 0 else 0)
      - (if i < x then pmfReal π i else 0)

/-- **Eigenvalues for a positive target in nondecreasing ratio order.** With
$d_i=q(i)/\pi(i)$ in this order, the
nonconstant mode at index $i$ has eigenvalue $\sum_{j>i}(q(j)-d_i\pi(j))$.
The last index denotes the constant mode and has eigenvalue one.

Source: Aldous–Fill,
[§11.4.2](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377),
crediting Liu (1996) for the eigenvalue analysis; the finite contrast proof is derived here. -/
@[expose] public def mode (π q : PMF V) (i : V) : ℝ :=
  if i = Fin.last n then 1 else
    ∑ j, if i < j then pmfReal q j - ratio π q i * pmfReal π j else 0
private lemma c_small (π : PMF V) {i x : V} (hi : i ≠ Fin.last n) (hx : x < i) :
    contrast π i x = 0 := by
  simp [contrast, hi, hx.ne, not_lt.mpr hx.le]
private lemma c_big (π : PMF V) {i x : V} (hi : i ≠ Fin.last n) (hx : i < x) :
    contrast π i x = -pmfReal π i := by
  simp [contrast, hi, Ne.symm hx.ne, hx]
private lemma csum (π : PMF V) {i : V} (hi : i ≠ Fin.last n) :
    (∑ x, pmfReal π x * contrast π i x) = 0 := by
  simp only [contrast, ite_eq_right hi, mul_sub, mul_ite, mul_zero, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true]; rw [mul_sum]
  apply sub_eq_zero.mpr; apply sum_congr rfl; intro x _; split_ifs <;> ring
private lemma mode_rej (π q : PMF V) (hp : ∀ x, 0 < pmfReal π x) (ord : Monotone (ratio π q))
    {i : V} (hi : i ≠ Fin.last n) : mode π q i = rej π q i := by
  rw [mode, ite_eq_right hi, rej, ← pmfReal_sum q, ← sum_sub_distrib]
  apply sum_congr rfl; intro j _; unfold acc; by_cases gt : i < j
  · rw [ite_eq_left gt, min_eq_left (ord gt.le), mul_comm]
  · rw [ite_eq_right gt, min_eq_right (ord (le_of_not_gt gt)), r_cancel π q hp, sub_self]
private lemma weighted_zero (π q : PMF V) (ord : Monotone (ratio π q)) {i : V}
    (hi : i ≠ Fin.last n) {x : V} (hx : x ≤ i) :
    (∑ j, acc π q x j * contrast π i j) = 0 := by
  have e (j) : acc π q x j * contrast π i j = ratio π q x * (pmfReal π j * contrast π i j) := by
    by_cases lt : j < i
    · simp [c_small π hi lt]
    · rw [acc, min_eq_left (ord (hx.trans (le_of_not_gt lt)))]; ring
  simp_rw [e, ← mul_sum, csum π hi, mul_zero]
private lemma action (π q : PMF V) (hp : ∀ x, 0 < pmfReal π x) (f : V → ℝ) (x : V) :
    (M[π, q] *ᵥ f) x = (∑ j, acc π q x j * f j) + rej π q x * f x := by
  change (∑ j, M[π, q] x j * f j) = _
  simp_rw [entry π q hp, add_mul, sum_add_distrib, ite_mul, zero_mul]; simp
private lemma drift (π q : PMF V) (hp : ∀ x, 0 < pmfReal π x) (f : V → ℝ) (x : V) :
    (M[π, q] *ᵥ f) x = f x + ∑ j, acc π q x j * (f j - f x) := by
  rw [action π q hp]; simp only [mul_sub, sum_sub_distrib, ← sum_mul, rej]; ring

/-- **Eigenvectors of the independent-proposal step.** Let every target mass be
positive and index states by nondecreasing $q(i)/\pi(i)$. Each contrast is a right
eigenvector for its corresponding mode, including when ratios tie.

Source: contrast proof derived here, following the weight ordering in Aldous–Fill,
[§11.4.2, p. 377](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377); Liu (1996). -/
public theorem contrast_eigen (π q : PMF V) (hp : ∀ x, 0 < pmfReal π x)
    (ord : Monotone (ratio π q)) (i : V) :
    M[π, q] *ᵥ contrast π i = mode π q i • contrast π i := by
  ext x; change (M[π, q] *ᵥ contrast π i) x = mode π q i * contrast π i x
  by_cases last : i = Fin.last n
  · change (∑ j, M[π, q] x j * contrast π i j) = _
    simp [contrast, mode, last, sum_row_of_mem_rowStochastic
      (mhMatrix_mem_rowStochastic π (fun _ ↦ q))]
  rw [mode_rej π q hp ord last]; by_cases le : x ≤ i
  · rw [action π q hp, weighted_zero π q ord last le, zero_add]; rcases le.lt_or_eq with lt | rfl
    · rw [c_small π last lt]; ring
    · rfl
  · have ix := lt_of_not_ge le; rw [drift π q hp]
    have eq (j) : acc π q x j * (contrast π i j - contrast π i x) =
        acc π q i j * (contrast π i j - contrast π i x) := by
      rcases le_or_gt j i with ji | ij
      · rw [acc, acc, min_eq_right (ord (ji.trans ix.le)), min_eq_right (ord ji)]
      · simp [c_big π last ij, c_big π last ix]
    simp_rw [eq, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [weighted_zero π q ord last le_rfl]; unfold rej; ring

private def U (π : PMF V) : Matrix V V ℝ := fun x i ↦ contrast π i x
private def gram (π : PMF V) (i j : V) := ∑ x, pmfReal π x * contrast π i x * contrast π j x
private lemma gram_pos (π : PMF V) (hp : ∀ x, 0 < pmfReal π x) (i : V) : 0 < gram π i i := by
  have atI : contrast π i i ≠ 0 := by
    by_cases h : i = Fin.last n
    · simp [contrast, h]
    · have z : 0 < above π i := by
        have le := single_le_sum (f := fun j ↦ if i < j then pmfReal π j else 0)
          (fun j _ ↦ by split_ifs <;> positivity) (mem_univ (Fin.last n))
        rw [ite_eq_left (Fin.lt_last_iff_ne_last.mpr h)] at le; exact (hp _).trans_le le
      simpa [contrast, h, above] using z.ne'
  have pos (x : V) : 0 ≤ pmfReal π x * contrast π i x * contrast π i x := by
    rw [mul_assoc]; exact mul_nonneg (hp x).le (mul_self_nonneg _)
  apply lt_of_lt_of_le _
    (single_le_sum (f := fun x ↦ pmfReal π x * contrast π i x * contrast π i x)
      (fun x _ ↦ pos x) (mem_univ i))
  rw [mul_assoc, ← sq]; exact mul_pos (hp i) (sq_pos_of_ne_zero atI)
private lemma orth (π : PMF V) {i j : V} (ne : i ≠ j) : gram π i j = 0 := by
  have ordered {k l : V} (lt : k < l) : gram π k l = 0 := by
    have hk : k ≠ Fin.last n := Fin.lt_last_iff_ne_last.mp (lt_of_lt_of_le lt (Fin.le_last l))
    by_cases last : l = Fin.last n
    · simpa [gram, contrast, ite_eq_left last] using csum π hk
    · have term (x : V) : pmfReal π x * contrast π k x * contrast π l x =
          (pmfReal π x * contrast π l x) * (-pmfReal π k) := by
        by_cases h : x < l
        · simp [c_small π last h]
        · rw [c_big π hk (lt_of_lt_of_le lt (le_of_not_gt h))]; ring
      unfold gram; simp_rw [term, ← sum_mul, csum π last, zero_mul]
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ordered lt
  · have eq : gram π i j = gram π j i := by unfold gram; apply sum_congr rfl; intro k _; ring
    rw [eq, ordered lt]
private def L (π : PMF V) : Matrix V V ℝ := fun i x ↦ pmfReal π x * contrast π i x / gram π i i
private lemma inverse (π : PMF V) (hp : ∀ x, 0 < pmfReal π x) : L π * U π = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have e (k : V) : L π i k * U π k j =
      (pmfReal π k * contrast π i k * contrast π j k) / gram π i i := by
    unfold L U; ring
  simp_rw [e, ← sum_div]; change gram π i j / gram π i i = _; by_cases eq : i = j
  · subst j; simp [(gram_pos π hp i).ne']
  · simp [eq, orth π eq]
private lemma diag_eq (π q : PMF V) (hp : ∀ x, 0 < pmfReal π x) (ord : Monotone (ratio π q)) :
    M[π, q] * U π = U π * diagonal (mode π q) := by
  ext i j; rw [Matrix.mul_diagonal]
  exact (congrFun (contrast_eigen π q hp ord j) i).trans (mul_comm ..)

/-- **Characteristic polynomial with multiplicities.** For a positive target and states
ordered by nondecreasing $q(i)/\pi(i)$, the constant mode contributes $X-1$ and each
other mode contributes $X-\lambda_i$. Equal ratios and
repeated eigenvalues do not require a limiting argument.

Source: full eigenvalue analysis credited to Liu (1996) by Aldous–Fill,
[§11.4.2, p. 377](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377);
the finite contrast diagonalization is derived here. -/
public theorem charpoly_eq (π q : PMF V) (hp : ∀ x, 0 < pmfReal π x)
    (ord : Monotone (ratio π q)) :
    M[π, q].charpoly = ∏ i : V, (Polynomial.X - Polynomial.C (mode π q i)) := by
  have l := inverse π hp; have r := mul_eq_one_comm.mp l
  have e : M[π, q] = (M[π, q] * U π) * L π := by rw [Matrix.mul_assoc, r, mul_one]
  rw [e, Matrix.charpoly_mul_comm, diag_eq π q hp ord, ← Matrix.mul_assoc, l, one_mul,
    Matrix.charpoly_diagonal]

/-- **Every transition atom in ordered contrast coordinates.** Suppose the target has
full support and the states are indexed by nondecreasing $q(i)/\pi(i)$. For a start $x$
and destination $y$, sum $\pi(y)u_i(x)u_i(y)\lambda_i^t/\sum_z\pi(z)u_i(z)^2$ over the
contrast columns $u_i$, including the constant column. Full support makes these norms
positive. The formula allows ties and time zero.

Source: finite eigenbasis formula derived here; Aldous–Fill,
[§11.4.2, p. 377](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377),
citing Liu (1996). -/
public theorem spectral_row (π q : PMF V) (hp : ∀ x, 0 < pmfReal π x)
    (ord : Monotone (ratio π q)) (t : ℕ) (x y : V) :
    pmfReal (run π q x t) y=
      ∑ i, contrast π i x * (mode π q i) ^ t * (pmfReal π y * contrast π i y) /
        (∑ z, pmfReal π z * (contrast π i z) ^ 2) := by
  have l := inverse π hp; have r := mul_eq_one_comm.mp l
  have pow (k : ℕ) : M[π, q] ^ k = U π * diagonal (fun i ↦ (mode π q i) ^ k) * L π := by
    induction k with
    | zero => simp [r]
    | succ k ih =>
      rw [pow_succ', ih, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        diag_eq π q hp ord, Matrix.mul_assoc (U π),
        diagonal_mul_diagonal]
      simp [pow_succ']
  rw [run_apply, pow, Matrix.mul_apply]; apply sum_congr rfl; intro i _
  rw [Matrix.mul_diagonal]; simp only [U, L, gram, ← mul_assoc, pow_two]; ring

/-- **Largest nonconstant eigenvalue.** On at least two states with positive target,
order the states by nondecreasing $q(i)/\pi(i)$ and let $c$ be the minimum. The first
nonconstant mode is $1-c$, and all nonconstant modes lie between zero and $1-c$.

Source: Aldous–Fill,
[Proposition 11.2(b), pp. 377–378](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=377),
for the relaxation time $1/c$ with full proposal support. The ordering of the tail-sum
modes is derived here. -/
public theorem largest_mode (π q : PMF V) (hp : ∀ x, 0 < pmfReal π x)
    (ord : Monotone (ratio π q)) (hn : 0 < n) :
    mode π q 0 = 1 - common π q ∧
      ∀ i, i ≠ Fin.last n → 0 ≤ mode π q i ∧ mode π q i ≤ 1 - common π q := by
  have nz : (0 : V) ≠ Fin.last n := by intro e; have h := congrArg Fin.val e; simp at h; omega
  have eq : ratio π q 0 = common π q :=
    le_antisymm (le_inf' _ _ (fun j _ ↦ ord (Fin.zero_le j))) (min_le ..)
  have at0 : rej π q 0 = 1 - common π q := by
    unfold rej acc
    simp_rw [show ∀ j, min (ratio π q 0) (ratio π q j) = common π q
      from fun j ↦ (min_eq_left (ord (Fin.zero_le j))).trans eq,
      ← sum_mul, pmfReal_sum, one_mul]
  refine ⟨(mode_rej π q hp ord nz).trans at0, ?_⟩
  intro i hi; rw [mode_rej π q hp ord hi]
  refine ⟨rej_nonneg π q hp i, ?_⟩; rw [← at0]; unfold rej
  apply sub_le_sub_left; apply sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_left (min_le_min_right _ (ord (Fin.zero_le i))) (hp j).le

end Ordered
end Cslib.MachineLearning.Sampling.IndependenceSampler
