/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.CanonicalMarkovChain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary extinction in a distylous plant population

With one recessive homozygous and one dominant heterozygous mating type, a compatible
cross produces either type with probability one half. The state `(i,j)` counts those types.
Extinction here means **loss of either type**, not necessarily death of the last plant at that
jump. We stop the embedded chain on the axes. Its probability of hitting an axis is the
supremum of the probabilities of hitting one within a finite number of jumps.

The two-step calculation at the end distinguishes the fecundity-selection walk of Figure 8
from a one-dimensional walk started at the smaller of the two initial counts.
-/

@[expose] public section

open Filter Topology

namespace Distylous

/-- Two mating laws: every ovule with a compatible mate is fertilized in Wright's model;
under fecundity selection the fertilization probability is the compatible type's frequency.
Sources: Billiard and Tran, arXiv:1010.2984, §§2.2.1, 2.2.3. -/
inductive MatingLaw where
  | wright
  | fecundity
  deriving DecidableEq

/-- The birth intensity of **each** type at positive densities `x,y` and ovule rate `r ≥ 0`:
`r(x+y)/2` for Wright and `rxy/(x+y)` for fecundity selection. Only interior states use it.
Sources: Billiard and Tran, arXiv:1010.2984, Figures 4 and 8. -/
noncomputable def interiorBirth : MatingLaw → ℝ → ℝ → ℝ → ℝ
  | .wright, r, x, y => r * (x + y) / 2
  | .fecundity, r, x, y => r * x * y / (x + y)

/-- With death rate `d`, densities `x,y` and interior per-type birth intensity `b`, the drift
is `(b-dx,b-dy)` if both densities are positive, and `(-dx,-dy)` otherwise.
Sources: Billiard and Tran, arXiv:1010.2984, (2.24), (3.1), (3.14). -/
noncomputable def drift (d b x y : ℝ) : ℝ × ℝ :=
  let a := if 0 < x ∧ 0 < y then b else 0
  (a - d * x, a - d * y)

/-- Equilibrium occurs exactly at the origin or when the types have equal positive density and
the shared birth intensity is `dx`.
Hypothesis: the death rate `d` is positive. The coordinates and birth intensity are real.
Sources: Billiard and Tran, arXiv:1010.2984, (3.1), (3.7), (3.15); derived here for any `b`. -/
theorem drift_eq_zero_iff {d b x y : ℝ} (hd : 0 < d) :
    drift d b x y = (0, 0) ↔ (x = 0 ∧ y = 0) ∨ (0 < x ∧ y = x ∧ b = d * x) := by
  by_cases h : 0 < x ∧ 0 < y
  · simp only [drift, ite_eq_left h, Prod.mk.injEq, sub_eq_zero]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Or.inr ⟨h.1, mul_left_cancel₀ hd.ne' (h₂.symm.trans h₁), h₁⟩
    · rintro (⟨h₀, -⟩ | ⟨-, rfl, hb⟩)
      · exact (h.1.ne' h₀).elim
      · exact ⟨hb, hb⟩
  · simp only [drift, ite_eq_right h, Prod.mk.injEq, zero_sub, neg_eq_zero, mul_eq_zero,
      hd.ne', false_or]
    constructor
    · exact Or.inl
    · rintro (h₀ | ⟨h₁, rfl, -⟩)
      · exact h₀
      · exact (h ⟨h₁, h₁⟩).elim

/-- An interior Wright equilibrium is a balanced state with `r=d`; a fecundity-selection
equilibrium in the interior is a balanced state with `r=2d`. Both characterizations are exact.
Hypotheses: `d > 0`; both type densities `x,y` are positive.
Sources: Billiard and Tran, arXiv:1010.2984, Corollary 3.2 and (3.15). -/
theorem interior_equilibrium_iff (m : MatingLaw) {r d x y : ℝ} (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) :
    drift d (interiorBirth m r x y) x y = (0, 0) ↔
      y = x ∧ r = (match m with | .wright => d | .fecundity => 2 * d) := by
  rw [drift_eq_zero_iff hd]
  simp only [hx.ne', false_and, false_or, hx, true_and]
  constructor <;> rintro ⟨hyx, h⟩ <;> subst y <;> refine ⟨rfl, ?_⟩ <;> cases m
  · simp only [interiorBirth] at h
    exact mul_left_cancel₀ hx.ne' (show x * r = x * d by linarith only [h])
  · simp only [interiorBirth] at h
    rw [div_eq_iff (by positivity)] at h
    have he : (r - 2 * d) * (x * x) = 0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (mul_ne_zero hx.ne' hx.ne'))
  · simp only at h
    simp only [interiorBirth, h]
    ring
  · simp only at h
    simp only [interiorBirth, h]
    apply (div_eq_iff (by positivity)).2
    ring

/-- The sum and difference of the Wright drift components are `(r-d)(x+y)` and `-d(x-y)`.
Hypotheses: `x > 0` and `y > 0`; the ovule and death rates `r,d` are real.
Sources: Billiard and Tran, arXiv:1010.2984, (3.2)–(3.3). -/
theorem wright_drift_modes (r d : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let v := drift d (interiorBirth .wright r x y) x y
    v.1 + v.2 = (r - d) * (x + y) ∧ v.1 - v.2 = -d * (x - y) := by
  simp only [drift, ite_eq_left (And.intro hx hy), interiorBirth]
  constructor <;> ring

/-- For arbitrary real `r,d,x,y,t`, this is the real-valued formula
`exp((r-d)t)((x+y)+(x-y)exp(-rt))/2`. Exchanging `x,y` gives the second coordinate.
Hypotheses for the positive interior Wright trajectory: the ovule rate `r ≥ 0`, time `t ≥ 0`,
and the initial densities `x > 0` and `y > 0`, as proved in `wrightDensity_solves`.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 3.1, (3.3), factored form. -/
noncomputable def wrightDensity (r d x y t : ℝ) : ℝ :=
  Real.exp ((r - d) * t) * ((x + y) + (x - y) * Real.exp (-r * t)) / 2

private theorem density_pos {r t x y : ℝ} (d : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hx : 0 < x) (hy : 0 < y) : 0 < wrightDensity r d x y t := by
  have h := Real.exp_pos (-r * t)
  have h' := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht)
  unfold wrightDensity
  apply div_pos (mul_pos (Real.exp_pos _) _) (by norm_num)
  nlinarith only [mul_pos hx (show 0 < 1 + Real.exp (-r * t) by linarith),
    mul_nonneg hy.le (sub_nonneg.mpr h')]

/-- The explicit Wright coordinate starts at `x`, stays positive and has derivative equal to
the first coordinate of the Wright drift. Exchanging `x,y` gives the second equation.
Hypotheses: `r ≥ 0`, `t ≥ 0`, `x > 0`, and `y > 0`; the death rate `d` is real.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 3.1, (3.1)–(3.3). -/
theorem wrightDensity_solves {r t x y : ℝ} (d : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hx : 0 < x) (hy : 0 < y) :
    let u := wrightDensity r d x y t
    let v := wrightDensity r d y x t
    wrightDensity r d x y 0 = x ∧ 0 < u ∧
      HasDerivAt (wrightDensity r d x y) (drift d (interiorBirth .wright r u v) u v).1 t := by
  have hu := density_pos d hr ht hx hy
  have hv := density_pos d hr ht hy hx
  refine ⟨by simp [wrightDensity], hu, ?_⟩
  have he (a : ℝ) := ((hasDerivAt_id' t).const_mul a).exp
  apply (((he (r - d)).mul ((hasDerivAt_const t (x + y)).add
    ((he (-r)).const_mul (x - y)))).div_const 2).congr_deriv
  simp only [drift, ite_eq_left (And.intro hu hv)]
  simp only [wrightDensity, interiorBirth, Pi.add_apply]
  ring

/-- The explicit Wright coordinate divided by `exp((r-d)t)` tends to `(x+y)/2` as `t→∞`.
This is also the limit for the second coordinate by exchange of `x,y`.
Hypothesis: `r > 0`. The other parameters `d,x,y` are real.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 3.1. -/
theorem wrightDensity_scaled_limit {r : ℝ} (hr : 0 < r) (d x y : ℝ) :
    Tendsto (fun t => wrightDensity r d x y t / Real.exp ((r - d) * t)) atTop
      (𝓝 ((x + y) / 2)) := by
  have hE : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  have hlim := ((tendsto_const_nhds (x := x + y)).add (hE.const_mul (x - y))).div_const 2
  simp only [mul_zero, add_zero] at hlim
  apply hlim.congr
  intro t
  unfold wrightDensity
  field_simp

/-- In the dependence model the diagonal threshold `log(βd/(r-d))/α` is positive. The drift
components coincide, are positive exactly above the threshold, and vanish exactly at it.
Hypotheses: the two densities are both `x > 0`; `d,α,β > 0`; `d < r < d(1+β)`.
Sources: Billiard and Tran, arXiv:1010.2984, (2.7), (3.7), (3.11)–(3.12), Remark 3.7. -/
theorem diagonal_allee_threshold {r d α β x : ℝ} (hd : 0 < d) (ha : 0 < α) (hb : 0 < β)
    (hr : d < r) (hr' : r < d * (1 + β)) (hx : 0 < x) :
    let a := Real.log (β * d / (r - d)) / α
    let b := r * Real.exp (α * x) / (Real.exp (α * x) + β) * x
    let v := drift d b x x
    0 < a ∧ v.1 = v.2 ∧ (0 < v.1 ↔ a < x) ∧ (v.1 = 0 ↔ x = a) := by
  have hrd := sub_pos.mpr hr
  have hk : 0 < β * d / (r - d) := by positivity
  have h1 : 1 < β * d / (r - d) := (lt_div_iff₀ hrd).2 (by linarith)
  have he := Real.exp_pos (α * x)
  have hden : 0 < Real.exp (α * x) + β := by positivity
  simp only [drift, ite_eq_left (And.intro hx hx)]
  refine ⟨div_pos (Real.log_pos h1) ha, trivial, ?_, ?_⟩
  · rw [← sub_mul, mul_pos_iff_of_pos_right hx, sub_pos, lt_div_iff₀ hden,
      div_lt_iff₀ ha, mul_comm x α, Real.log_lt_iff_lt_exp hk, div_lt_iff₀ hrd]
    constructor <;> intro h <;> linarith
  · rw [← sub_mul, mul_eq_zero, or_iff_left hx.ne', sub_eq_zero, div_eq_iff hden.ne',
      eq_div_iff ha.ne', mul_comm x α]
    conv_rhs => rw [← Real.exp_injective.eq_iff, Real.exp_log hk, eq_div_iff hrd.ne']
    constructor <;> intro h <;> linarith

/-- A first-step Dirichlet operator: on either axis return one; in the interior average `f`
with death rates `di,dj` and the two equal birth intensities `b`. The probability interpretation
requires a nonnegative ovule rate `r` and positive death rate `d`.
Sources: Billiard and Tran, arXiv:1010.2984, Figures 4, 8 and (4.2)–(4.3). -/
noncomputable def firstStep (m : MatingLaw) (r d : ℝ) (f : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then 1 else
    let b := interiorBirth m r i j
    (d * i * f (i - 1) j + d * j * f i (j - 1) + b * (f i (j + 1) + f (i + 1) j)) /
      (d * (i + j) + 2 * b)

/-- For a nonnegative ovule rate `r` and positive death rate `d`, the probability of hitting
an axis in at most `n` jumps: start with the axis indicator and apply `firstStep` `n` times.
Sources: Billiard and Tran, arXiv:1010.2984, §4.1.1 and Figure 8; finite horizons derived here. -/
noncomputable def hitWithin (m : MatingLaw) (r d : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => if i = 0 ∨ j = 0 then 1 else 0
  | n + 1, i, j => firstStep m r d (hitWithin m r d n) i j

/-- For either mating law with nonnegative ovule rate and positive death rate, the probability
of ever losing a type is the supremum of its finite-jump hitting probabilities.
Sources: Billiard and Tran, arXiv:1010.2984, (2.25) and §4.1.1. -/
noncomputable def extinction (m : MatingLaw) (r d : ℝ) (i j : ℕ) : ℝ :=
  ⨆ n, hitWithin m r d n i j

private theorem birth_nonneg (m : MatingLaw) {r : ℝ} (hr : 0 ≤ r) (i j : ℕ) :
    0 ≤ interiorBirth m r i j := by cases m <;> unfold interiorBirth <;> positivity

private theorem step_mono (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    {f g : ℕ → ℕ → ℝ} (h : ∀ i j, f i j ≤ g i j) (i j : ℕ) :
    firstStep m r d f i j ≤ firstStep m r d g i j := by
  have hb := birth_nonneg m hr i j
  unfold firstStep
  split
  · rfl
  · apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr <;> apply h

private theorem step_const (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    {i j : ℕ} (hi : i ≠ 0) (c : ℝ) (hj : j ≠ 0) :
    firstStep m r d (fun _ _ => c) i j = c := by
  have hb := birth_nonneg m hr i j
  have hi' : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
  simp only [firstStep, hi, hj, false_or, ite_false]
  apply (div_eq_iff (by positivity)).2
  ring

private theorem hit_axis (m : MatingLaw) (r d : ℝ) (n : ℕ) {i j : ℕ} (h : i = 0 ∨ j = 0) :
    hitWithin m r d n i j = 1 := by cases n <;> simp [hitWithin, firstStep, h]

private theorem hit_range (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (n i j : ℕ) :
    0 ≤ hitWithin m r d n i j ∧ hitWithin m r d n i j ≤ 1 := by
  induction n generalizing i j with
  | zero => unfold hitWithin; split <;> norm_num
  | succ n ih =>
    by_cases hi : i = 0
    · simp [hit_axis m r d _ (Or.inl hi : i = 0 ∨ j = 0)]
    by_cases hj : j = 0
    · simp [hit_axis m r d _ (Or.inr hj : i = 0 ∨ j = 0)]
    simp only [hitWithin]
    constructor
    · exact (step_const m hr hd hi 0 hj).ge.trans
        (step_mono m hr hd (fun i j => (ih i j).1) i j)
    · exact (step_mono m hr hd (fun i j => (ih i j).2) i j).trans
        (step_const m hr hd hi 1 hj).le

private theorem hit_mono (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (i j : ℕ) :
    Monotone (fun n => hitWithin m r d n i j) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing i j with
  | zero =>
    by_cases h : i = 0 ∨ j = 0
    · rw [hit_axis m r d _ h, hit_axis m r d _ h]
    · simpa only [hitWithin, ite_eq_right h] using (hit_range m hr hd 1 i j).1
  | succ n ih => exact step_mono m hr hd ih i j

private theorem hit_tendsto (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (i j : ℕ) :
    Tendsto (fun n => hitWithin m r d n i j) atTop (𝓝 (extinction m r d i j)) := by
  apply tendsto_atTop_ciSup (hit_mono m hr hd i j)
  exact ⟨1, by rintro _ ⟨n, rfl⟩; exact (hit_range m hr hd n i j).2⟩

/-- The extinction probability lies in `[0,1]`, including for initial states on an axis.
Hypotheses: `r ≥ 0` and `d > 0`; either mating law is allowed.
Sources: Billiard and Tran, arXiv:1010.2984, §4.1.1; derived here from the jump probabilities. -/
theorem extinction_mem_unit (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (i j : ℕ) :
    0 ≤ extinction m r d i j ∧ extinction m r d i j ≤ 1 :=
  ⟨ge_of_tendsto' (hit_tendsto m hr hd i j) (fun n => (hit_range m hr hd n i j).1),
   le_of_tendsto' (hit_tendsto m hr hd i j) (fun n => (hit_range m hr hd n i j).2)⟩

/-- The eventual axis-hitting probability is one for either mating law, independently of rates.
Hypothesis: the initial counts satisfy `i=0` or `j=0`, so at least one type is already absent.
Sources: Billiard and Tran, arXiv:1010.2984, (4.2). -/
theorem extinction_axis (m : MatingLaw) (r d : ℝ) {i j : ℕ} (h : i = 0 ∨ j = 0) :
    extinction m r d i j = 1 := by simp [extinction, fun n => hit_axis m r d n h]

/-- The eventual hitting probability for either law solves the first-step equation at every
state, including the boundary value one on both axes.
Hypotheses: `r ≥ 0` and `d > 0`.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.1(i), Figure 8. -/
theorem extinction_firstStep (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (i j : ℕ) :
    extinction m r d i j = firstStep m r d (extinction m r d) i j := by
  by_cases h : i = 0 ∨ j = 0
  · simp [extinction_axis m r d h, firstStep, h]
  have ht := (hit_tendsto m hr hd i j).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique ht
  change Tendsto (fun n => firstStep m r d (hitWithin m r d n) i j) atTop _
  simp only [firstStep, ite_eq_right h]
  exact ((((hit_tendsto m hr hd (i - 1) j).const_mul _).add
    ((hit_tendsto m hr hd i (j - 1)).const_mul _)).add
    (((hit_tendsto m hr hd i (j + 1)).add (hit_tendsto m hr hd (i + 1) j)).const_mul _)).div_const _

/-- Wright's extinction probability is the sum of its west, south, north and east neighbors'
values with weights `di/((r+d)(i+j))`, `dj/((r+d)(i+j))`, `r/(2(r+d))`, and `r/(2(r+d))`.
Hypotheses: `r ≥ 0`, `d > 0`, and both initial counts `i,j` are positive.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.1(i), (4.3). -/
theorem wright_recursion {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) :
    let p := extinction .wright r d
    p i j = d * i / ((r + d) * (i + j)) * p (i - 1) j +
      d * j / ((r + d) * (i + j)) * p i (j - 1) +
      r / (2 * (r + d)) * p i (j + 1) + r / (2 * (r + d)) * p (i + 1) j := by
  dsimp only
  rw [extinction_firstStep .wright hr hd i j]
  simp only [firstStep, hi.ne', hj.ne', false_or, ite_false, interiorBirth]
  have hs : 0 < (i : ℝ) + j := by positivity
  have hc : 0 < r + d := by positivity
  have he : d * ((i : ℝ) + j) + 2 * (r * (i + j) / 2) = (r + d) * (i + j) := by ring
  rw [he]
  field_simp
  ring

/-- A nonnegative supersolution bounds extinction from above at every state. In particular,
the hitting probability is the least nonnegative solution of the boundary-value problem.
Hypotheses: `r ≥ 0`, `d > 0`, and `g(i,j) ≥ 0` for all counts.
At every state `g` dominates its first-step update, so `g ≥ 1` on both axes.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.1(i); comparison derived here. -/
theorem extinction_le_of_superharmonic (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    {g : ℕ → ℕ → ℝ} (hg : ∀ i j, 0 ≤ g i j) (hs : ∀ i j, firstStep m r d g i j ≤ g i j)
    (i j : ℕ) : extinction m r d i j ≤ g i j := by
  apply le_of_tendsto' (hit_tendsto m hr hd i j)
  intro n
  induction n generalizing i j with
  | zero =>
    by_cases h : i = 0 ∨ j = 0
    · simpa [hitWithin, firstStep, h] using hs i j
    · simpa [hitWithin, h] using hg i j
  | succ n ih => exact (step_mono m hr hd ih i j).trans (hs i j)

/-- With fecundity selection, `r=18`, `d=1` and one plant of each genotype, the chance of
axis absorption in at most two jumps is `2/15`, already strictly greater than `2d/r = 1/9`.
Sources: Billiard and Tran, arXiv:1010.2984, Figure 8; counterexample to (4.14) derived here. -/
theorem fecundity_two_jump_counterexample :
    hitWithin .fecundity 18 1 2 1 1 = 2 / 15 ∧ 1 / 9 < extinction .fecundity 18 1 1 1 := by
  have hh : hitWithin .fecundity 18 1 2 1 1 = 2 / 15 := by
    norm_num [hitWithin, firstStep, interiorBirth]
  refine ⟨hh, ?_⟩
  have h := (hit_mono .fecundity (by norm_num : (0 : ℝ) ≤ 18) (by norm_num : (0 : ℝ) < 1)
    1 1).ge_of_tendsto (hit_tendsto .fecundity (by norm_num) (by norm_num) 1 1) 2
  linarith

private theorem step_add (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (f : ℕ → ℕ → ℝ) (c : ℝ) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    firstStep m r d (fun x y => f x y + c) i j = firstStep m r d f i j + c := by
  have hb := birth_nonneg m hr i j
  have hi' : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
  simp only [firstStep, hi, hj, false_or, ite_false]
  have hden : 0 < d * ((i : ℝ) + j) + 2 * interiorBirth m r i j := by positivity
  field_simp
  ring

-- A strict subsolution tending to zero at infinity cannot exceed the hitting probability:
-- any positive excess has a global maximum in the interior, contrary to its strict drift.
private theorem power_le_extinction_of_strict (m : MatingLaw) {r d q : ℝ} (hr : 0 ≤ r)
    (hd : 0 < d) (hq : 0 < q) (hq' : q < 1)
    (hstrict : ∀ i j : ℕ, i ≠ 0 → j ≠ 0 → q ^ (i + j) <
      firstStep m r d (fun x y => q ^ (x + y)) i j) (i j : ℕ) :
    q ^ (i + j) ≤ extinction m r d i j := by
  let e (z : ℕ × ℕ) := q ^ (z.1 + z.2) - extinction m r d z.1 z.2
  by_contra! h
  have hpos : 0 < e (i, j) := sub_pos.mpr h
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hq'
  let K := N + i + j + 1
  let S := Finset.range K ×ˢ Finset.range K
  have memS (x y : ℕ) : (x, y) ∈ S ↔ x < K ∧ y < K := by simp [S]
  have hstart : (i, j) ∈ S := (memS i j).2 (by dsimp [K]; omega)
  obtain ⟨⟨a, b⟩, _, hmax⟩ := Finset.exists_max_image S e ⟨_, hstart⟩
  have hpeak := hmax _ hstart
  have hglobal (x y : ℕ) : e (x, y) ≤ e (a, b) := by
    by_cases hm : (x, y) ∈ S
    · exact hmax _ hm
    · rw [memS] at hm
      have hsize : N ≤ x + y := by dsimp [K] at hm; omega
      have hp := pow_le_pow_of_le_one hq.le hq'.le hsize
      exact (sub_le_self _ (extinction_mem_unit m hr hd x y).1).trans
        (hp.trans (hN.le.trans hpeak))
  have haxis : ¬(a = 0 ∨ b = 0) := by
    intro hab
    have he : e (a, b) ≤ 0 := by
      dsimp only [e]; rw [extinction_axis m r d hab]
      exact sub_nonpos.mpr (pow_le_one₀ hq.le hq'.le)
    exact (hpos.trans_le hpeak).not_ge he
  obtain ⟨ha, hb⟩ := not_or.mp haxis
  have hc := step_mono m hr hd (f := fun x y => q ^ (x + y))
    (g := fun x y => extinction m r d x y + e (a, b))
    (fun x y => by have hh := hglobal x y; dsimp only [e] at hh ⊢; linarith) a b
  rw [step_add m hr hd _ _ ha hb, ← extinction_firstStep m hr hd a b] at hc
  have hs := hstrict a b ha hb
  dsimp only [e] at hc
  linarith

-- At an interior state a jump changes the total by ±1. The geometric test function has
-- positive drift exactly when the death intensity exceeds q times the total birth intensity.
private theorem strict_power (m : MatingLaw) {r d q : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (hq : 0 < q) (hq' : q < 1) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0)
    (hb : 2 * interiorBirth m r i j * q < d * (i + j)) :
    q ^ (i + j) < firstStep m r d (fun x y => q ^ (x + y)) i j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hB := birth_nonneg m hr (i + 1) (j + 1)
  simp only [firstStep, Nat.succ_ne_zero, false_or, ite_false, Nat.add_one_sub_one]
  apply (lt_div_iff₀ (by positivity)).2
  simp only [pow_add, pow_succ, Nat.cast_succ] at *
  have hp := mul_pos (mul_pos (pow_pos hq i) (pow_pos hq j)) hq
  have hmul := mul_pos (mul_pos hp (sub_pos.mpr hq')) (sub_pos.mpr hb)
  linarith only [hmul]

private theorem power_lower (m : MatingLaw) {r d c q : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (hc : 0 ≤ c) (hcap : ∀ i j : ℕ, 2 * interiorBirth m r i j ≤ c * (i + j))
    (hq : 0 < q) (hq' : q ≤ 1) (hqd : c * q ≤ d) (i j : ℕ) :
    q ^ (i + j) ≤ extinction m r d i j := by
  have ht : Tendsto (fun t : ℝ => t ^ (i + j)) (𝓝[<] q) (𝓝 (q ^ (i + j))) :=
    (continuous_id.pow (i + j)).continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hq] with t ht
  apply power_le_extinction_of_strict m hr hd ht.1 (ht.2.trans_le hq') _ i j
  intro x y hx hy
  apply strict_power m hr hd ht.1 (ht.2.trans_le hq') hx hy
  have hx' : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hct : c * t < d := by
    rcases hc.eq_or_lt with hc0 | hc0
    · simpa [← hc0] using hd
    · exact (mul_lt_mul_of_pos_left ht.2 hc0).trans_le hqd
  calc
    _ ≤ (c * (x + y)) * t := mul_le_mul_of_nonneg_right (hcap x y) ht.1.le
    _ = (c * t) * (x + y) := by ring
    _ < _ := mul_lt_mul_of_pos_right hct (by positivity)

private theorem wright_cap (r : ℝ) (i j : ℕ) :
    2 * interiorBirth .wright r i j ≤ r * (i + j) := by unfold interiorBirth; linarith

private theorem fecundity_cap {r : ℝ} (hr : 0 ≤ r) (i j : ℕ) :
    2 * interiorBirth .fecundity r i j ≤ r / 2 * (i + j) := by
  by_cases hs : (i : ℝ) + j = 0
  · simp [interiorBirth, hs]
  have hp : 0 < (i : ℝ) + j := lt_of_le_of_ne (by positivity) (Ne.symm hs)
  simp only [interiorBirth, ← mul_div_assoc]
  apply (div_le_iff₀ hp).2
  nlinarith only [mul_nonneg hr (sq_nonneg ((i : ℝ) - j))]

/-- The Wright chain hits an axis with probability one from every pair of counts,
including at the critical rate `r=d`.
Hypotheses: `d > 0` and `0 ≤ r ≤ d`.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.2(i). -/
theorem wright_extinction_of_le {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hle : r ≤ d) (i j : ℕ) :
    extinction .wright r d i j = 1 := by
  apply le_antisymm (extinction_mem_unit .wright hr hd i j).2
  simpa using power_lower .wright hr hd hr (wright_cap r) zero_lt_one le_rfl
    (show r * 1 ≤ d by simpa using hle) i j

/-- The fecundity-selection chain hits an axis almost surely from every pair of counts,
including at the critical rate `r=2d`.
Hypotheses: `d > 0` and `0 ≤ r ≤ 2d`.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.6(i). -/
theorem fecundity_extinction_of_le {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hle : r ≤ 2 * d)
    (i j : ℕ) : extinction .fecundity r d i j = 1 := by
  apply le_antisymm (extinction_mem_unit .fecundity hr hd i j).2
  simpa using power_lower .fecundity hr hd (by positivity) (fecundity_cap hr) zero_lt_one le_rfl
    (show r / 2 * 1 ≤ d by linarith) i j

/-- The fecundity-selection extinction probability from counts `(i,j)` is at least
`(2d/r)^(i+j)`, in particular at least `(d/r)^(i+j)`.
Hypotheses: `d > 0` and `r > 2d`.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.6(ii); stronger lower bound derived here
from the total birth-rate estimate in the proof of Proposition 4.6(i). -/
theorem fecundity_lower_bound {r d : ℝ} (hd : 0 < d) (hr : 2 * d < r) (i j : ℕ) :
    (d / r) ^ (i + j) ≤ (2 * d / r) ^ (i + j) ∧
      (2 * d / r) ^ (i + j) ≤ extinction .fecundity r d i j := by
  have hr' : 0 < r := by linarith
  constructor
  · gcongr
    linarith
  · apply power_lower .fecundity hr'.le hd (by positivity) (fecundity_cap hr'.le)
      (by positivity) ((div_lt_one hr').2 hr).le _ i j
    field_simp
    linarith

private theorem wright_upper {r d : ℝ} (hd : 0 < d) (hr : d < r) (i j : ℕ) :
    let q := d / r
    extinction .wright r d i j ≤ q ^ i + q ^ j - q ^ (i + j) := by
  let q := d / r
  have hr' := hd.trans hr
  have hq : 0 < q := div_pos hd hr'
  have hq' : q < 1 := (div_lt_one hr').2 hr
  have hdq : d = r * q := by dsimp [q]; field_simp
  change extinction .wright r d i j ≤ q ^ i + q ^ j - q ^ (i + j)
  apply extinction_le_of_superharmonic .wright hr'.le hd
      (g := fun a b => q ^ a + q ^ b - q ^ (a + b)) _ _ i j
  · intro a b
    rw [pow_add]
    nlinarith only [mul_nonneg (pow_nonneg hq.le a) (sub_nonneg.mpr (pow_le_one₀ hq.le hq'.le
      (n := b))), pow_nonneg hq.le b]
  · intro a b
    rcases a with _ | a <;> rcases b with _ | b
    · simp [firstStep]
    · simp [firstStep]
    · simp [firstStep]
    · have hsign : ((a : ℝ) - b) * (q ^ a - q ^ b) ≤ 0 := by
        rcases le_total a b with h | h
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h))
            (sub_nonneg.mpr (pow_le_pow_of_le_one hq.le hq'.le h))
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast h))
            (sub_nonpos.mpr (pow_le_pow_of_le_one hq.le hq'.le h))
      have hdiff := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le (sub_nonneg.mpr hq'.le))
        hsign
      simp only [firstStep, Nat.succ_ne_zero, false_or, ite_false, Nat.add_one_sub_one,
        interiorBirth, pow_add, pow_succ, Nat.cast_succ]
      apply (div_le_iff₀ (by positivity)).2
      rw [hdq] at hdiff ⊢
      linarith only [hdiff]

/-- Wright's extinction probability is between `(d/r)^(i+j)` and
`(d/r)^i+(d/r)^j-(d/r)^(i+j)`, and the survival probability is strictly positive.
Hypotheses: `0 < d < r` and both initial counts `i,j` are positive.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.2(ii), (4.4). -/
theorem wright_extinction_bounds {r d : ℝ} (hd : 0 < d) (hr : d < r) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) :
    let q := d / r
    q ^ (i + j) ≤ extinction .wright r d i j ∧
      extinction .wright r d i j ≤ q ^ i + q ^ j - q ^ (i + j) ∧
      0 < 1 - extinction .wright r d i j := by
  have hr' := hd.trans hr
  have hq := div_pos hd hr'
  have hq' := (div_lt_one hr').2 hr
  have hu := wright_upper hd hr i j
  dsimp only at hu ⊢
  refine ⟨power_lower .wright hr'.le hd hr'.le (wright_cap r) hq hq'.le ?_ i j, hu, ?_⟩
  · field_simp
    rfl
  · rw [pow_add] at hu
    nlinarith only [hu, mul_pos (sub_pos.mpr (pow_lt_one₀ hq.le hq' hi.ne'))
      (sub_pos.mpr (pow_lt_one₀ hq.le hq' hj.ne'))]

/-- In Wright's model the embedded chain hits an axis almost surely exactly when `r ≤ d`.
Hypotheses: `r ≥ 0`, `d > 0`, and the two initial counts are positive.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.2(i). -/
theorem wright_extinction_iff {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) : extinction .wright r d i j = 1 ↔ r ≤ d := by
  refine ⟨fun h => ?_, fun hle => wright_extinction_of_le hr hd hle i j⟩
  by_contra! hs
  have hp := (wright_extinction_bounds hd hs hi hj).2.2
  linarith

-- Above a cutoff the sequence (a+1)q^a decreases. This gives a superharmonic
-- function on a translated quadrant without assuming that the smaller type is a birth–death walk.
private theorem fecundity_large_step {r d q c : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hq' : q < 1) (hdq : d = r * q / 2) (hc : 0 ≤ c) (a b : ℕ)
    (hsign : ((a : ℝ) - b) * (((a : ℝ) + 1) * q ^ a - ((b : ℝ) + 1) * q ^ b) ≤ 0) :
    firstStep .fecundity r d (fun i j => c * (q ^ i + q ^ j)) (a + 1) (b + 1) ≤
      c * (q ^ (a + 1) + q ^ (b + 1)) := by
  have hs : 0 < ((a : ℝ) + 1) + (b + 1) := by positivity
  have hdiff := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hc hd.le) (sub_nonneg.mpr hq'.le)) hsign
  simp only [firstStep, Nat.succ_ne_zero, false_or, ite_false, Nat.add_one_sub_one,
    interiorBirth, pow_succ, Nat.cast_succ]
  apply (div_le_iff₀ (by positivity)).2
  field_simp [hs.ne']
  rw [hdq] at hdiff ⊢
  linarith only [hdiff]

private theorem fecundity_far_bound {r d : ℝ} (hd : 0 < d) (hr : 2 * d < r) :
    ∃ q c : ℝ, 0 < q ∧ q < 1 ∧ 0 < c ∧ ∀ i j : ℕ,
      extinction .fecundity r d i j ≤ c * (q ^ i + q ^ j) := by
  have hr' : 0 < r := by linarith
  let q := 2 * d / r
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := (div_lt_one hr').2 hr
  have hdq : d = r * q / 2 := by dsimp [q]; field_simp
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - q))
  have hK' := (div_lt_iff₀ (sub_pos.mpr hq')).1 hK
  have hanti {a b : ℕ} (ha : K ≤ a) (hab : a ≤ b) :
      ((b : ℝ) + 1) * q ^ b ≤ ((a : ℝ) + 1) * q ^ a := by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      have hk : (K : ℝ) ≤ b := by exact_mod_cast ha.trans hab
      have hh : ((b : ℝ) + 2) * q ≤ b + 1 := by
        nlinarith only [hK', hq', mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hq'.le)]
      refine le_trans ?_ ih
      simp only [Nat.cast_succ, pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hq.le b)]
  let c := (q ^ K)⁻¹
  have hc : 0 < c := inv_pos.mpr (pow_pos hq K)
  have hnorm : c * q ^ K = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq.ne')
  let f (i j : ℕ) := c * (q ^ i + q ^ j)
  refine ⟨q, c, hq, hq', hc, fun i j => le_trans ?_ (min_le_right 1 (f i j))⟩
  apply extinction_le_of_superharmonic .fecundity hr'.le hd
      (g := fun x y => min 1 (f x y)) _ _ i j
  · intro x y
    dsimp [f]; positivity
  · intro x y
    have hone : firstStep .fecundity r d (fun a b => min 1 (f a b)) x y ≤ 1 := by
      by_cases h : x = 0 ∨ y = 0
      · simp [firstStep, h]
      · exact (step_mono .fecundity hr'.le hd (fun a b => min_le_left 1 (f a b)) x y).trans
          (step_const .fecundity hr'.le hd (not_or.mp h).1 1 (not_or.mp h).2).le
    apply le_min hone
    by_cases h : 1 ≤ f x y
    · exact hone.trans h
    have hlarge (n k : ℕ) (he : f n k < 1) : K < n := by
      by_contra! hn
      have ht := pow_le_pow_of_le_one hq.le hq'.le hn
      have hu := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg ht (pow_nonneg hq.le k)) hc.le
      exact he.not_ge (hnorm ▸ hu)
    have hx := hlarge x y (lt_of_not_ge h)
    have hy := hlarge y x (by simpa [f, add_comm] using lt_of_not_ge h)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    refine (step_mono .fecundity hr'.le hd (fun u v => min_le_right 1 (f u v)) _ _).trans ?_
    apply fecundity_large_step hr' hd hq' hdq hc.le
    rcases le_total a b with hab | hba
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hab))
        (sub_nonneg.mpr (hanti (by omega) hab))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hba))
        (sub_nonpos.mpr (hanti (by omega) hba))

-- Probability one at an interior state propagates along either positive-intensity birth edge.
private theorem fecundity_one_births {r d : ℝ} (hr : 0 < r) (hd : 0 < d) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (h : extinction .fecundity r d i j = 1) :
    extinction .fecundity r d (i + 1) j = 1 ∧ extinction .fecundity r d i (j + 1) = 1 := by
  let p := extinction .fecundity r d
  have hu (x y : ℕ) : p x y ≤ 1 := (extinction_mem_unit .fecundity hr.le hd x y).2
  have hb : 0 < interiorBirth .fecundity r i j := by unfold interiorBirth; positivity
  have hrec := extinction_firstStep .fecundity hr.le hd i j
  rw [h] at hrec
  simp only [firstStep, hi.ne', hj.ne', false_or, ite_false] at hrec
  have he := (eq_div_iff (by positivity)).1 hrec
  have hn : 2 ≤ p i (j + 1) + p (i + 1) j := by
    by_contra! hn
    have hb' := mul_lt_mul_of_pos_left hn hb
    have hx := mul_le_mul_of_nonneg_left (hu (i - 1) j) (by positivity : 0 ≤ d * i)
    have hy := mul_le_mul_of_nonneg_left (hu i (j - 1)) (by positivity : 0 ≤ d * j)
    dsimp only [p] at hb' hx hy
    linarith only [he, hb', hx, hy]
  change p (i + 1) j = 1 ∧ p i (j + 1) = 1
  constructor <;> linarith only [hn, hu (i + 1) j, hu i (j + 1)]

/-- Under fecundity selection, axis extinction is almost sure exactly when `r ≤ 2d`.
Hypotheses: `r ≥ 0`, `d > 0`, and both initial counts `i,j` are positive.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.6; the supercritical case is derived
here by comparison outside a finite strip, without using the upper bound in (4.14). -/
theorem fecundity_extinction_iff {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) : extinction .fecundity r d i j = 1 ↔ r ≤ 2 * d := by
  refine ⟨fun h => ?_, fun hle => fecundity_extinction_of_le hr hd hle i j⟩
  by_contra! hs
  have hr' : 0 < r := by linarith
  obtain ⟨q, c, hq, hq', hc, hbound⟩ := fecundity_far_bound hd hs
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (2 * c)) hq'
  have hboth (n : ℕ) : extinction .fecundity r d (i + n) (j + n) = 1 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hx := (fecundity_one_births hr' hd (by omega) (by omega) ih).1
      exact (fecundity_one_births hr' hd (by omega) (by omega) hx).2
  have hB := hbound (i + N) (j + N)
  rw [hboth] at hB
  have hsum := add_le_add (pow_le_pow_of_le_one hq.le hq'.le (Nat.le_add_left N i))
    (pow_le_pow_of_le_one hq.le hq'.le (Nat.le_add_left N j))
  have hmul := mul_le_mul_of_nonneg_left hsum hc.le
  have hlast := (lt_div_iff₀ (by positivity)).1 hN
  linarith

open MeasureTheory ProbabilityTheory MathlibExt.Probability.MarkovChainConstruction
open scoped ENNReal

/-- The transition kernel on the two genotype counts: on an axis it stays put; otherwise the
four Dirac masses west, south, north and east have weights proportional to `di,dj,b,b`, where
`b` is the interior birth intensity of either type. The Markov interpretation requires `r ≥ 0`
and `d > 0`; real weights are embedded in the extended nonnegative reals.
Sources: Billiard and Tran, arXiv:1010.2984, Figures 4 and 8. -/
noncomputable def jumpKernel (m : MatingLaw) (r d : ℝ) : Kernel (ℕ × ℕ) (ℕ × ℕ) where
  toFun := fun (i, j) => if i = 0 ∨ j = 0 then Measure.dirac (i, j) else
    let b := interiorBirth m r i j
    let w := fun u : ℝ => ENNReal.ofReal (u / (d * (i + j) + 2 * b))
    w (d * i) • Measure.dirac (i - 1, j) + w (d * j) • Measure.dirac (i, j - 1) +
      w b • Measure.dirac (i, j + 1) + w b • Measure.dirac (i + 1, j)
  measurable' := Measurable.of_discrete

private theorem jump_average (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 0 ≤ f i j) (ha : ∀ i j, i = 0 ∨ j = 0 → f i j = 1)
    (i j : ℕ) : (∫⁻ z, ENNReal.ofReal (f z.1 z.2) ∂jumpKernel m r d (i, j)) =
      ENNReal.ofReal (firstStep m r d f i j) := by
  by_cases h : i = 0 ∨ j = 0
  · simp [jumpKernel, firstStep, h, ha i j h]
  have hb := birth_nonneg m hr i j
  let b := interiorBirth m r i j
  let D := d * (i + j) + 2 * b
  have hD : 0 ≤ D := by dsimp [D, b]; positivity
  have h₁ : 0 ≤ d * i / D := by positivity
  have h₂ : 0 ≤ d * j / D := by positivity
  have h₃ : 0 ≤ b / D := div_nonneg hb hD
  simp only [jumpKernel, h, ite_false, Kernel.coe_mk, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, firstStep]
  change ENNReal.ofReal (d * i / D) * _ + ENNReal.ofReal (d * j / D) * _ +
    ENNReal.ofReal (b / D) * _ + ENNReal.ofReal (b / D) * _ = _
  rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂, ← ENNReal.ofReal_mul h₃,
    ← ENNReal.ofReal_mul h₃]
  have hw := mul_nonneg h₁ (hf (i - 1) j)
  have hs := mul_nonneg h₂ (hf i (j - 1))
  have hn := mul_nonneg h₃ (hf i (j + 1))
  have he := mul_nonneg h₃ (hf (i + 1) j)
  rw [← ENNReal.ofReal_add hw hs, ← ENNReal.ofReal_add (add_nonneg hw hs) hn,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hw hs) hn) he]
  congr 1
  dsimp only [D, b]
  ring

/-- Each row of the stopped jump kernel is a probability measure, for either mating law.
Hypotheses: the ovule rate `r` is nonnegative and the death rate `d` is positive.
Sources: Billiard and Tran, arXiv:1010.2984, Figures 4 and 8; normalization derived here. -/
theorem jumpKernel_isMarkov (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) :
    IsMarkovKernel (jumpKernel m r d) := by
  refine ⟨fun ⟨i,j⟩ => ⟨?_⟩⟩
  have H := jump_average m hr hd (fun _ _ => 1) (by intros; norm_num) (by intros; rfl) i j
  have he : firstStep m r d (fun _ _ => 1) i j = 1 := by
    by_cases h : i = 0 ∨ j = 0
    · simp [firstStep, h]
    · exact step_const m hr hd (not_or.mp h).1 1 (not_or.mp h).2
  simpa [he] using H

private def axes : Set (ℕ × ℕ) := {z | z.1 = 0 ∨ z.2 = 0}

private theorem jump_pow_axes (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (n i j : ℕ) : ((jumpKernel m r d ^ n) (i, j)) axes =
      ENNReal.ofReal (hitWithin m r d n i j) := by
  induction n generalizing i j with
  | zero =>
    change Measure.dirac (i, j) axes = _
    by_cases h : i = 0 ∨ j = 0 <;> simp [axes, h, hitWithin]
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, Kernel.pow_add_apply_eq_lintegral _ _ _ _ (.of_discrete),
      pow_one]
    have H : (fun z : ℕ × ℕ => ((jumpKernel m r d ^ n) z) axes) =
        fun z => ENNReal.ofReal (hitWithin m r d n z.1 z.2) := funext fun ⟨a,b⟩ => ih a b
    rw [H, Nat.add_comm 1 n]
    exact jump_average m hr hd _ (fun a b => (hit_range m hr hd n a b).1)
      (fun _ _ => hit_axis m r d n) i j

/-- The eventual hitting probability from `(i,j)` equals the canonical embedded-chain path
measure of the event that some finite jump index has a zero count, including index zero.
Hypotheses: `r ≥ 0` and `d > 0`; either mating law and any initial counts are allowed.
Sources: Billiard and Tran, arXiv:1010.2984, (2.25), §4.1.1 and Figure 8; path-law bridge
derived here by continuity from below for the stopped chain. -/
theorem extinction_eq_path_probability (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (i j : ℕ) :
    letI := jumpKernel_isMarkov m hr hd
    extinction m r d i j = (markovChainMeasure (jumpKernel m r d) (Measure.dirac (i,j))).real
      {ω | ∃ n, (ω n).1 = 0 ∨ (ω n).2 = 0} := by
  let κ := jumpKernel m r d
  let _ : IsMarkovKernel κ := jumpKernel_isMarkov m hr hd
  let μ := markovChainMeasure κ (Measure.dirac (i,j))
  let X (n : ℕ) (ω : ℕ → ℕ × ℕ) := ω n
  let E (n : ℕ) := X n ⁻¹' axes
  have hX := isMarkovChain_markovChainMeasure κ (Measure.dirac (i,j))
  have hA : MeasurableSet axes := .of_discrete
  have hE (n : ℕ) : MeasurableSet (E n) := (measurable_pi_apply n) hA
  have hmass (n : ℕ) : μ.real (E n) = hitWithin m r d n i j := by
    have hn := hX.map_eq_bind_pow 0 n
    simp only [zero_add, markovChainMeasure_initial_distribution,
      Measure.dirac_bind (κ ^ n).measurable] at hn
    have hm := congrArg (fun ν : Measure (ℕ × ℕ) => ν axes) hn
    rw [Measure.map_apply (measurable_pi_apply n) hA, jump_pow_axes m hr hd] at hm
    exact (congrArg ENNReal.toReal hm).trans (ENNReal.toReal_ofReal (hit_range m hr hd n i j).1)
  have hstay (n : ℕ) : ∀ᵐ ω ∂μ, ω ∈ E n → ω ∈ E (n + 1) := by
    let f : (ℕ → ℕ × ℕ) → ℝ := (E (n+1))ᶜ.indicator 1
    have hf : Integrable f μ := (integrable_const 1).indicator (hE _).compl
    have hf' : (axesᶜ.indicator (fun _ => (1 : ℝ))) ∘ X (n+1) = f := by
      funext ω; by_cases h : X (n+1) ω ∈ axes <;> simp [f, E, h]
    have hcond := hX.markov_prop n _ hA.compl
    change μ[(axesᶜ.indicator (fun _ => (1 : ℝ))) ∘ X (n+1) | Filtration.piLE n] =ᵐ[μ] _ at hcond
    rw [hf'] at hcond
    have ha : MeasurableSet[Filtration.piLE n] (E n) := hX.adapted n hA
    have hz : ∫ ω in E n, f ω ∂μ = 0 := by
      rw [← setIntegral_condExp (Filtration.piLE.le n) hf ha,
        setIntegral_congr_ae (hE n) (hcond.mono fun _ h _ => h)]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro ω hω
      have haω : ω n ∈ axes := hω
      rcases hz : ω n with ⟨a,b⟩
      rw [hz] at haω
      simp [κ, jumpKernel, haω, show a = 0 ∨ b = 0 from haω, Measure.dirac_apply', hA.compl]
    have hm : μ.real (E n ∩ (E (n+1))ᶜ) = 0 := by
      simpa only [f, setIntegral_indicator (hE _).compl, Pi.one_apply,
        setIntegral_one_eq_measureReal, Set.inter_comm] using hz
    rw [ae_iff]
    simpa only [Set.compl_ofPred, not_imp, Set.inter_def, Set.mem_compl_iff] using
      (measureReal_eq_zero_iff (measure_ne_top μ _)).1 hm
  have hall := ae_all_iff.2 hstay
  have hacc (n : ℕ) : Set.accumulate E n =ᵐ[μ] E n := by
    filter_upwards [hall] with ω h
    constructor
    · intro hmem
      obtain ⟨k, hk, hkω⟩ := Set.mem_accumulate.1 hmem
      induction n, hk using Nat.le_induction with
      | base => exact hkω
      | succ n hkn ih => exact h n (ih (Set.mem_accumulate.2 ⟨k, hkn, hkω⟩))
    · exact fun hn => Set.mem_accumulate.2 ⟨n, le_rfl, hn⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) (Set.monotone_accumulate (s := E))
  rw [Set.iUnion_accumulate] at hlim
  have hu : (⋃ n, E n) = {ω | ∃ n, (ω n).1 = 0 ∨ (ω n).2 = 0} := by ext; simp [E, X, axes]
  change extinction m r d i j = μ.real _
  rw [← hu]
  apply tendsto_nhds_unique (hit_tendsto m hr hd i j)
  refine ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim).congr fun n => ?_
  simpa only [Function.comp_apply, measureReal_def, measure_congr (hacc n)] using hmass n

end Distylous
