/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

/-- For positive death rate `d` and real coordinates `x,y`, equilibrium occurs exactly
at the origin or when the types have equal positive density and their birth intensity is `dx`.
Sources: Billiard and Tran, arXiv:1010.2984, (3.1), (3.7), (3.15); derived here for any `b`. -/
theorem drift_eq_zero_iff {d b x y : ℝ} (hd : 0 < d) :
    drift d b x y = (0, 0) ↔ (x = 0 ∧ y = 0) ∨ (0 < x ∧ y = x ∧ b = d * x) := by
  by_cases h : 0 < x ∧ 0 < y
  · simp only [drift, if_pos h, Prod.mk.injEq, sub_eq_zero]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Or.inr ⟨h.1, mul_left_cancel₀ hd.ne' (h₂.symm.trans h₁), h₁⟩
    · rintro (⟨h₀, -⟩ | ⟨-, rfl, hb⟩)
      · exact (h.1.ne' h₀).elim
      · exact ⟨hb, hb⟩
  · simp only [drift, if_neg h, Prod.mk.injEq, zero_sub, neg_eq_zero, mul_eq_zero,
      hd.ne', false_or]
    constructor
    · exact Or.inl
    · rintro (h₀ | ⟨h₁, rfl, -⟩)
      · exact h₀
      · exact (h ⟨h₁, h₁⟩).elim

/-- With positive death rate `d` and positive densities `x,y`, Wright equilibria are exactly
balanced states when `r=d`; fecundity-selection equilibria are balanced states when `r=2d`.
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

/-- Wright's interior drift with real ovule and death rates `r,d` has total-density mode
`(r-d)(x+y)` and imbalance mode `-d(x-y)` whenever both type densities are positive.
Sources: Billiard and Tran, arXiv:1010.2984, (3.2)–(3.3). -/
theorem wright_drift_modes (r d : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let v := drift d (interiorBirth .wright r x y) x y
    v.1 + v.2 = (r - d) * (x + y) ∧ v.1 - v.2 = -d * (x - y) := by
  simp only [drift, if_pos (And.intro hx hy), interiorBirth]
  constructor <;> ring

/-- On the positive diagonal `x=y` with `α,β,d>0` and `d<r<d(1+β)`, the dependence model's
threshold `log(βd/(r-d))/α` is positive; drift of either type is positive exactly above it
and zero exactly at it. This threshold is for balanced densities, not all compositions.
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
  simp only [drift, if_pos (And.intro hx hx)]
  refine ⟨div_pos (Real.log_pos h1) ha, rfl, ?_, ?_⟩
  · rw [← sub_mul, mul_pos_iff_of_pos_right hx, sub_pos, lt_div_iff₀ hden,
      div_lt_iff₀ ha, mul_comm x α, Real.log_lt_iff_lt_exp hk, div_lt_iff₀ hrd]
    constructor <;> intro h <;> linarith
  · rw [← sub_mul, mul_eq_zero, or_iff_left hx.ne', sub_eq_zero, div_eq_iff hden.ne',
      eq_div_iff ha.ne', mul_comm x α]
    conv_rhs => rw [← Real.exp_inj, Real.exp_log hk, eq_div_iff hrd.ne']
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
Sources: Billiard and Tran, arXiv:1010.2984, §4.1.1 and Figure 8; finite-horizon form derived here. -/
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
  split <;> dsimp only
  · rfl
  · apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr <;> apply h

private theorem step_const (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    {i j : ℕ} (hi : i ≠ 0) (c : ℝ) (hj : j ≠ 0) :
    firstStep m r d (fun _ _ => c) i j = c := by
  have hb := birth_nonneg m hr i j
  have hi' : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
  simp only [firstStep, hi, hj, false_or, if_false]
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
    · simpa only [hitWithin, if_neg h] using (hit_range m hr hd 1 i j).1
  | succ n ih => exact step_mono m hr hd ih i j

private theorem hit_tendsto (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (i j : ℕ) :
    Tendsto (fun n => hitWithin m r d n i j) atTop (𝓝 (extinction m r d i j)) := by
  apply tendsto_atTop_ciSup (hit_mono m hr hd i j)
  exact ⟨1, by rintro _ ⟨n, rfl⟩; exact (hit_range m hr hd n i j).2⟩

/-- For either law with nonnegative ovule rate and positive death rate, extinction probability
belongs to `[0,1]`, including initial states on an axis.
Sources: Billiard and Tran, arXiv:1010.2984, §4.1.1; derived here from the jump probabilities. -/
theorem extinction_mem_unit (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (i j : ℕ) :
    0 ≤ extinction m r d i j ∧ extinction m r d i j ≤ 1 :=
  ⟨ge_of_tendsto' (hit_tendsto m hr hd i j) (fun n => (hit_range m hr hd n i j).1),
   le_of_tendsto' (hit_tendsto m hr hd i j) (fun n => (hit_range m hr hd n i j).2)⟩

/-- From any state on either axis a type is already lost, so the eventual hitting probability
is one, for either law (the boundary convention does not depend on the rates).
Sources: Billiard and Tran, arXiv:1010.2984, (4.2). -/
theorem extinction_axis (m : MatingLaw) (r d : ℝ) {i j : ℕ} (h : i = 0 ∨ j = 0) :
    extinction m r d i j = 1 := by simp [extinction, fun n => hit_axis m r d n h]

/-- For either law with nonnegative ovule rate and positive death rate the eventual hitting
probability solves the first-step equation everywhere (including the value one on both axes).
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.1(i), Figure 8. -/
theorem extinction_firstStep (m : MatingLaw) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (i j : ℕ) :
    extinction m r d i j = firstStep m r d (extinction m r d) i j := by
  by_cases h : i = 0 ∨ j = 0
  · simp [extinction_axis m r d h, firstStep, h]
  have ht := (hit_tendsto m hr hd i j).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique ht
  change Tendsto (fun n => firstStep m r d (hitWithin m r d n) i j) atTop _
  simp only [firstStep, if_neg h]
  exact ((((hit_tendsto m hr hd (i - 1) j).const_mul _).add
    ((hit_tendsto m hr hd i (j - 1)).const_mul _)).add
    (((hit_tendsto m hr hd i (j + 1)).add (hit_tendsto m hr hd (i + 1) j)).const_mul _)).div_const _

/-- At positive counts `i,j`, with `r ≥ 0` and `d > 0`, the Wright extinction probability equals
its four neighboring values weighted by `di/((r+d)(i+j))`, `dj/((r+d)(i+j))`, and twice
`r/(2(r+d))`, in the order west, south, north, east.
Sources: Billiard and Tran, arXiv:1010.2984, Proposition 4.1(i), (4.3). -/
theorem wright_recursion {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) :
    let p := extinction .wright r d
    p i j = d * i / ((r + d) * (i + j)) * p (i - 1) j +
      d * j / ((r + d) * (i + j)) * p i (j - 1) +
      r / (2 * (r + d)) * p i (j + 1) + r / (2 * (r + d)) * p (i + 1) j := by
  dsimp only
  rw [extinction_firstStep .wright hr hd i j]
  simp only [firstStep, hi.ne', hj.ne', false_or, if_false, interiorBirth]
  have hs : 0 < (i : ℝ) + j := by positivity
  have hc : 0 < r + d := by positivity
  have he : d * ((i : ℝ) + j) + 2 * (r * (i + j) / 2) = (r + d) * (i + j) := by ring
  rw [he]
  field_simp <;> ring

/-- For either law with `r ≥ 0`, `d > 0`, any nonnegative function `g` above its first-step
update (hence at least one on the axes) bounds extinction from above at every state. In
particular the first-step solution `extinction` is the least nonnegative solution.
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

end Distylous
