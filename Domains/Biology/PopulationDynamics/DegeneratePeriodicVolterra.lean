/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seasonal return maps for the degenerate periodic Volterra system

On a prey season the predator density is constant; on a predator season the prey density
is constant. Integrating the logarithm of the other density therefore gives the time map
of an entire season from its weight integral alone. The order of these maps matters.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace DegeneratePeriodicVolterra

/-- A positive solution with real interaction parameter `r` and real weights `α, β` is a
trajectory `z = (u,v)` on the whole real line with `u,v > 0` and two-sided derivatives
`u' = r α u (1-v)`, `v' = r β v (u-1)` at every time. This includes the equilibrium.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (2.1). -/
def IsPositiveSolution (r : ℝ) (α β : ℝ → ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, 0 < (z t).1 ∧ 0 < (z t).2 ∧
    HasDerivAt (fun s => (z s).1) (r * α t * (z t).1 * (1 - (z t).2)) t ∧
    HasDerivAt (fun s => (z s).2) (r * β t * (z t).2 * ((z t).1 - 1)) t

/-- `HasSeasons α β a b w` splits `[a,b]` into consecutive intervals of positive length.
A pair `(true,A)` records an interval with `β = 0` and `∫ α = A > 0`; `(false,B)` records
one with `α = 0` and `∫ β = B > 0`. Gaps in the active weight are allowed. The empty list
means `a = b`. Adjacent types are not required to differ by this definition.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (2.2)–(2.4). -/
def HasSeasons (α β : ℝ → ℝ) (a b : ℝ) : List (Bool × ℝ) → Prop
  | [] => a = b
  | (prey, mass) :: rest => ∃ c ∈ Ioc a b, 0 < mass ∧
      (if prey then EqOn β 0 (Icc a c) ∧ (∫ t in a..c, α t) = mass
       else EqOn α 0 (Icc a c) ∧ (∫ t in a..c, β t) = mass) ∧
      HasSeasons α β c b rest

/-- With parameter `r`, one prey season of mass `A` sends `(u,v)` to
`(u exp((1-v) r A),v)`. One predator season of mass `B` sends it to `(u,v exp((u-1) r B))`.
The formula is defined on the whole plane, without sign restrictions.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, proof of Theorem 2.1. -/
def seasonStep (r : ℝ) (s : Bool × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if s.1 then (p.1 * exp ((1 - p.2) * r * s.2), p.2)
  else (p.1, p.2 * exp ((p.1 - 1) * r * s.2))

/-- For real `r`, the return map for an ordered list of seasons applies their `seasonStep`s
in chronological order to the initial pair. An empty schedule acts by the identity.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Lemma 2.1. -/
def seasonMap (r : ℝ) (w : List (Bool × ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  w.foldl (fun q s => seasonStep r s q) p

private theorem frozen {x : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt x 0 t) : ∀ t ∈ Icc a b, x t = x a :=
  constant_of_has_deriv_right_zero (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)

private theorem integrate_growth {x w : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hw : Continuous w) (hx : ∀ t, 0 < x t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt x (k * w t * x t) t) :
    x b = x a * exp (k * ∫ t in a..b, w t) := by
  have hdlog (t) (ht : t ∈ uIcc a b) : HasDerivAt (fun s => log (x s)) (k * w t) t := by
    rw [uIcc_of_le hab] at ht
    simpa only [mul_div_cancel_right₀ _ (hx t).ne'] using (hd t ht).log (hx t).ne'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hdlog
    ((continuous_const.mul hw).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at he
  calc
    x b = exp (log (x b)) := (exp_log (hx b)).symm
    _ = exp (log (x a) + k * ∫ t in a..b, w t) := by congr 1; linarith
    _ = x a * exp (k * ∫ t in a..b, w t) := by rw [exp_add, exp_log (hx a)]

/-- **The time map of a season schedule.**

* `α,β` are continuous real weights, and `r` is any real number.
* `z` solves the Volterra equations with both populations positive at all real times.
* The schedule splits `[a,b]` into consecutive seasons of the indicated types and positive masses.

The endpoint `z(b)` is the chronological composition of the season maps applied to `z(a)`.
No periodicity is required.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, proof of Lemma 2.1. -/
theorem solution_end_eq_seasonMap {r a b : ℝ} {α β : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    {w : List (Bool × ℝ)} (hα : Continuous α) (hβ : Continuous β)
    (hz : IsPositiveSolution r α β z) (hw : HasSeasons α β a b w) :
    z b = seasonMap r w (z a) := by
  induction w generalizing a with
  | nil => exact congrArg z hw.symm
  | cons s rest ih =>
    rcases s with ⟨prey, mass⟩
    obtain ⟨c, hc, _, hseg, hrest⟩ := hw
    have hac := hc.1.le
    have hcc : c ∈ Icc a c := ⟨hac, le_rfl⟩
    rw [ih hrest]
    change seasonMap r rest (z c) = seasonMap r rest (seasonStep r (prey, mass) (z a))
    congr 1
    cases prey with
    | false =>
      obtain ⟨hzero, hmass⟩ := hseg
      have hu := frozen (x := fun s => (z s).1) (a := a) (b := c) (fun t ht => by
        simpa [show α t = 0 from hzero ht] using (hz t).2.2.1)
      have hv := integrate_growth (x := fun s => (z s).2) (k := ((z a).1 - 1) * r)
        hac hβ (fun t => (hz t).2.1) (fun t ht => by
          convert (hz t).2.2.2 using 1
          rw [hu t ht]
          ring)
      exact Prod.ext (hu c hcc) (by simpa [seasonStep, hmass] using hv)
    | true =>
      obtain ⟨hzero, hmass⟩ := hseg
      have hv := frozen (x := fun s => (z s).2) (a := a) (b := c) (fun t ht => by
        simpa [show β t = 0 from hzero ht] using (hz t).2.2.2)
      have hu := integrate_growth (x := fun s => (z s).1) (k := (1 - (z a).2) * r)
        hac hα (fun t => (hz t).1) (fun t ht => by
          convert (hz t).2.2.1 using 1
          rw [hv t ht]
          ring)
      exact Prod.ext (by simpa [seasonStep, hmass] using hu) (hv c hcc)

private theorem exp_step_fixed {x y : ℝ} (hx : 0 < x) (h : x * exp y = x) : y = 0 := by
  apply Real.exp_injective
  rw [exp_zero]
  exact mul_left_cancel₀ hx.ne' (h.trans (mul_one x).symm)

/-- **Fixed points of one prey season followed by one predator season.**

* `r > 0` is the interaction parameter.
* `A > 0` and `B > 0` are the respective prey and predator masses.
* The initial pair `p = (u,v)` satisfies `u > 0` and `v > 0`.

The return map fixes `p` if and only if `p = (1,1)`.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.1. -/
theorem onePair_fixed_iff {r A B : ℝ} {p : ℝ × ℝ} (hr : 0 < r) (hA : 0 < A)
    (hB : 0 < B) (hu : 0 < p.1) (hv : 0 < p.2) :
    seasonMap r [(true, A), (false, B)] p = p ↔ p = (1, 1) := by
  constructor
  · intro h
    have h₁ : p.1 * exp ((1 - p.2) * r * A) = p.1 := congrArg Prod.fst h
    have h₂ : p.2 * exp ((p.1 * exp ((1 - p.2) * r * A) - 1) * r * B) = p.2 :=
      congrArg Prod.snd h
    rw [h₁] at h₂
    have e₁ := exp_step_fixed hu h₁
    have e₂ := exp_step_fixed hv h₂
    rw [mul_eq_zero, or_iff_left hA.ne', mul_eq_zero, or_iff_left hr.ne'] at e₁
    rw [mul_eq_zero, or_iff_left hB.ne', mul_eq_zero, or_iff_left hr.ne'] at e₂
    exact Prod.ext (sub_eq_zero.mp e₂) (sub_eq_zero.mp e₁).symm
  · rintro rfl
    simp [seasonMap, seasonStep]

private theorem scalar_return_iff {u c : ℕ → ℝ} {k : ℝ} (hp : 0 < u 0) (hk : k ≠ 0)
    (hstep : ∀ j, u (j + 1) = u j * exp (c j * k)) (n : ℕ) :
    u n = u 0 ↔ ∑ j ∈ Finset.range n, c j = 0 := by
  have he (i : ℕ) : u i = u 0 * exp ((∑ j ∈ Finset.range i, c j) * k) := by
    induction i with
    | zero => simp
    | succ i ih => rw [hstep i, ih, Finset.sum_range_succ, add_mul, exp_add, mul_assoc]
  rw [he n]
  constructor
  · exact fun h => (mul_eq_zero.mp (exp_step_fixed hp h)).resolve_right hk
  · intro h
    simp [h]

/-- **Population sums characterize return.**

* `r > 0` is the interaction parameter.
* `A > 0` and `B > 0` are the masses of one prey season followed by one predator season.
* The initial pair has two strictly positive coordinates.
* `n` is any natural number, including zero.

Let `(uⱼ,vⱼ)` be the orbit under the one-pair map. Its `n`th iterate returns to the initial
pair if and only if both sums over `0 ≤ j < n` equal `n`. This tests return, not minimal period.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (2.7)–(2.8). -/
theorem iterate_eq_iff_population_sums {r A B : ℝ} {p : ℝ × ℝ}
    (hr : 0 < r) (hA : 0 < A) (hB : 0 < B) (hu : 0 < p.1) (hv : 0 < p.2) (n : ℕ) :
    let P := seasonMap r [(true, A), (false, B)]
    P^[n] p = p ↔ (∑ j ∈ Finset.range n, (P^[j] p).1) = n ∧
      (∑ j ∈ Finset.range n, (P^[j] p).2) = n := by
  let P := seasonMap r [(true, A), (false, B)]
  let q := fun i : ℕ => P^[i] p
  have hs (i : ℕ) : q (i + 1) = P (q i) := Function.iterate_succ_apply' P i p
  have h₁ (i : ℕ) : (q (i + 1)).1 = (q i).1 * exp ((1 - (q i).2) * (r * A)) := by
    rw [hs, ← mul_assoc]
    rfl
  have h₂ (i : ℕ) : (q (i + 1)).2 = (q i).2 * exp (((q (i + 1)).1 - 1) * (r * B)) := by
    rw [hs, ← mul_assoc]
    rfl
  have e₁ := scalar_return_iff (u := fun j => (q j).1) (c := fun j => 1 - (q j).2)
    hu (mul_pos hr hA).ne' h₁ n
  have e₂ := scalar_return_iff (u := fun j => (q j).2) (c := fun j => (q (j + 1)).1 - 1)
    hv (mul_pos hr hB).ne' h₂ n
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, sub_eq_zero] at e₁ e₂
  have hshift := (Finset.sum_range_succ' (fun j => (q j).1) n).symm.trans
    (Finset.sum_range_succ (fun j => (q j).1) n)
  change q n = q 0 ↔ (∑ j ∈ Finset.range n, (q j).1) = n ∧
    (∑ j ∈ Finset.range n, (q j).2) = n
  constructor
  · intro h
    have hu' := congrArg Prod.fst h
    have hv' := congrArg Prod.snd h
    exact ⟨by linarith [e₂.mp hv', hu'], (e₁.mp hu').symm⟩
  · rintro ⟨hu', hv'⟩
    have hu'' := e₁.mpr hv'.symm
    exact Prod.ext hu'' (e₂.mpr (by linarith))

/-- **Initial data of a harmonic solution.**

* The interaction parameter `r` is positive.
* The real weights `α,β` are continuous.
* One prey season of mass `A > 0` followed by one predator season of mass `B > 0` fills `[0,T]`.
* `z` is a positive solution of the Volterra equations and is `T`-periodic.

Then `z(0) = (1,1)`.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.1. -/
theorem periodic_initial_eq_one {r A B T : ℝ} {α β : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hr : 0 < r) (hA : 0 < A) (hB : 0 < B) (hα : Continuous α) (hβ : Continuous β)
    (hw : HasSeasons α β 0 T [(true, A), (false, B)]) (hz : IsPositiveSolution r α β z)
    (hT : Function.Periodic z T) : z 0 = (1, 1) := by
  apply (onePair_fixed_iff hr hA hB (hz 0).1 (hz 0).2.1).mp
  rw [← solution_end_eq_seasonMap hα hβ hz hw]
  simpa using hT 0

/-- On a time set `I`, a trajectory `z = (x,y)` solves the planar equations when its
derivatives within `I` are `x' = -r α(t) f(y)` and `y' = r β(t) g(x)` at every `t ∈ I`.
At the ends of a closed interval the derivatives are one-sided.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (3.3). -/
def IsPlanarSolutionOn (r : ℝ) (α β f g : ℝ → ℝ) (I : Set ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt (fun s => (z s).1) (-r * α t * f (z t).2) I t ∧
    HasDerivWithinAt (fun s => (z s).2) (r * β t * g (z t).1) I t

/-- The time-`T` map, at initial time zero, of `x' = -r α(t) f(y)`, `y' = r β(t) g(x)`.
For `T > 0`, the graph of the specified planar homeomorphism `P` must equal the graph of
initial and final pairs of solutions on `[0,T]`: `P(p) = q` if and only if such a solution
starts at `p` and ends at `q`. In particular, both existence and a unique endpoint are required.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Section 1 before (1.12),
and Section 3, (3.3). -/
def IsPoincareMap (r T : ℝ) (α β f g : ℝ → ℝ) (P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop :=
  0 < T ∧ ∀ p q, P p = q ↔ ∃ z, z 0 = p ∧ z T = q ∧ IsPlanarSolutionOn r α β f g (Icc 0 T) z

/-- **Logarithmic coordinates for positive trajectories.**

* `z` solves the Volterra equations for the real weights `α,β` and parameter `r`.
* Both coordinates of `z` are strictly positive at every real time.

The componentwise logarithms solve the planar system with both responses `s ↦ exp(s) - 1`.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (3.1)–(3.3). -/
theorem log_isPlanarSolution {r : ℝ} {α β : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsPositiveSolution r α β z) :
    IsPlanarSolutionOn r α β (fun s => exp s - 1) (fun s => exp s - 1) univ
      (fun t => (log (z t).1, log (z t).2)) := by
  intro t _
  simp only [hasDerivWithinAt_univ]
  obtain ⟨hu, hv, hd₁, hd₂⟩ := hz t
  constructor
  · convert hd₁.log hu.ne' using 1
    simp only [exp_log hv]
    field_simp
    ring
  · convert hd₂.log hv.ne' using 1
    simp only [exp_log hu]
    field_simp

private theorem stays_one {r a b : ℝ} {α β : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsPositiveSolution r α β z) (hp : z a = (1, 1))
    (h : EqOn α 0 (Icc a b) ∨ EqOn β 0 (Icc a b)) : ∀ t ∈ Icc a b, z t = (1, 1) := by
  have u₀ : (z a).1 = 1 := congrArg Prod.fst hp
  have v₀ : (z a).2 = 1 := congrArg Prod.snd hp
  rcases h with h | h
  · have hu := frozen (x := fun s => (z s).1) (a := a) (b := b) (fun t ht => by
      simpa [show α t = 0 from h ht] using (hz t).2.2.1)
    have hv := frozen (x := fun s => (z s).2) (a := a) (b := b) (fun t ht => by
      simpa [show (z t).1 = 1 from (hu t ht).trans u₀] using (hz t).2.2.2)
    exact fun t ht => Prod.ext ((hu t ht).trans u₀) ((hv t ht).trans v₀)
  · have hv := frozen (x := fun s => (z s).2) (a := a) (b := b) (fun t ht => by
      simpa [show β t = 0 from h ht] using (hz t).2.2.2)
    have hu := frozen (x := fun s => (z s).1) (a := a) (b := b) (fun t ht => by
      simpa [show (z t).2 = 1 from (hv t ht).trans v₀] using (hz t).2.2.1)
    exact fun t ht => Prod.ext ((hu t ht).trans u₀) ((hv t ht).trans v₀)

/-- **Uniqueness of the harmonic coexistence state.**

* `T > 0` and the interaction parameter `r` is positive.
* The weights `α,β` are continuous.
* One prey season of mass `A > 0` followed by one predator season of mass `B > 0` fills `[0,T]`.
* `z` is a positive `T`-periodic solution of the Volterra equations.

Then `z` is identically `(1,1)` on the entire real line.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.1. -/
theorem periodic_solution_eq_one {r A B T : ℝ} {α β : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hT : 0 < T) (hr : 0 < r) (hA : 0 < A) (hB : 0 < B) (hα : Continuous α)
    (hβ : Continuous β) (hw : HasSeasons α β 0 T [(true, A), (false, B)])
    (hz : IsPositiveSolution r α β z) (hper : Function.Periodic z T) :
    z = fun _ => (1, 1) := by
  have h₀ := periodic_initial_eq_one hr hA hB hα hβ hw hz hper
  obtain ⟨c, hc, _, h₁, d, _, _, h₂, hd⟩ := hw
  change d = T at hd
  subst d
  have hprey := stays_one hz h₀ (Or.inr h₁.1)
  have hpred := stays_one hz (hprey c ⟨hc.1.le, le_rfl⟩) (Or.inl h₂.1)
  funext t
  obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico₀ hT t
  rw [he]
  rcases le_total s c with h | h
  · exact hprey s ⟨hs.1, h⟩
  · exact hpred s ⟨h, hs.2.le⟩

/-- A seasonal weight pair has period `T > 0`, continuous nonnegative `T`-periodic weights,
and a Lebesgue-null intersection of their closed supports. Either weight may vanish identically.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (2.1) and Lemma 2.2(i). -/
def SeasonalWeights (T : ℝ) (α β : ℝ → ℝ) : Prop :=
  0 < T ∧ Continuous α ∧ Continuous β ∧ Function.Periodic α T ∧ Function.Periodic β T ∧
    (∀ t, 0 ≤ α t ∧ 0 ≤ β t) ∧ volume (tsupport α ∩ tsupport β) = 0

/-- A degenerate weight pair of period `T > 0` consists of two continuous, nonnegative,
`T`-periodic real weights with positive integrals over `[0,T]` whose closed supports have
intersection of Lebesgue measure zero.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Section 2, (2.1). -/
def DegenerateWeights (T : ℝ) (α β : ℝ → ℝ) : Prop :=
  SeasonalWeights T α β ∧ (0 < ∫ t in 0..T, α t) ∧ (0 < ∫ t in 0..T, β t)

/-- A trajectory has forcing order `n` at period `T > 0` if `n` is a positive integer,
`nT` is a period and `jT` is not a period for any positive integer `j < n`. This compares
only integer multiples of the forcing period, not arbitrary positive real periods.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Section 2.3, p. 27,
immediately before (2.28). -/
def HasForcingOrder {X : Type*} (z : ℝ → X) (T : ℝ) (n : ℕ) : Prop :=
  0 < T ∧ 0 < n ∧ Function.Periodic z (n * T) ∧
    ∀ j : ℕ, 0 < j → j < n → ¬ Function.Periodic z (j * T)

/-- For real `r` and period parameter `P`, the nontrivial periodic data consist of initial
pairs other than `(1,1)` of strictly positive solutions of the `r,α,β` Volterra equations
which repeat after `P` at every time. `P` is not asserted to be a least period.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Section 2, before (2.5). -/
def periodicData (r : ℝ) (α β : ℝ → ℝ) (P : ℝ) : Set (ℝ × ℝ) :=
  {p | p ≠ (1, 1) ∧ ∃ z, IsPositiveSolution r α β z ∧ Function.Periodic z P ∧ z 0 = p}

/-- Equal mass on the periodic cycle means that every interior season has mass `A` and
the first and last seasons each have mass `A` if of different types, or have combined
mass `A` if of the same type. For an empty list there is no mass constraint; for a
single season its mass must be `A`.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (2.24), (2.38), (2.39). -/
def HasCyclicMass (w : List (Bool × ℝ)) (A : ℝ) : Prop :=
  w = [] ∨ (∃ s : Bool, w = [(s, A)]) ∨
    ∃ (first : Bool × ℝ) (middle : List (Bool × ℝ)) (last : Bool × ℝ),
      w = first :: (middle ++ [last]) ∧ (∀ s ∈ middle, s.2 = A) ∧
        (if first.1 = last.1 then first.2 + last.2 = A else first.2 = A ∧ last.2 = A)

/-- A horseshoe for one specified planar homeomorphism `P` in `Q` on `L ≥ 2` symbols:
there are `L` pairwise disjoint, nonempty compact sets in `Q`. Each two-sided word `s` is
realized by a point `p ∈ Q` whose integer iterates `Pᵏ(p)` lie in the sets labeled `s(k)`.
For every positive integer `n` for which `s` is `n`-periodic, a realizing point can be
chosen with `Pⁿ(p) = p`. Negative iterates use the inverse of the same homeomorphism.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Definition 1.1. -/
def HasSymbolicDynamics (P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (L : ℕ) (Q : Set (ℝ × ℝ)) : Prop :=
  2 ≤ L ∧ ∃ H : Fin L → Set (ℝ × ℝ), (∀ i, (H i).Nonempty ∧ IsCompact (H i) ∧ H i ⊆ Q) ∧
    (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧ ∀ s : ℤ → Fin L,
    let realizes := fun p : ℝ × ℝ => ∀ k : ℤ, (P ^ k) p ∈ H (s k)
    (∃ p ∈ Q, realizes p) ∧ ∀ n : ℕ, 0 < n → Function.Periodic s (n : ℤ) →
      ∃ p ∈ Q, realizes p ∧ (P ^ n) p = p

end DegeneratePeriodicVolterra
