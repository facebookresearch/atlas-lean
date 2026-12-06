/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Delay differential equations with discrete delays: the method of steps

A delay differential equation with finitely many discrete delays `τ j ≥ 0` (`j : ι`) is

  `y'(t) = f(t, y(t), (y(t - τ j))_j)`,  `t ≥ 0`,

for a function `y` with values in a real Banach space `E` and a history `y = φ` on `[-r, 0]`,
where `r ≥ τ j` for every `j`. `IsDelaySolution f τ r φ y` says that `y` equals `φ` on `[-r, 0]`,
is continuous on `[-r, ∞)` and has the right derivative the equation gives at every `t ≥ 0`.
Delays may vanish, so the right-hand side may depend on the current state in any Lipschitz way.

`MathlibExt.Analysis.ODE.DelayInstability.IsSolution` is the notion for a retarded equation
`x'(t) = Λ(x_t)` written with history segments `x_t ∈ C([-τ, 0], E)`, for solutions continuous on
all of `ℝ` with a two-sided derivative at every `t ≥ 0`; it serves linearized instability, while
the notion here serves existence and uniqueness for given histories.

## Main results

* `IsDelaySolution.eqOn`: for a finite `ι`, `r ≥ 0` and `0 ≤ τ j ≤ r`, if `f(t, ·, ·)` is
  `K`-Lipschitz on `E × (ι → E)` for every `t`, two solutions with the same history agree on
  `[-r, ∞)`.
* `exists_isDelaySolution`: under the same hypotheses, if moreover `f` is continuous and `E` is
  complete, every history continuous on `[-r, 0]` has a solution, continuous on `ℝ`.
* `exists_step`: for a finite `ι`, some `h > 0` is at most every positive `τ j`; the steps of
  the method of steps have this length.
* `nonneg_of_hasDerivWithinAt_eq_mul_add`: a real function `u`, continuous on `[t₀, t₁]` with
  right derivative `c(s) u(s) + A(s)` at every `s ∈ [t₀, t₁)`, where `c` is continuous and
  `A(s) ≥ 0`, and with `u(t₀) ≥ 0`, is nonnegative on `[t₀, t₁]`; this gives the sign of solutions
  on each step.
* `exists_mul_exp_le_of_add_period`: for `h > 0`, a function `p` continuous and positive on
  `[0, ∞)` with `p(s + h) = e^{γ h} p(s)` for every `s ≥ 0` lies between two positive multiples of
  `e^{γ t}` on `[0, ∞)`.
* `add_one_eq_mul_exp_of_add_period`: for `h > 0` and `τ ≥ 0`, if `p` is continuous and nowhere
  zero on `[0, ∞)`, satisfies `p(s + h) = e^{γ h} p(s)` for every `s ≥ 0`, and has right derivative
  `-p(t) + K p(t - τ)` at every `t ≥ τ`, then `γ + 1 = K e^{-γ τ}`.

## Implementation notes

The method of steps. Let `h > 0` be at most every positive delay (`exists_step`). On
`[n h, (n + 1) h]` the arguments `t - τ j` with `τ j > 0` lie in `[-r, n h]`, where the solution
is already known, so the equation is an ordinary differential equation `z' = g(t, z)` whose
right-hand side is `K`-Lipschitz in `z` (`frozenField`). Mathlib's uniqueness theorem for such
equations (`ODE_solution_unique_of_mem_Icc_right`) gives uniqueness step by step, and the global
existence theorem for globally Lipschitz equations
(`MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`) continues a
solution from `n h` to `(n + 1) h`.

## References

* Y. Kuang, *Delay Differential Equations with Applications in Population Dynamics*, Mathematics
  in Science and Engineering 191, Academic Press (1993), Chapter 2 (basic theory of delay
  differential equations).
* J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*,
  arXiv:2102.03823 (2021), Section II.A, proof of Proposition 1 (the step method for a system with
  two discrete delays).
-/

@[expose] public section

open Set Filter Function
open scoped Topology NNReal

namespace MathlibExt.Analysis.ODE.DiscreteDelay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- **Solution of a delay differential equation with discrete delays.** For a right-hand side
`f : ℝ → E → (ι → E) → E`, delays `τ : ι → ℝ`, a history length `r` and a history `φ : ℝ → E`,
`IsDelaySolution f τ r φ y` says that `y : ℝ → E` solves `y'(t) = f(t, y(t), (y(t - τ j))_j)` with
history `φ`: `y = φ` on `[-r, 0]`, `y` is continuous on `[-r, ∞)`, and at every `t ≥ 0` the right
derivative of `y` is `f(t, y(t), (y(t - τ j))_j)`. The intended setting is `0 ≤ τ j ≤ r` for every
`j`; the values of `y` before `-r` are not constrained.

Source: the standard notion of solution of a delay differential equation with a given history,
as in Y. Kuang, *Delay Differential Equations with Applications in Population Dynamics*,
Mathematics in Science and Engineering 191, Academic Press (1993), Chapter 2; J. Miękisz and
M. Bodnar, arXiv:2102.03823 (2021), Section II.A, Proposition 1, use it for a system with two
discrete delays and cite this book for its theory. -/
structure IsDelaySolution (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ) (r : ℝ) (φ y : ℝ → E) :
    Prop where
  /-- The solution equals the history on `[-r, 0]`. -/
  eqOn_history : EqOn y φ (Icc (-r) 0)
  /-- The solution is continuous on `[-r, ∞)`. -/
  continuousOn : ContinuousOn y (Ici (-r))
  /-- At every `t ≥ 0` the right derivative is given by the equation. -/
  hasDerivWithinAt : ∀ t, 0 ≤ t → HasDerivWithinAt y (f t (y t) fun j => y (t - τ j)) (Ici t) t

/-! ### Steps -/

/-- **Step length for the method of steps.** For a finite type `ι` and real numbers `τ j`
(`j : ι`), there is `h > 0` with `τ j ≤ 0` or `h ≤ τ j` for every `j`: a positive length at most
every positive `τ j`.

Source: derived here; it gives the steps of the method of steps of J. Miękisz and M. Bodnar,
arXiv:2102.03823 (2021), Section II.A, proof of Proposition 1. -/
theorem exists_step [Finite ι] (τ : ι → ℝ) : ∃ h > 0, ∀ j, τ j ≤ 0 ∨ h ≤ τ j := by
  classical
  have := Fintype.ofFinite ι
  by_cases hS : (Finset.univ.filter fun j => 0 < τ j).Nonempty
  · obtain ⟨j₀, hj₀, hmin⟩ := (Finset.univ.filter fun j => 0 < τ j).exists_min_image τ hS
    refine ⟨τ j₀, (Finset.mem_filter.1 hj₀).2, fun j => ?_⟩
    by_cases hj : 0 < τ j
    · exact Or.inr (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
    · exact Or.inl (not_lt.1 hj)
  · refine ⟨1, one_pos, fun j => Or.inl ?_⟩
    by_contra hj
    exact hS ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_not_ge hj⟩⟩

/-- On a step, the right-hand side with the values of positive delay read off `Y`. -/
private noncomputable def frozenField (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ) (Y : ℝ → E) :
    ℝ → E → E :=
  fun t z => f t z fun j => if τ j = 0 then z else Y (t - τ j)

omit [NormedSpace ℝ E] in
private theorem lipschitzWith_frozenField [Fintype ι] {f : ℝ → E → (ι → E) → E} {K : ℝ≥0}
    (hf : ∀ t, LipschitzWith K fun q : E × (ι → E) => f t q.1 q.2) (τ : ι → ℝ) (Y : ℝ → E)
    (t : ℝ) : LipschitzWith K (frozenField f τ Y t) := by
  have hw : LipschitzWith 1 fun z : E => (z, fun j => if τ j = 0 then z else Y (t - τ j)) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    refine max_le le_rfl ((dist_pi_le_iff dist_nonneg).2 fun j => ?_)
    dsimp only
    split_ifs
    · exact le_rfl
    · simp
  have h := (hf t).comp hw
  rw [mul_one] at h
  exact h

omit [NormedSpace ℝ E] in
private theorem continuous_frozenField {f : ℝ → E → (ι → E) → E}
    (hf : Continuous fun q : ℝ × E × (ι → E) => f q.1 q.2.1 q.2.2) (τ : ι → ℝ) {Y : ℝ → E}
    (hY : Continuous Y) : Continuous (uncurry (frozenField f τ Y)) := by
  have hw : Continuous fun p : ℝ × E =>
      (p.1, p.2, fun j => if τ j = 0 then p.2 else Y (p.1 - τ j)) := by
    refine continuous_fst.prodMk (continuous_snd.prodMk (continuous_pi fun j => ?_))
    split_ifs
    · exact continuous_snd
    · exact hY.comp (continuous_fst.sub continuous_const)
  exact hf.comp hw

open scoped Classical in
/-- The solution of `z' = g(t, z)` with `z(t₀) = x₀` on the whole line, when there is one. -/
private noncomputable def odeSolution (g : ℝ → E → E) (t₀ : ℝ) (x₀ : E) : ℝ → E :=
  if h : ∃ z : ℝ → E, z t₀ = x₀ ∧ ∀ t, HasDerivAt z (g t (z t)) t then h.choose else fun _ => x₀

private theorem odeSolution_spec [CompleteSpace E] {g : ℝ → E → E} {K : ℝ≥0}
    (hc : Continuous (uncurry g)) (hl : ∀ t, LipschitzWith K (g t)) (t₀ : ℝ) (x₀ : E) :
    odeSolution g t₀ x₀ t₀ = x₀ ∧
      ∀ t, HasDerivAt (odeSolution g t₀ x₀) (g t (odeSolution g t₀ x₀ t)) t := by
  have h := (MaximalSolutionWanted.ode_global_exists_of_global_lipschitz g t₀ x₀ K hc hl).exists
  have he : odeSolution g t₀ x₀ = h.choose := by simp [odeSolution, h]
  rw [he]
  exact h.choose_spec

/-- One step: keep `Y` on `(-∞, a]` and continue it by the frozen equation on `(a, ∞)`. -/
private noncomputable def stepMap (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ) (a : ℝ) (Y : ℝ → E) :
    ℝ → E := fun t =>
  if t ≤ a then Y t else odeSolution (frozenField f τ Y) a (Y a) t

/-- The method of steps started at `ψ`, with steps of length `h`. -/
private noncomputable def stepIter (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ) (h : ℝ) (ψ : ℝ → E) :
    ℕ → ℝ → E
  | 0 => ψ
  | n + 1 => stepMap f τ (n * h) (stepIter f τ h ψ n)

/-- The history extended to the whole line, constant outside `[-r, 0]`. -/
private noncomputable def historyExt (r : ℝ) (φ : ℝ → E) : ℝ → E := fun t =>
  φ (max (-r) (min t 0))

/-- The solution built by the method of steps. -/
private noncomputable def stepSolution (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ) (h r : ℝ)
    (φ : ℝ → E) : ℝ → E := fun t =>
  stepIter f τ h (historyExt r φ) ⌈t / h⌉₊ t

private theorem stepIter_succ_of_le {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ} {h : ℝ}
    {ψ : ℝ → E} {n : ℕ} {s : ℝ} (hs : s ≤ n * h) :
    stepIter f τ h ψ (n + 1) s = stepIter f τ h ψ n s := by
  simp [stepIter, stepMap, hs]

private theorem stepIter_of_le {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ} {h : ℝ} (hh : 0 ≤ h)
    {ψ : ℝ → E} {n m : ℕ} (hnm : n ≤ m) {s : ℝ} (hs : s ≤ n * h) :
    stepIter f τ h ψ m s = stepIter f τ h ψ n s := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hmn : (n : ℝ) * h ≤ m * h := by gcongr
    rw [stepIter_succ_of_le (hs.trans hmn), ih]

private theorem stepIter_succ_of_ge [CompleteSpace E] [Fintype ι] {f : ℝ → E → (ι → E) → E}
    {τ : ι → ℝ} {K : ℝ≥0} (hf : Continuous fun q : ℝ × E × (ι → E) => f q.1 q.2.1 q.2.2)
    (hfl : ∀ t, LipschitzWith K fun q : E × (ι → E) => f t q.1 q.2) {h : ℝ} {ψ : ℝ → E} {n : ℕ}
    (hY : Continuous (stepIter f τ h ψ n)) {s : ℝ} (hs : n * h ≤ s) :
    stepIter f τ h ψ (n + 1) s = odeSolution (frozenField f τ (stepIter f τ h ψ n)) (n * h)
      (stepIter f τ h ψ n (n * h)) s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [stepIter_succ_of_le le_rfl,
      (odeSolution_spec (continuous_frozenField hf τ hY) (lipschitzWith_frozenField hfl τ _ ) _
        _).1]
  · simp [stepIter, stepMap, not_le.2 hs]

private theorem continuous_stepIter [CompleteSpace E] [Fintype ι] {f : ℝ → E → (ι → E) → E}
    {τ : ι → ℝ} {K : ℝ≥0} (hf : Continuous fun q : ℝ × E × (ι → E) => f q.1 q.2.1 q.2.2)
    (hfl : ∀ t, LipschitzWith K fun q : E × (ι → E) => f t q.1 q.2) {h : ℝ} {ψ : ℝ → E}
    (hψ : Continuous ψ) (n : ℕ) : Continuous (stepIter f τ h ψ n) := by
  induction n with
  | zero => exact hψ
  | succ n ih =>
    have hz := odeSolution_spec (continuous_frozenField hf τ ih) (lipschitzWith_frozenField hfl τ
      (stepIter f τ h ψ n)) (n * h) (stepIter f τ h ψ n (n * h))
    have hzc : Continuous (odeSolution (frozenField f τ (stepIter f τ h ψ n)) (n * h)
        (stepIter f τ h ψ n (n * h))) :=
      continuous_iff_continuousAt.2 fun t => (hz.2 t).continuousAt
    refine Continuous.if_le ih hzc continuous_id continuous_const fun t ht => ?_
    rw [ht, hz.1]

omit [NormedSpace ℝ E] in
private theorem continuous_historyExt {r : ℝ} (hr : 0 ≤ r) {φ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (-r) 0)) : Continuous (historyExt r φ) :=
  hφ.comp_continuous (by fun_prop) fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem historyExt_eqOn {r : ℝ} {φ : ℝ → E} : EqOn (historyExt r φ) φ (Icc (-r) 0) := by
  intro t ht
  simp [historyExt, min_eq_left ht.2, max_eq_right ht.1]

private theorem stepSolution_eq {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ} {h r : ℝ} (hh : 0 < h)
    {φ : ℝ → E} {n : ℕ} {s : ℝ} (hs : s ≤ n * h) :
    stepSolution f τ h r φ s = stepIter f τ h (historyExt r φ) n s := by
  have hk : s ≤ (⌈s / h⌉₊ : ℝ) * h := by
    rw [← div_le_iff₀ hh]
    exact Nat.le_ceil _
  simp only [stepSolution]
  rw [← stepIter_of_le hh.le (le_max_left _ n) hk, stepIter_of_le hh.le (le_max_right _ n) hs]

private theorem continuous_stepSolution [CompleteSpace E] [Fintype ι]
    {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ} {K : ℝ≥0}
    (hf : Continuous fun q : ℝ × E × (ι → E) => f q.1 q.2.1 q.2.2)
    (hfl : ∀ t, LipschitzWith K fun q : E × (ι → E) => f t q.1 q.2) {h r : ℝ} (hh : 0 < h)
    (hr : 0 ≤ r) {φ : ℝ → E} (hφ : ContinuousOn φ (Icc (-r) 0)) :
    Continuous (stepSolution f τ h r φ) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (t / h)
  rw [div_lt_iff₀ hh] at hn
  refine ContinuousAt.congr
    (continuous_stepIter (τ := τ) (h := h) hf hfl (continuous_historyExt hr hφ) n).continuousAt ?_
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact (stepSolution_eq hh (le_of_lt hs)).symm

/-! ### Well-posedness -/

/-- **Uniqueness for delay differential equations with discrete delays.** Let `E` be a real
normed space, `ι` a finite type, `r ≥ 0` and `τ : ι → ℝ` delays with `0 ≤ τ j ≤ r`, and let
`f : ℝ → E → (ι → E) → E` be such that `(z, w) ↦ f(t, z, w)` is `K`-Lipschitz on `E × (ι → E)`
(with the supremum distance) for every `t`. Then two solutions of
`y'(t) = f(t, y(t), (y(t - τ j))_j)` with the same history `φ` on `[-r, 0]` agree on `[-r, ∞)`.

Source: derived here by the method of steps, as in J. Miękisz and M. Bodnar, arXiv:2102.03823
(2021), Section II.A, proof of Proposition 1. -/
theorem IsDelaySolution.eqOn [Fintype ι] {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ} {r : ℝ}
    {K : ℝ≥0} (hr : 0 ≤ r) (hτ : ∀ j, 0 ≤ τ j ∧ τ j ≤ r)
    (hfl : ∀ t, LipschitzWith K fun q : E × (ι → E) => f t q.1 q.2) {φ y₁ y₂ : ℝ → E}
    (h₁ : IsDelaySolution f τ r φ y₁) (h₂ : IsDelaySolution f τ r φ y₂) :
    EqOn y₁ y₂ (Ici (-r)) := by
  obtain ⟨h, hh, hτh⟩ := exists_step τ
  have key : ∀ n : ℕ, EqOn y₁ y₂ (Icc (-r) (n * h)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [Nat.cast_zero, zero_mul] at ht
      rw [h₁.eqOn_history ht, h₂.eqOn_history ht]
    | succ n ih =>
      have hnh : (0 : ℝ) ≤ n * h := by positivity
      have hstep : EqOn y₁ y₂ (Icc (n * h) ((n + 1 : ℕ) * h)) := by
        have hsub : Icc (n * h) ((n + 1 : ℕ) * h) ⊆ Ici (-r) := fun s hs =>
          mem_Ici.2 (by linarith [hs.1])
        refine ODE_solution_unique_of_mem_Icc_right (v := frozenField f τ y₁)
          (s := fun _ => univ) (K := K)
          (fun t _ => (lipschitzWith_frozenField hfl τ y₁ t).lipschitzOnWith)
          (h₁.continuousOn.mono hsub) (fun t ht => ?_) (fun _ _ => mem_univ _)
          (h₂.continuousOn.mono hsub) (fun t ht => ?_) (fun _ _ => mem_univ _)
          (ih ⟨by linarith, le_rfl⟩)
        · have ht0 : 0 ≤ t := hnh.trans ht.1
          convert h₁.hasDerivWithinAt t ht0 using 2
          simp only [frozenField]
          congr 1
          funext j
          split_ifs with hj
          · rw [hj, sub_zero]
          · rfl
        · have ht0 : 0 ≤ t := hnh.trans ht.1
          convert h₂.hasDerivWithinAt t ht0 using 2
          simp only [frozenField]
          congr 1
          funext j
          split_ifs with hj
          · rw [hj, sub_zero]
          · have hhj : h ≤ τ j := (hτh j).resolve_left fun h' => hj (le_antisymm h' (hτ j).1)
            have ht1 : t < (n + 1 : ℕ) * h := ht.2
            push_cast at ht1
            exact ih ⟨by linarith [(hτ j).2], by linarith⟩
      intro t ht
      by_cases htn : t ≤ n * h
      · exact ih ⟨ht.1, htn⟩
      · exact hstep ⟨le_of_not_ge htn, ht.2⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / h)
  exact key n ⟨ht, by rwa [div_le_iff₀ hh] at hn⟩

/-- **Global existence for delay differential equations with discrete delays.** Let `E` be a
real Banach space, `ι` a finite type, `r ≥ 0` and `τ : ι → ℝ` delays with `0 ≤ τ j ≤ r`, and let
`f : ℝ → E → (ι → E) → E` be continuous (jointly in all its arguments) and such that
`(z, w) ↦ f(t, z, w)` is `K`-Lipschitz on `E × (ι → E)` (with the supremum distance) for every
`t`. Then for every history `φ` continuous on `[-r, 0]` there is a solution of
`y'(t) = f(t, y(t), (y(t - τ j))_j)` with history `φ`, defined and continuous on all of `ℝ`.

Source: derived here by the method of steps, as in J. Miękisz and M. Bodnar, arXiv:2102.03823
(2021), Section II.A, proof of Proposition 1. -/
theorem exists_isDelaySolution [CompleteSpace E] [Fintype ι] {f : ℝ → E → (ι → E) → E}
    {τ : ι → ℝ} {r : ℝ} {K : ℝ≥0} (hr : 0 ≤ r) (hτ : ∀ j, 0 ≤ τ j ∧ τ j ≤ r)
    (hf : Continuous fun q : ℝ × E × (ι → E) => f q.1 q.2.1 q.2.2)
    (hfl : ∀ t, LipschitzWith K fun q : E × (ι → E) => f t q.1 q.2) {φ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (-r) 0)) : ∃ y, Continuous y ∧ IsDelaySolution f τ r φ y := by
  obtain ⟨h, hh, hτh⟩ := exists_step τ
  set ψ := historyExt r φ
  have hcont : ∀ n, Continuous (stepIter f τ h ψ n) :=
    continuous_stepIter hf hfl (continuous_historyExt hr hφ)
  have hy := continuous_stepSolution (τ := τ) hf hfl hh hr hφ
  refine ⟨stepSolution f τ h r φ, hy, ⟨fun t ht => ?_, hy.continuousOn, fun t ht => ?_⟩⟩
  · rw [stepSolution_eq hh (n := 0) (by simpa using ht.2)]
    exact historyExt_eqOn ht
  · set n := ⌊t / h⌋₊
    have hn1 : n * h ≤ t := by
      have := Nat.floor_le (div_nonneg ht hh.le)
      rwa [le_div_iff₀ hh] at this
    have hn2 : t < (n + 1 : ℕ) * h := by
      have := Nat.lt_floor_add_one (t / h)
      rw [div_lt_iff₀ hh] at this
      push_cast
      exact this
    set Y := stepIter f τ h ψ n
    have hz := odeSolution_spec (continuous_frozenField hf τ (hcont n))
      (lipschitzWith_frozenField hfl τ Y) (n * h) (Y (n * h))
    set z := odeSolution (frozenField f τ Y) (n * h) (Y (n * h))
    have heq : stepSolution f τ h r φ =ᶠ[𝓝[≥] t] z := by
      filter_upwards [Ico_mem_nhdsGE hn2] with s hs
      rw [stepSolution_eq hh hs.2.le]
      exact stepIter_succ_of_ge hf hfl (hcont n) (hn1.trans hs.1)
    have hval : stepSolution f τ h r φ t = z t := heq.eq_of_nhdsWithin (mem_Ici.2 le_rfl)
    have hd := ((hz.2 t).hasDerivWithinAt (s := Ici t)).congr_of_eventuallyEq heq hval
    convert hd using 1
    simp only [frozenField]
    rw [← hval]
    congr 1
    funext j
    split_ifs with hj
    · rw [hj, sub_zero]
    · have hhj : h ≤ τ j := (hτh j).resolve_left fun h' => hj (le_antisymm h' (hτ j).1)
      have hn2' : t < n * h + h := by push_cast at hn2; linarith
      exact stepSolution_eq hh (by linarith)

/-! ### Sign of solutions on a step -/

/-- **Nonnegativity for `u' = c u + A` with `A ≥ 0`.** Let `c : ℝ → ℝ` be continuous, let `u` be
continuous on `[t₀, t₁]` with right derivative `c(s) u(s) + A(s)` at every `s ∈ [t₀, t₁)`, where
`A(s) ≥ 0`, and let `u(t₀) ≥ 0`. Then `u ≥ 0` on `[t₀, t₁]`.

Source: derived here (the integrating factor `exp (-∫_{t₀}^s c)` makes `u` times it
nondecreasing). -/
theorem nonneg_of_hasDerivWithinAt_eq_mul_add {u c A : ℝ → ℝ} {t₀ t₁ : ℝ} (hc : Continuous c)
    (hu : ContinuousOn u (Icc t₀ t₁))
    (hd : ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt u (c s * u s + A s) (Ici s) s)
    (hA : ∀ s ∈ Ico t₀ t₁, 0 ≤ A s) (h0 : 0 ≤ u t₀) : ∀ s ∈ Icc t₀ t₁, 0 ≤ u s := by
  set C : ℝ → ℝ := fun s => ∫ v in t₀..s, c v with hC
  have hCd : ∀ s, HasDerivAt C (c s) s := fun s => (hc.integral_hasStrictDerivAt t₀ s).hasDerivAt
  set g : ℝ → ℝ := fun s => u s * Real.exp (-C s) with hg
  have hgc : ContinuousOn g (Icc t₀ t₁) :=
    hu.mul (continuous_iff_continuousAt.2 fun s => (hCd s).neg.exp.continuousAt).continuousOn
  have hgd : ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt g (A s * Real.exp (-C s)) (Ici s) s := by
    intro s hs
    convert (hd s hs).mul (hCd s).neg.exp.hasDerivWithinAt using 1
    simp only [Pi.neg_apply]
    ring
  have hmono := image_le_of_deriv_right_le_deriv_boundary (f := fun _ => g t₀) (f' := fun _ => 0)
    (B := g) (B' := fun s => A s * Real.exp (-C s)) continuousOn_const
    (fun s _ => hasDerivWithinAt_const _ _ _) le_rfl hgc hgd
    (fun s hs => mul_nonneg (hA s hs) (Real.exp_pos _).le)
  intro s hs
  have h1 : g t₀ ≤ g s := hmono hs
  have h2 : g t₀ = u t₀ := by simp [hg, hC]
  have h3 : 0 ≤ u s * Real.exp (-C s) := by rw [← hg] at *; linarith
  exact nonneg_of_mul_nonneg_left h3 (Real.exp_pos _)

/-! ### Quasi-periodic solutions of the scalar linear equation -/

/-- **Exponential bounds for a quasi-periodic function.** Let `h > 0`, let `γ` be real and let `p`
be continuous and positive on `[0, ∞)` with `p(s + h) = e^{γ h} p(s)` for every `s ≥ 0`. Then
there are `m > 0` and `M` with `m e^{γ t} ≤ p(t) ≤ M e^{γ t}` for every `t ≥ 0`.

Source: derived here (`e^{-γ t} p(t)` is `h`-periodic, so it takes its values on `[0, h]`). -/
theorem exists_mul_exp_le_of_add_period {p : ℝ → ℝ} {h γ : ℝ} (hh : 0 < h)
    (hp : ContinuousOn p (Ici 0)) (hpos : ∀ s, 0 ≤ s → 0 < p s)
    (hper : ∀ s, 0 ≤ s → p (s + h) = Real.exp (γ * h) * p s) :
    ∃ m M, 0 < m ∧ ∀ t, 0 ≤ t → m * Real.exp (γ * t) ≤ p t ∧ p t ≤ M * Real.exp (γ * t) := by
  set q : ℝ → ℝ := fun s => p s * Real.exp (-(γ * s)) with hq
  have hqc : ContinuousOn q (Icc 0 h) :=
    (hp.mono Icc_subset_Ici_self).mul (by fun_prop)
  have hqper : ∀ s, 0 ≤ s → q (s + h) = q s := by
    intro s hs
    simp only [hq, hper s hs]
    rw [mul_comm (Real.exp (γ * h)) (p s), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hqn : ∀ n : ℕ, ∀ s, 0 ≤ s → q (s + n * h) = q s := by
    intro n
    induction n with
    | zero => intro s _; simp
    | succ n ih =>
      intro s hs
      have : s + ((n + 1 : ℕ) : ℝ) * h = (s + n * h) + h := by push_cast; ring
      rw [this, hqper _ (by positivity), ih s hs]
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hh.le) hqc
  obtain ⟨s₁, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hh.le) hqc
  refine ⟨q s₀, q s₁, mul_pos (hpos s₀ hs₀.1) (Real.exp_pos _), fun t ht => ?_⟩
  set n := ⌊t / h⌋₊
  have hn1 : n * h ≤ t := by
    have := Nat.floor_le (div_nonneg ht hh.le)
    rwa [le_div_iff₀ hh] at this
  have hn2 : t < n * h + h := by
    have := Nat.lt_floor_add_one (t / h)
    rw [div_lt_iff₀ hh] at this
    linarith
  have hρ : t - n * h ∈ Icc 0 h := ⟨by linarith, by linarith⟩
  have hqt : q t = q (t - n * h) := by
    rw [← hqn n (t - n * h) hρ.1, sub_add_cancel]
  have hpt : p t = q t * Real.exp (γ * t) := by
    simp only [hq]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h1 : q s₀ ≤ q t := hqt ▸ hmin hρ
  have h2 : q t ≤ q s₁ := hqt ▸ hmax hρ
  have hE := Real.exp_pos (γ * t)
  rw [hpt]
  exact ⟨mul_le_mul_of_nonneg_right h1 hE.le, mul_le_mul_of_nonneg_right h2 hE.le⟩

/-- **Exponent of a quasi-periodic solution of `p'(t) = -p(t) + K p(t - τ)`.** Let `h > 0` and
`τ ≥ 0`, and let `p` be continuous and nowhere zero on `[0, ∞)`, with `p(s + h) = e^{γ h} p(s)`
for every `s ≥ 0` and right derivative `-p(t) + K p(t - τ)` at every `t ≥ τ`. Then
`γ + 1 = K e^{-γ τ}`: `γ` is a real root of the characteristic equation of
`p'(t) = -p(t) + K p(t - τ)`.

Source: derived here (with `q(t) = e^{-γ t} p(t)`, which is `h`-periodic, the function
`q(t) + K e^{-γ τ} ∫_{t-τ}^t q` is `h`-periodic with derivative `(K e^{-γ τ} - 1 - γ) q(t)`, and
`∫_τ^{τ+h} q ≠ 0`). -/
theorem add_one_eq_mul_exp_of_add_period {p : ℝ → ℝ} {h γ K τ : ℝ} (hh : 0 < h) (hτ : 0 ≤ τ)
    (hp : ContinuousOn p (Ici 0)) (hne : ∀ s, 0 ≤ s → p s ≠ 0)
    (hper : ∀ s, 0 ≤ s → p (s + h) = Real.exp (γ * h) * p s)
    (hd : ∀ t, τ ≤ t → HasDerivWithinAt p (-p t + K * p (t - τ)) (Ici t) t) :
    γ + 1 = K * Real.exp (-(γ * τ)) := by
  -- `q = e^{-γ t} p`, extended to the left by its value at `0`.
  set q : ℝ → ℝ := fun s => p (max s 0) * Real.exp (-(γ * max s 0)) with hq
  have hqc : Continuous q := by
    have hm : Continuous fun s : ℝ => max s 0 := by fun_prop
    exact (hp.comp_continuous hm fun s => le_max_right s 0).mul (by fun_prop)
  have hq0 : ∀ s, 0 ≤ s → q s = p s * Real.exp (-(γ * s)) := by
    intro s hs; simp [hq, max_eq_left hs]
  have hqper : ∀ s, 0 ≤ s → q (s + h) = q s := by
    intro s hs
    rw [hq0 _ (by linarith), hq0 s hs, hper s hs, mul_comm (Real.exp (γ * h)) (p s), mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  have hqne : ∀ s, 0 ≤ s → q s ≠ 0 := fun s hs => by
    rw [hq0 s hs]; exact mul_ne_zero (hne s hs) (Real.exp_pos _).ne'
  set μ := K * Real.exp (-(γ * τ)) with hμ
  -- The derivative of `q` for `t ≥ τ`.
  have hqd : ∀ t, τ ≤ t →
      HasDerivWithinAt q (-(1 + γ) * q t + μ * q (t - τ)) (Ici t) t := by
    intro t ht
    have ht0 : 0 ≤ t := hτ.trans ht
    have hE : HasDerivAt (fun s => Real.exp (-(γ * s))) (Real.exp (-(γ * t)) * -(γ * 1)) t :=
      ((hasDerivAt_id t).const_mul γ).neg.exp
    have hprod := (hd t ht).mul hE.hasDerivWithinAt
    refine hprod.congr_of_mem (fun s hs => hq0 s (ht0.trans hs)) (mem_Ici.2 le_rfl) |>.congr_deriv
      ?_
    rw [hq0 t ht0, hq0 (t - τ) (by linarith), hμ]
    have : Real.exp (-(γ * t)) = Real.exp (-(γ * (t - τ))) * Real.exp (-(γ * τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    ring
  -- The antiderivative `G` of `q` and the function `V`.
  set G : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, q s with hG
  have hGd : ∀ u, HasDerivAt G (q u) u := fun u => (hqc.integral_hasStrictDerivAt 0 u).hasDerivAt
  set V : ℝ → ℝ := fun t => q t + μ * (G t - G (t - τ)) with hV
  have hVd : ∀ t, τ ≤ t → HasDerivWithinAt V ((μ - 1 - γ) * q t) (Ici t) t := by
    intro t ht
    have h1 := (hGd t).sub ((hGd (t - τ)).comp t ((hasDerivAt_id t).sub_const τ))
    have h2 := (hqd t ht).add ((h1.const_mul μ).hasDerivWithinAt)
    convert h2 using 1
    · funext s
      simp [hV]
    · ring
  have hVc : Continuous V := by
    have hGc : Continuous G := continuous_iff_continuousAt.2 fun u => (hGd u).continuousAt
    exact hqc.add (continuous_const.mul (hGc.sub (hGc.comp (continuous_sub_right τ))))
  -- `V` is `h`-periodic from `τ` on.
  have hVper : V (τ + h) = V τ := by
    have hint : G (τ + h) - G (τ + h - τ) = G τ - G (τ - τ) := by
      simp only [hG, add_sub_cancel_left, sub_self, intervalIntegral.integral_same, sub_zero]
      rw [intervalIntegral.integral_interval_sub_left (hqc.intervalIntegrable _ _)
        (hqc.intervalIntegrable _ _)]
      have hshift := intervalIntegral.integral_comp_add_right q h (a := 0) (b := τ)
      rw [zero_add] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hτ] at hs
      exact hqper s hs.1
    simp only [hV]
    rw [hqper τ hτ, hint]
  -- The fundamental theorem of calculus on `[τ, τ + h]`.
  have hftc : ∫ s in τ..τ + h, (μ - 1 - γ) * q s = V (τ + h) - V τ :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by linarith) hVc.continuousOn
      (fun t ht => (hVd t ht.1.le).mono Ioi_subset_Ici_self)
      ((continuous_const.mul hqc).intervalIntegrable _ _)
  rw [hVper, sub_self, intervalIntegral.integral_const_mul] at hftc
  -- `∫_τ^{τ+h} q ≠ 0`, as `q` has a constant sign on `[τ, τ + h]`.
  have hsign : ∀ s ∈ Icc τ (τ + h), 0 < q τ * q s := by
    intro s hs
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn q (Icc τ s) := hqc.continuousOn
    rcases lt_or_gt_of_ne (hqne τ hτ) with hτneg | hτpos
    · have hs0 : 0 ≤ q s := by
        by_contra h'; push Not at h'; nlinarith
      obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hs.1 hcont ⟨hτneg.le, hs0⟩
      exact hqne u (hτ.trans hu.1) hu0
    · have hs0 : q s ≤ 0 := by
        by_contra h'; push Not at h'; nlinarith
      obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs.1 hcont ⟨hs0, hτpos.le⟩
      exact hqne u (hτ.trans hu.1) hu0
  have hI : 0 < q τ * ∫ s in τ..τ + h, q s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_const.mul hqc).intervalIntegrable _ _)
      (fun s hs => hsign s ⟨hs.1.le, hs.2.le⟩) (by linarith)
  have hne' : (∫ s in τ..τ + h, q s) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hI; exact lt_irrefl _ hI
  have := (mul_eq_zero.1 hftc).resolve_right hne'
  linarith

end MathlibExt.Analysis.ODE.DiscreteDelay
