/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorField
public import CSLibExt.MachineLearning.Hedge
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.MeanValue
public import MathlibExt.Analysis.ODE.InvariantSetConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Domains.Biology.Dynamics.ReplicatorStability
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The normalized exponential (Hedge) step and the replicator equation

For a population state `p` on `n` strategies and a fitness function `f`, the *exponential
fitness step* with step `η` freezes the fitness `g = f p` and applies the Hedge update with
losses `-g`, then renormalizes:

  `expStep f η p i = p_i exp (η g_i) / ∑ j, p_j exp (η g_j)`.

It is defined through `Cslib.MachineLearning.Hedge.update` and `Cslib.MachineLearning.Hedge.total`.

## Main results

Throughout, the simplex is the set of `p : Fin n → ℝ` with `0 ≤ p i` for all `i` and
`∑ i, p i = 1`, and `field` is `Domains.Biology.Dynamics.ReplicatorField.field`.

* `expStep_mem_simplex`, `expStep_eq_zero_iff`, `expStep_pos_iff`: for `p` in the simplex and
  every real `η`, `expStep f η p` lies in the simplex, and `expStep f η p i = 0` iff `p i = 0`,
  so every face and its relative interior are invariant.
* `hasDerivAt_expStep`: for `p` in the simplex, `η ↦ expStep f η p i` has derivative
  `field f p i = p_i (f_i(p) - ∑ j, p_j f_j(p))` at `η = 0`; `hasDerivAt_expStep_mul`: with
  `η = c h`, the derivative in `h` at `h = 0` is `c * field f p i`.
* `hasDerivAt_expStep_of_isSolution`: if `x` solves the replicator equation and `x t` lies in the
  simplex for some `t ≥ 0`, the step from `x t` has derivative `deriv (fun s => x s i) t` at
  `η = 0`.
* `expStep_add_of_const`, `isSolution_expStep_of_const`: if `f q = g` for every state `q`, then for
  `p` in the simplex the steps compose additively in `η` and `t ↦ expStep f t p` solves the
  replicator equation.
* `norm_expStep_sub_sub_smul_field_le`: for `p` in the simplex with `|f p i| ≤ G` for all `i`, and
  `0 ≤ h` with `h G ≤ 1`, `‖expStep f h p - p - h • field f p‖ ≤ 18 G² h²`.
* `expStep_finiteHorizon_error_le_of_bounded`: let `f` be continuous and `x` solve the replicator
  equation from `x 0` in the simplex; let `0 ≤ K`, `0 < h`, `h G ≤ 1`, and on the simplex let
  `|f p i| ≤ G`, `‖field f p‖ ≤ M` and `field f` be `K`-Lipschitz. Then for `y₀` in the simplex
  and `k h ≤ H`, `‖(expStep f h)^[k] y₀ - x (k h)‖ ≤ exp (K H) (‖y₀ - x 0‖ + (18 G² + K M) H h)`.
  `expStep_finiteHorizon_error_le` instead assumes `0 ≤ Cs` and the step defect
  `‖expStep f h p - p - h • field f p‖ ≤ Cs h²` on the simplex, with bound
  `exp (K H) (‖y₀ - x 0‖ + (Cs + K M) H h)`.
* `expStep_finiteHorizon_tendsto`: with `f`, `x`, `K`, `M` as above, `0 ≤ Cs`, and the step
  defect `Cs h²` for every `h ∈ (0, h₀]`, let steps `h m ∈ (0, h₀]` tend to `0` and starts
  `y₀ m` in the simplex satisfy `‖y₀ m - x 0‖ → 0`. Then for every `ε > 0`, for all large `m`,
  every `k` with `k h m ≤ H` has `‖(expStep f (h m))^[k] (y₀ m) - x (k h m)‖ ≤ ε`.
  `expStep_finiteHorizon_tendsto_of_bounded` concludes the same from `0 ≤ G`, `h₀ G ≤ 1` and
  `|f p i| ≤ G` on the simplex instead of an assumed defect. Nothing is claimed for infinite time.
* `ExpStepCounterexample`: for the fitness `(2 p₀, 0)` of the payoff matrix `!![2, 0; 0, 0]`,
  `expStep_expStep_ne`: two steps of size `log 2` from `(1/2, 1/2)` differ from one step of size
  `2 log 2`; `not_exists_solution_eq_expStep`: no family of replicator solutions `sol q` with
  `sol q 0 = q` matches the step at every positive time from every `q` in the simplex;
  `two_thirds_lt_of_isSolution`: every solution from `(1/2, 1/2)` has first coordinate above
  `2/3` at time `log 2`, where one step gives exactly `2/3`; `exists_isSolution_ne_expStep`: such
  a solution exists.

## References

* S. Sorin, *Replicator dynamics: old and new*, J. Dyn. Games 7 (2020), §§2.2.2–2.2.3.
* J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University
  Press (1998), §§7.1–7.2.
-/

@[expose] public section

open Set Finset Real Filter Topology NNReal

namespace Domains.Biology.Dynamics.ReplicatorExpStep

open MathlibExt.Biology.Dynamics.Replicator Domains.Biology.Dynamics.ReplicatorField

variable {n : ℕ}

/-- **Exponential fitness step.** For a fitness function `f`, a step `η` and a state `p`, freeze
the fitness `f p`, apply the Hedge update `Cslib.MachineLearning.Hedge.update` with rate `η` and
losses `-f p`, and divide by the total weight. For every `p` this is
`p_i exp (η f_i(p)) / ∑ j, p_j exp (η f_j(p))`, with Lean's division by `0` giving `0`
(`expStep_apply`); for `p` in the simplex the denominator is positive (`sum_mul_exp_pos`). -/
noncomputable def expStep (f : (Fin n → ℝ) → Fin n → ℝ) (η : ℝ) (p : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => Cslib.MachineLearning.Hedge.update η p (fun j => -f p j) i /
    Cslib.MachineLearning.Hedge.total (Cslib.MachineLearning.Hedge.update η p fun j => -f p j)

/-- **Closed form.** For every fitness function `f`, step `η`, state `p` and strategy `i`,
`expStep f η p i = p i * exp (η * f p i) / ∑ j, p j * exp (η * f p j)`. -/
theorem expStep_apply (f : (Fin n → ℝ) → Fin n → ℝ) (η : ℝ) (p : Fin n → ℝ) (i : Fin n) :
    expStep f η p i = p i * exp (η * f p i) / ∑ j, p j * exp (η * f p j) := by
  simp [expStep, Cslib.MachineLearning.Hedge.update, Cslib.MachineLearning.Hedge.total]

/-- **Positive normalizer.** For `p` in the simplex and every `g : Fin n → ℝ`,
`0 < ∑ j, p j * exp (g j)`. -/
theorem sum_mul_exp_pos {p : Fin n → ℝ} (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) (g : Fin n → ℝ) :
    0 < ∑ j, p j * exp (g j) := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h0 : ∑ j, p j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hp.1 j)
    rw [hp.2] at h0
    exact one_ne_zero h0
  calc 0 < p j * exp (g j) := mul_pos hj (exp_pos _)
    _ ≤ ∑ j, p j * exp (g j) :=
      Finset.single_le_sum (f := fun j => p j * exp (g j))
        (fun k _ => mul_nonneg (hp.1 k) (exp_pos _).le) (Finset.mem_univ j)

/-- **Simplex invariance.** For every fitness function `f`, every real step `η` (of either sign)
and every `p` in the simplex, `expStep f η p` lies in the simplex. -/
theorem expStep_mem_simplex (f : (Fin n → ℝ) → Fin n → ℝ) (η : ℝ) {p : Fin n → ℝ}
    (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) :
    (∀ i, 0 ≤ expStep f η p i) ∧ ∑ i, expStep f η p i = 1 := by
  have hZ := sum_mul_exp_pos hp fun j => η * f p j
  refine ⟨fun i => ?_, ?_⟩
  · rw [expStep_apply]
    exact div_nonneg (mul_nonneg (hp.1 i) (exp_pos _).le) hZ.le
  · simp only [expStep_apply]
    rw [← Finset.sum_div, div_self hZ.ne']

/-- **Support invariance.** For every `f`, every real `η`, every `p` in the simplex and every
strategy `i`, `expStep f η p i = 0` iff `p i = 0`. -/
theorem expStep_eq_zero_iff (f : (Fin n → ℝ) → Fin n → ℝ) (η : ℝ) {p : Fin n → ℝ}
    (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) (i : Fin n) : expStep f η p i = 0 ↔ p i = 0 := by
  have hZ := sum_mul_exp_pos hp fun j => η * f p j
  rw [expStep_apply, div_eq_zero_iff, mul_eq_zero]
  simp [hZ.ne', (exp_pos _).ne']

/-- **Relative interior invariance.** For every `f`, every real `η`, every `p` in the simplex
and every strategy `i`, `0 < expStep f η p i` iff `0 < p i`. -/
theorem expStep_pos_iff (f : (Fin n → ℝ) → Fin n → ℝ) (η : ℝ) {p : Fin n → ℝ}
    (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) (i : Fin n) : 0 < expStep f η p i ↔ 0 < p i := by
  rw [(expStep_mem_simplex f η hp).1 i |>.lt_iff_ne', (hp.1 i).lt_iff_ne', ne_eq, ne_eq,
    expStep_eq_zero_iff f η hp i]

/-- **Zero step.** For every `f` and every `p` in the simplex, `expStep f 0 p = p`. -/
theorem expStep_zero (f : (Fin n → ℝ) → Fin n → ℝ) {p : Fin n → ℝ}
    (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) : expStep f 0 p = p := by
  funext i
  simp [expStep_apply, hp.2]

/-- **Equal fitness.** For `p` in the simplex, if `f p i = c` for every strategy `i`, then
`expStep f η p = p` for every real `η`. -/
theorem expStep_of_fitness_eq (f : (Fin n → ℝ) → Fin n → ℝ) (η : ℝ) {p : Fin n → ℝ}
    (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) {c : ℝ} (hc : ∀ i, f p i = c) : expStep f η p = p := by
  funext i
  simp only [expStep_apply, hc, ← Finset.sum_mul, hp.2, one_mul]
  exact mul_div_cancel_right₀ _ (exp_pos _).ne'

/-- **Derivative at zero.** For `p` in the simplex and every strategy `i`, the map
`η ↦ expStep f η p i` has derivative `field f p i = p_i (f_i(p) - ∑ j, p_j f_j(p))` at
`η = 0`. -/
theorem hasDerivAt_expStep (f : (Fin n → ℝ) → Fin n → ℝ) {p : Fin n → ℝ}
    (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) (i : Fin n) :
    HasDerivAt (fun η => expStep f η p i) (field f p i) 0 := by
  have h1 : ∀ g : ℝ, HasDerivAt (fun η : ℝ => exp (η * g)) g 0 := fun g => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const g).exp
  have hN := (h1 (f p i)).const_mul (p i)
  have hZ := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 (f p j)).const_mul (p j)
  have hZ0 : (∑ j, p j * exp (0 * f p j)) = 1 := by simpa using hp.2
  have hq := hN.div hZ (by rw [hZ0]; exact one_ne_zero)
  have heq : (fun η => expStep f η p i) =
      fun η => p i * exp (η * f p i) / ∑ j, p j * exp (η * f p j) :=
    funext fun η => expStep_apply f η p i
  rw [heq]
  convert hq using 1
  rw [hZ0]
  simp [field, meanFitness]
  ring

/-- **Derivative under the scaling `η = c h`.** For `p` in the simplex, every strategy `i` and
every `c : ℝ`, the map `h ↦ expStep f (c h) p i` has derivative `c * field f p i` at `h = 0`. -/
theorem hasDerivAt_expStep_mul (f : (Fin n → ℝ) → Fin n → ℝ) {p : Fin n → ℝ}
    (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) (i : Fin n) (c : ℝ) :
    HasDerivAt (fun h => expStep f (c * h) p i) (c * field f p i) 0 := by
  have hc : HasDerivAt (fun h : ℝ => c * h) c 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have h2 : HasDerivAt (fun η => expStep f η p i) (field f p i) (c * 0) := by
    rw [mul_zero]
    exact hasDerivAt_expStep f hp i
  exact (h2.comp 0 hc).congr_deriv (mul_comm _ _)

/-- **Derivative at zero, vector form.** For `p` in the simplex, the map
`η ↦ expStep f η p` into `Fin n → ℝ` has derivative `field f p` at `η = 0`. -/
theorem hasDerivAt_expStep_pi (f : (Fin n → ℝ) → Fin n → ℝ) {p : Fin n → ℝ}
    (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) : HasDerivAt (fun η => expStep f η p) (field f p) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_expStep f hp i

/-- **Bridge to the replicator equation.** Let `x` solve the replicator equation for `f`, and let
`t ≥ 0` with `x t` in the simplex. Then for every strategy `i`, the map
`η ↦ expStep f η (x t) i` has derivative `deriv (fun s => x s i) t` at `η = 0`: the step from
`x t` starts with the solution's velocity at time `t`. -/
theorem hasDerivAt_expStep_of_isSolution {f : (Fin n → ℝ) → Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsSolution f x) {t : ℝ} (ht : 0 ≤ t) (hxt : (∀ i, 0 ≤ x t i) ∧ ∑ i, x t i = 1)
    (i : Fin n) :
    HasDerivAt (fun η => expStep f η (x t) i) (deriv (fun s => x s i) t) 0 := by
  rw [(hx.hasDerivAt i t ht).deriv]
  exact hasDerivAt_expStep f hxt i

/-- **Bridge to the replicator equation at every time.** Let `f` be continuous and let `x` solve
the replicator equation for `f` with `x 0` in the simplex. Then for every `t ≥ 0` and every
strategy `i`, the map `η ↦ expStep f η (x t) i` has derivative `deriv (fun s => x s i) t` at
`η = 0`. -/
theorem hasDerivAt_expStep_of_isSolution_of_continuous {f : (Fin n → ℝ) → Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsSolution f x) (hf : Continuous f)
    (h0 : ((∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1)) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    HasDerivAt (fun η => expStep f η (x t) i) (deriv (fun s => x s i) t) 0 :=
  hasDerivAt_expStep_of_isSolution hx ht (hx.mem_simplex hf h0.1 h0.2 ht) i

/-! ### State-independent fitness: the steps are the exact flow -/

/-- **Semigroup for constant fitness.** If `f q = g` for every state `q`, then for all real `s`,
`t` and every `p` in the simplex, `expStep f s (expStep f t p) = expStep f (s + t) p`. -/
theorem expStep_add_of_const {f : (Fin n → ℝ) → Fin n → ℝ} {g : Fin n → ℝ}
    (hf : ∀ q, f q = g) (s t : ℝ) {p : Fin n → ℝ} (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) :
    expStep f s (expStep f t p) = expStep f (s + t) p := by
  have hZ := sum_mul_exp_pos hp fun j => t * g j
  funext i
  simp only [expStep_apply, hf]
  rw [div_mul_eq_mul_div, Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _,
    ← Finset.sum_div, div_div_div_cancel_right₀ hZ.ne']
  simp only [mul_assoc, ← exp_add, add_mul, add_comm (s * _)]

/-- **Constant fitness: the steps are the exact flow.** If `f q = g` for every state `q`, then for
every `p` in the simplex, `t ↦ expStep f t p` solves the replicator equation for `f` (and starts
at `p` by `expStep_zero`). -/
theorem isSolution_expStep_of_const {f : (Fin n → ℝ) → Fin n → ℝ} {g : Fin n → ℝ}
    (hf : ∀ q, f q = g) {p : Fin n → ℝ} (hp : ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) :
    IsSolution f fun t => expStep f t p := by
  refine ⟨fun i t _ => ?_⟩
  have hq := expStep_mem_simplex f t hp
  have hd := hasDerivAt_expStep f hq i
  have hd' : HasDerivAt (fun η => expStep f η (expStep f t p) i) (field f (expStep f t p) i)
      (t - t) := by
    rw [sub_self]
    exact hd
  have hc := HasDerivAt.comp_sub_const t t hd'
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [expStep_add_of_const hf (s - t) t hp, sub_add_cancel]

/-! ### Local defect of the exponential step -/

/-- **Local defect of the exponential step, one coordinate.** Let `p` lie in the simplex, let
`|f p i| ≤ G` for every strategy `i`, and let `0 ≤ h` with `h G ≤ 1`. Then for every strategy
`i`, `|expStep f h p i - p i - h * field f p i| ≤ 18 G² h²`. -/
theorem abs_expStep_sub_sub_field_le (f : (Fin n → ℝ) → Fin n → ℝ) {p : Fin n → ℝ}
    (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) {G h : ℝ} (hG : ∀ i, |f p i| ≤ G) (hh : 0 ≤ h)
    (hhG : h * G ≤ 1) (i : Fin n) :
    |expStep f h p i - p i - h * field f p i| ≤ 18 * G ^ 2 * h ^ 2 := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG i)
  have hxG : ∀ j, |h * f p j| ≤ h * G := fun j => by
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (hG j) hh
  have hr2 : ∀ j, |exp (h * f p j) - 1 - h * f p j| ≤ (h * G) ^ 2 := fun j =>
    calc |exp (h * f p j) - 1 - h * f p j| ≤ (h * f p j) ^ 2 :=
          Real.abs_exp_sub_one_sub_id_le ((hxG j).trans hhG)
      _ = |h * f p j| ^ 2 := (sq_abs _).symm
      _ ≤ (h * G) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hxG j) 2
  set m := meanFitness f p with hm
  set R := ∑ j, p j * (exp (h * f p j) - 1 - h * f p j) with hR
  have hZe : ∑ j, p j * exp (h * f p j) = 1 + h * m + R := by
    have hsplit : ∀ j, p j * exp (h * f p j) =
        p j + h * (p j * f p j) + p j * (exp (h * f p j) - 1 - h * f p j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hp.2, ← Finset.mul_sum, hm, meanFitness]
  have hmG : |m| ≤ G := by
    rw [hm, meanFitness]
    calc |∑ j, p j * f p j| ≤ ∑ j, |p j * f p j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, p j * G := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hp.1 j)]
          exact mul_le_mul_of_nonneg_left (hG j) (hp.1 j)
      _ = G := by rw [← Finset.sum_mul, hp.2, one_mul]
  have hRG : |R| ≤ (h * G) ^ 2 := by
    calc |R| ≤ ∑ j, |p j * (exp (h * f p j) - 1 - h * f p j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, p j * (h * G) ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hp.1 j)]
          exact mul_le_mul_of_nonneg_left (hr2 j) (hp.1 j)
      _ = (h * G) ^ 2 := by rw [← Finset.sum_mul, hp.2, one_mul]
  have hZlow : 1 / 3 < ∑ j, p j * exp (h * f p j) := by
    have h3 : exp 1 < 3 := Real.exp_one_lt_three
    have he : 1 / 3 < exp (-1) := by
      rw [exp_neg, one_div]
      exact (inv_lt_inv₀ (by norm_num) (exp_pos 1)).2 h3
    calc 1 / 3 < exp (-1) := he
      _ = ∑ j, p j * exp (-1) := by rw [← Finset.sum_mul, hp.2, one_mul]
      _ ≤ ∑ j, p j * exp (h * f p j) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (exp_le_exp.2 (neg_le_of_abs_le ((hxG j).trans hhG))) (hp.1 j)
  set Z := ∑ j, p j * exp (h * f p j) with hZ
  have hZpos : 0 < Z := by linarith
  set g := f p i with hg
  set N := (exp (h * g) - 1 - h * g) - h ^ 2 * m * (g - m) - R * (1 + h * (g - m)) with hN
  have hval : expStep f h p i - p i - h * field f p i = p i * N / Z := by
    rw [expStep_apply, ← hZ, show field f p i = p i * (g - m) from rfl, eq_div_iff hZpos.ne',
      sub_mul, sub_mul, div_mul_cancel₀ _ hZpos.ne', hZe, hN]
    ring
  have hgm : |g - m| ≤ 2 * G := (abs_sub _ _).trans (by linarith [hG i])
  have t2 : |h ^ 2 * m * (g - m)| ≤ 2 * (h * G) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
    calc h ^ 2 * |m| * |g - m| ≤ h ^ 2 * G * (2 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmG (sq_nonneg h)) hgm (abs_nonneg _)
            (by positivity)
      _ = 2 * (h * G) ^ 2 := by ring
  have t3 : |R * (1 + h * (g - m))| ≤ 3 * (h * G) ^ 2 := by
    have h1 : |1 + h * (g - m)| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg hh]
      nlinarith [mul_le_mul_of_nonneg_left hgm hh]
    rw [abs_mul]
    nlinarith [mul_le_mul hRG h1 (abs_nonneg _) (sq_nonneg (h * G))]
  have hNle : |N| ≤ 6 * (h * G) ^ 2 := by
    rw [hN]
    have a1 := abs_sub (exp (h * g) - 1 - h * g - h ^ 2 * m * (g - m)) (R * (1 + h * (g - m)))
    have a2 := abs_sub (exp (h * g) - 1 - h * g) (h ^ 2 * m * (g - m))
    have hri : |exp (h * g) - 1 - h * g| ≤ (h * G) ^ 2 := hr2 i
    linarith
  have hp1 : p i ≤ 1 := hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  rw [hval, abs_div, abs_mul, abs_of_nonneg (hp.1 i), abs_of_pos hZpos, div_le_iff₀ hZpos]
  nlinarith [abs_nonneg N, mul_le_mul_of_nonneg_right hp1 (abs_nonneg N)]

/-- **Local defect of the exponential step.** Let `p` lie in the simplex, let `|f p i| ≤ G` for
every strategy `i`, and let `0 ≤ h` with `h G ≤ 1`. Then, in the sup norm,
`‖expStep f h p - p - h • field f p‖ ≤ 18 G² h²`. -/
theorem norm_expStep_sub_sub_smul_field_le (f : (Fin n → ℝ) → Fin n → ℝ) {p : Fin n → ℝ}
    (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) {G h : ℝ} (hG : ∀ i, |f p i| ≤ G) (hh : 0 ≤ h)
    (hhG : h * G ≤ 1) : ‖expStep f h p - p - h • field f p‖ ≤ 18 * G ^ 2 * h ^ 2 :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [Real.norm_eq_abs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact abs_expStep_sub_sub_field_le f hp hG hh hhG i

/-! ### Finite-horizon consistency -/

/-- **Finite-horizon error of the exponential step.** Let `f` be continuous and let `x` solve the
replicator equation for `f` with `x 0` in the simplex. Let `0 ≤ K`, `0 ≤ Cs` and `0 < h`, and
suppose that for all `p, q` in the simplex (sup norm) `‖field f p‖ ≤ M`,
`‖field f p - field f q‖ ≤ K ‖p - q‖` and `‖expStep f h p - p - h • field f p‖ ≤ Cs h²`. Then
for every `y₀` in the simplex and every `k : ℕ` with `k h ≤ H`,
`‖(expStep f h)^[k] y₀ - x (k h)‖ ≤ exp (K H) (‖y₀ - x 0‖ + (Cs + K M) H h)`. -/
theorem expStep_finiteHorizon_error_le {f : (Fin n → ℝ) → Fin n → ℝ} (hf : Continuous f)
    {x : ℝ → Fin n → ℝ} (hx : IsSolution f x) (hx0 : ((∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1))
    {K M Cs H h : ℝ} (hK : 0 ≤ K) (hCs : 0 ≤ Cs) (hh : 0 < h)
    (hM : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) → ‖field f p‖ ≤ M)
    (hL : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) →
      ∀ q : Fin n → ℝ, ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) →
      ‖field f p - field f q‖ ≤ K * ‖p - q‖)
    (hΦ : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) →
      ‖expStep f h p - p - h • field f p‖ ≤ Cs * h ^ 2)
    {y₀ : Fin n → ℝ} (hy₀ : ((∀ i, 0 ≤ y₀ i) ∧ ∑ i, y₀ i = 1)) {k : ℕ} (hk : k * h ≤ H) :
    ‖(expStep f h)^[k] y₀ - x (k * h)‖ ≤
      exp (K * H) * (‖y₀ - x 0‖ + (Cs + K * M) * H * h) := by
  have hxS : ∀ t, 0 ≤ t → ((∀ i, 0 ≤ x t i) ∧ ∑ i, x t i = 1) := fun t ht =>
    hx.mem_simplex hf hx0.1 hx0.2 ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hx0)
  exact MathlibExt.Analysis.ODE.OneStepMethod.norm_iterate_sub_le_of_defect
    (S := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}) (F := field f) hK hCs
    (mul_nonneg hK hM0) hh
    (fun p hp => expStep_mem_simplex f h hp) hL hΦ (fun t ht => hxS t ht.1)
    (fun t ht _ => norm_sub_sub_smul_field_le_of_isSolution hx hK hM hL ht hh.le fun s hs =>
      hxS s (ht.trans hs.1)) hy₀ hk

/-- **Convergence on a finite horizon.** Let `f` be continuous and let `x` solve the replicator
equation for `f` with `x 0` in the simplex. Let `0 ≤ K` and `0 ≤ Cs`, and suppose that for all
`p, q` in the simplex `‖field f p‖ ≤ M`, `‖field f p - field f q‖ ≤ K ‖p - q‖`, and for every
`h ∈ (0, h₀]`, `‖expStep f h p - p - h • field f p‖ ≤ Cs h²`. Let steps `h m ∈ (0, h₀]` tend to
`0` and starts `y₀ m` in the simplex satisfy `‖y₀ m - x 0‖ → 0`. Then for every `ε > 0`, for all
large `m`, every `k : ℕ` with `k h m ≤ H` has `‖(expStep f (h m))^[k] (y₀ m) - x (k h m)‖ ≤ ε`. -/
theorem expStep_finiteHorizon_tendsto {f : (Fin n → ℝ) → Fin n → ℝ} (hf : Continuous f)
    {x : ℝ → Fin n → ℝ} (hx : IsSolution f x) (hx0 : ((∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1))
    {K M Cs H h₀ : ℝ} (hK : 0 ≤ K) (hCs : 0 ≤ Cs)
    (hM : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) → ‖field f p‖ ≤ M)
    (hL : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) →
      ∀ q : Fin n → ℝ, ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) →
      ‖field f p - field f q‖ ≤ K * ‖p - q‖)
    (hΦ : ∀ h ∈ Ioc 0 h₀, ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) →
      ‖expStep f h p - p - h • field f p‖ ≤ Cs * h ^ 2)
    {h : ℕ → ℝ} (hh : ∀ m, h m ∈ Ioc 0 h₀) (hh0 : Tendsto h atTop (𝓝 0))
    {y₀ : ℕ → Fin n → ℝ} (hy₀ : ∀ m, ((∀ i, 0 ≤ y₀ m i) ∧ ∑ i, y₀ m i = 1))
    (hy₀x : Tendsto (fun m => ‖y₀ m - x 0‖) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ k : ℕ, k * h m ≤ H →
      ‖(expStep f (h m))^[k] (y₀ m) - x (k * h m)‖ ≤ ε := by
  intro ε hε
  have hB : Tendsto (fun m => exp (K * H) * (‖y₀ m - x 0‖ + (Cs + K * M) * H * h m)) atTop
      (𝓝 (exp (K * H) * (0 + (Cs + K * M) * H * 0))) :=
    tendsto_const_nhds.mul (hy₀x.add (tendsto_const_nhds.mul hh0))
  simp only [mul_zero, add_zero] at hB
  filter_upwards [hB.eventually (ge_mem_nhds hε)] with m hm k hk
  exact (expStep_finiteHorizon_error_le hf hx hx0 hK hCs (hh m).1 hM hL (hΦ _ (hh m)) (hy₀ m)
    hk).trans hm

/-- **Finite-horizon error from bounded fitness.** Let `f` be continuous and let `x` solve the
replicator equation for `f` with `x 0` in the simplex. Let `0 ≤ K`, `0 < h` and `h G ≤ 1`, and
suppose that for all `p, q` in the simplex `|f p i| ≤ G` for every strategy `i`,
`‖field f p‖ ≤ M` and `‖field f p - field f q‖ ≤ K ‖p - q‖` (sup norm). Then for every `y₀` in
the simplex and every `k : ℕ` with `k h ≤ H`,
`‖(expStep f h)^[k] y₀ - x (k h)‖ ≤ exp (K H) (‖y₀ - x 0‖ + (18 G² + K M) H h)`. -/
theorem expStep_finiteHorizon_error_le_of_bounded {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : Continuous f) {x : ℝ → Fin n → ℝ} (hx : IsSolution f x)
    (hx0 : (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1) {K M G H h : ℝ} (hK : 0 ≤ K) (hh : 0 < h)
    (hhG : h * G ≤ 1)
    (hG : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) → ∀ i, |f p i| ≤ G)
    (hM : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) → ‖field f p‖ ≤ M)
    (hL : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) →
      ∀ q : Fin n → ℝ, ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) →
        ‖field f p - field f q‖ ≤ K * ‖p - q‖)
    {y₀ : Fin n → ℝ} (hy₀ : (∀ i, 0 ≤ y₀ i) ∧ ∑ i, y₀ i = 1) {k : ℕ} (hk : k * h ≤ H) :
    ‖(expStep f h)^[k] y₀ - x (k * h)‖ ≤
      exp (K * H) * (‖y₀ - x 0‖ + (18 * G ^ 2 + K * M) * H * h) :=
  expStep_finiteHorizon_error_le hf hx hx0 hK (by positivity) hh hM hL
    (fun p hp => norm_expStep_sub_sub_smul_field_le f hp (hG p hp) hh.le hhG) hy₀ hk

/-- **Convergence on a finite horizon from bounded fitness.** Let `f` be continuous and let `x`
solve the replicator equation for `f` with `x 0` in the simplex. Let `0 ≤ K`, `0 ≤ G` and
`h₀ G ≤ 1`, and suppose that for all `p, q` in the simplex `|f p i| ≤ G` for every `i`,
`‖field f p‖ ≤ M` and `‖field f p - field f q‖ ≤ K ‖p - q‖`. Let steps `h m ∈ (0, h₀]` tend to
`0` and starts `y₀ m` in the simplex satisfy `‖y₀ m - x 0‖ → 0`. Then for every `ε > 0`, for all
large `m`, every `k : ℕ` with `k h m ≤ H` has `‖(expStep f (h m))^[k] (y₀ m) - x (k h m)‖ ≤ ε`. -/
theorem expStep_finiteHorizon_tendsto_of_bounded {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : Continuous f) {x : ℝ → Fin n → ℝ} (hx : IsSolution f x)
    (hx0 : (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1) {K M G H h₀ : ℝ} (hK : 0 ≤ K) (hG0 : 0 ≤ G)
    (hh₀G : h₀ * G ≤ 1)
    (hG : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) → ∀ i, |f p i| ≤ G)
    (hM : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) → ‖field f p‖ ≤ M)
    (hL : ∀ p : Fin n → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) →
      ∀ q : Fin n → ℝ, ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) →
        ‖field f p - field f q‖ ≤ K * ‖p - q‖)
    {h : ℕ → ℝ} (hh : ∀ m, h m ∈ Ioc 0 h₀) (hh0 : Tendsto h atTop (𝓝 0))
    {y₀ : ℕ → Fin n → ℝ} (hy₀ : ∀ m, (∀ i, 0 ≤ y₀ m i) ∧ ∑ i, y₀ m i = 1)
    (hy₀x : Tendsto (fun m => ‖y₀ m - x 0‖) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ k : ℕ, k * h m ≤ H →
      ‖(expStep f (h m))^[k] (y₀ m) - x (k * h m)‖ ≤ ε :=
  expStep_finiteHorizon_tendsto hf hx hx0 hK (by positivity) hM hL
    (fun _ hh' p hp => norm_expStep_sub_sub_smul_field_le f hp (hG p hp) hh'.1.le
      ((mul_le_mul_of_nonneg_right hh'.2 hG0).trans hh₀G)) hh hh0 hy₀ hy₀x

/-! ### State-dependent fitness: the sampled step is not the exact flow -/

namespace ExpStepCounterexample

/-- **Fitness of the counterexample game.** For the two-strategy game with payoff matrix
`!![2, 0; 0, 0]`, strategy `0` earns `2 p₀` and strategy `1` earns `0` at the state `p`. -/
def fitness (p : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => if i = 0 then 2 * p 0 else 0

/-- **The uniform state** `(1/2, 1/2)`. -/
noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- **The uniform state lies in the simplex.** -/
theorem half_mem : (∀ i, 0 ≤ half i) ∧ ∑ i, half i = 1 := by
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩ <;> norm_num [half, Fin.sum_univ_two]

/-- **The fitness of this game is continuous.** -/
theorem continuous_fitness : Continuous fitness :=
  continuous_pi fun i => by
    by_cases hi : i = 0
    · simp only [fitness, hi, ↓reduceIte]
      fun_prop
    · simp only [fitness, hi, ↓reduceIte]
      exact continuous_const

/-- **Field, first coordinate.** For every `p : Fin 2 → ℝ`,
`field fitness p 0 = 2 p₀² (1 - p₀)`. -/
theorem field_zero (p : Fin 2 → ℝ) : field fitness p 0 = 2 * p 0 ^ 2 * (1 - p 0) := by
  simp [field, meanFitness, fitness]
  ring

/-- **Field, second coordinate.** For every `p : Fin 2 → ℝ`,
`field fitness p 1 = -(2 p₁ p₀²)`. -/
theorem field_one (p : Fin 2 → ℝ) : field fitness p 1 = -(2 * p 1 * p 0 ^ 2) := by
  simp [field, meanFitness, fitness]
  ring

/-- **Lipschitz field.** The replicator field of this game is `10`-Lipschitz on the simplex, in
the sup norm. -/
theorem lipschitzOnWith_field :
    LipschitzOnWith 10 (field fitness) {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  have hle : ∀ r : Fin 2 → ℝ, ((∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1) → ∀ i, r i ≤ 1 := fun r hr i =>
    hr.2 ▸ Finset.single_le_sum (fun j _ => hr.1 j) (Finset.mem_univ i)
  have hp1 := hle p hp
  have hq1 := hle q hq
  have hp0 := hp.1
  have hq0 := hq.1
  have ha : |p 0 - q 0| ≤ dist p q := by rw [← Real.dist_eq]; exact dist_le_pi_dist p q 0
  have hb : |p 1 - q 1| ≤ dist p q := by rw [← Real.dist_eq]; exact dist_le_pi_dist p q 1
  have hd := dist_nonneg (x := p) (y := q)
  rw [NNReal.coe_ofNat]
  refine (dist_pi_le_iff (by positivity)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    rw [Real.dist_eq]
  · rw [field_zero, field_zero, show 2 * p 0 ^ 2 * (1 - p 0) - 2 * q 0 ^ 2 * (1 - q 0) =
      (p 0 - q 0) * (2 * (p 0 + q 0) - 2 * (p 0 ^ 2 + p 0 * q 0 + q 0 ^ 2)) by ring, abs_mul]
    have hc : |2 * (p 0 + q 0) - 2 * (p 0 ^ 2 + p 0 * q 0 + q 0 ^ 2)| ≤ 10 := by
      rw [abs_le]
      constructor <;> nlinarith [hp0 0, hq0 0, hp1 0, hq1 0, mul_nonneg (hp0 0) (hq0 0)]
    nlinarith [mul_le_mul ha hc (abs_nonneg _) hd]
  · rw [field_one, field_one, show -(2 * p 1 * p 0 ^ 2) - -(2 * q 1 * q 0 ^ 2) =
      (p 1 - q 1) * (-2 * p 0 ^ 2) + (p 0 - q 0) * (-2 * q 1 * (p 0 + q 0)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (p 1 - q 1), abs_mul (p 0 - q 0)]
    have c1 : |-2 * p 0 ^ 2| ≤ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [hp0 0, hp1 0]
    have c2 : |-2 * q 1 * (p 0 + q 0)| ≤ 4 := by
      rw [abs_le]
      constructor <;> nlinarith [hp0 0, hq0 0, hp1 0, hq1 0, hq0 1, hq1 1,
        mul_nonneg (hq0 1) (add_nonneg (hp0 0) (hq0 0)),
        mul_nonneg (sub_nonneg.2 (hq1 1)) (add_nonneg (hp0 0) (hq0 0))]
    nlinarith [mul_le_mul hb c1 (abs_nonneg _) hd, mul_le_mul ha c2 (abs_nonneg _) hd]

/-- **First coordinate of a step.** For every real `η` and every `p : Fin 2 → ℝ`,
`expStep fitness η p 0 = p₀ exp (2 η p₀) / (p₀ exp (2 η p₀) + p₁)`. -/
theorem expStep_apply_zero (η : ℝ) (p : Fin 2 → ℝ) :
    expStep fitness η p 0 = p 0 * exp (η * (2 * p 0)) / (p 0 * exp (η * (2 * p 0)) + p 1) := by
  simp [expStep_apply, fitness, Fin.sum_univ_two]

/-- **One step from the uniform state.** `expStep fitness (log 2) (1/2, 1/2) = (2/3, 1/3)`. -/
theorem expStep_half : expStep fitness (log 2) half = ![2 / 3, 1 / 3] := by
  have hq := expStep_mem_simplex fitness (log 2) half_mem
  have h0 : expStep fitness (log 2) half 0 = 2 / 3 := by
    rw [expStep_apply_zero]
    simp only [half, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show log 2 * (2 * (1 / 2 : ℝ)) = log 2 by ring, exp_log (by norm_num)]
    norm_num
  have h1 : expStep fitness (log 2) half 1 = 1 / 3 := by
    have := hq.2
    rw [Fin.sum_univ_two, h0] at this
    linarith
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- **Semigroup violation.** Two steps of size `log 2` from `(1/2, 1/2)` differ from one step of
size `2 log 2`: `expStep fitness (log 2) (expStep fitness (log 2) half) ≠
expStep fitness (log 2 + log 2) half`. (The double step has first coordinate `4/5`.) So the step
maps are not the maps of any flow. -/
theorem expStep_expStep_ne :
    expStep fitness (log 2) (expStep fitness (log 2) half) ≠
      expStep fitness (log 2 + log 2) half := by
  intro h
  have h0 := congrFun h 0
  rw [expStep_half, expStep_apply_zero, expStep_apply_zero] at h0
  simp only [half, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  have hl : 0 < log 2 := log_pos (by norm_num)
  have e2 : exp ((log 2 + log 2) * (2 * (1 / 2 : ℝ))) = 4 := by
    rw [show (log 2 + log 2) * (2 * (1 / 2 : ℝ)) = log 2 + log 2 by ring, exp_add,
      exp_log (by norm_num)]
    norm_num
  rw [e2] at h0
  have ha : 2 < exp (log 2 * (2 * (2 / 3 : ℝ))) := by
    have : exp (log 2) < exp (log 2 * (2 * (2 / 3 : ℝ))) := exp_lt_exp.2 (by nlinarith)
    rwa [exp_log (by norm_num)] at this
  have hpos : 0 < 2 / 3 * exp (log 2 * (2 * (2 / 3 : ℝ))) + 1 / 3 := by positivity
  rw [div_eq_div_iff hpos.ne' (by norm_num)] at h0
  nlinarith

/-- **The step maps are not the flow maps.** There is no family `sol q` of curves, one for each
`q` in the simplex, such that each `sol q` solves the replicator equation for `fitness`,
`sol q 0 = q`, and `sol q τ = expStep fitness τ q` for every `τ > 0`. -/
theorem not_exists_solution_eq_expStep :
    ¬ ∃ sol : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ, ∀ q : Fin 2 → ℝ, ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) →
      IsSolution fitness (sol q) ∧ sol q 0 = q ∧ ∀ τ, 0 < τ → sol q τ = expStep fitness τ q := by
  rintro ⟨sol, hsol⟩
  have hl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨hp, -, hpτ⟩ := hsol half half_mem
  have hq := expStep_mem_simplex fitness (log 2) half_mem
  obtain ⟨hqs, hq0, hqτ⟩ := hsol _ hq
  have hy0 : sol half (0 + log 2) = expStep fitness (log 2) half := by rw [zero_add, hpτ _ hl]
  have hy0mem : (∀ i, 0 ≤ sol half (0 + log 2) i) ∧ ∑ i, sol half (0 + log 2) i = 1 :=
    hy0 ▸ hq
  have key : sol half (log 2 + log 2) = sol (expStep fitness (log 2) half) (log 2) :=
    eq_of_isSolution_of_lipschitzOnWith continuous_fitness lipschitzOnWith_field
      (isSolution_comp_add_const hp hl.le) hqs hy0mem
      (show sol half (0 + log 2) = _ by rw [hy0, hq0]) hl.le
  rw [hpτ _ (by linarith), hqτ _ hl] at key
  exact expStep_expStep_ne key.symm

/-- **One step is behind the exact solution.** If `x` solves the replicator equation for
`fitness` with `x 0 = (1/2, 1/2)`, then `2/3 < x (log 2) 0`, while one exponential step of size
`log 2` from `(1/2, 1/2)` has first coordinate exactly `2/3` (`expStep_half`). -/
theorem two_thirds_lt_of_isSolution {x : ℝ → Fin 2 → ℝ} (hx : IsSolution fitness x)
    (h0 : x 0 = half) : 2 / 3 < x (log 2) 0 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hmem : ∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧ ∑ i, x t i = 1 := fun t ht =>
    hx.mem_simplex continuous_fitness (h0 ▸ half_mem.1) (h0 ▸ half_mem.2) ht
  have hpos : ∀ i t, 0 ≤ t → 0 < x t i := fun i t ht =>
    hx.pos_of_pos continuous_fitness (by rw [h0]; fin_cases i <;> norm_num [half]) ht
  have hsum : ∀ t, 0 ≤ t → x t 1 = 1 - x t 0 := fun t ht => by
    have := (hmem t ht).2
    rw [Fin.sum_univ_two] at this
    linarith
  have hda : ∀ t, 0 ≤ t → HasDerivAt (fun s => x s 0) (2 * x t 0 ^ 2 * x t 1) t := fun t ht => by
    have h := hx.hasDerivAt 0 t ht
    convert h using 1
    simp only [meanFitness, fitness, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hsum t ht]
    ring
  have hmono : StrictMonoOn (fun s => x s 0) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht => (hda t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hda t (le_of_lt ht)).deriv]
    have := hpos 0 t ht.le
    have := hpos 1 t ht.le
    positivity
  have hz : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => log (x s 0) - log (x s 1)) (2 * x t 0) t := fun t ht => by
    have ha := (hx.hasDerivAt 0 t ht).log (hpos 0 t ht).ne'
    have hb := (hx.hasDerivAt 1 t ht).log (hpos 1 t ht).ne'
    have h0' := (hpos 0 t ht).ne'
    have h1' := (hpos 1 t ht).ne'
    convert ha.sub hb using 1
    field_simp
    simp only [fitness, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun s => log (x s 0) - log (x s 1))
    (fun t => 2 * x t 0) hl (fun t ht => (hz t ht.1).continuousAt.continuousWithinAt)
    fun t ht => hz t ht.1.le
  have hz0 : log (x 0 0) - log (x 0 1) = 0 := by
    rw [h0]
    simp [half]
  have hc0 : 1 / 2 < x c 0 := by
    have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (show c ∈ Set.Ici (0 : ℝ) from hc.1.le) hc.1
    simpa [h0, half] using this
  rw [hz0, sub_zero, sub_zero, eq_div_iff hl.ne'] at hcd
  have hlog : log 2 < log (x (log 2) 0) - log (x (log 2) 1) := by nlinarith
  have hp0 := hpos 0 (log 2) hl.le
  have hp1 := hpos 1 (log 2) hl.le
  rw [← log_div hp0.ne' hp1.ne'] at hlog
  have hratio : 2 < x (log 2) 0 / x (log 2) 1 :=
    (log_lt_log_iff (by norm_num) (div_pos hp0 hp1)).1 hlog
  rw [lt_div_iff₀ hp1, hsum _ hl.le] at hratio
  linarith

open Matrix in
/-- **A solution that the step misses.** There is a curve `x` that solves the replicator equation
for `fitness` with `x 0 = (1/2, 1/2)` and `x (log 2) ≠ expStep fitness (log 2) (1/2, 1/2)`. -/
theorem exists_isSolution_ne_expStep :
    ∃ x : ℝ → Fin 2 → ℝ, IsSolution fitness x ∧ x 0 = half ∧
      x (log 2) ≠ expStep fitness (log 2) half := by
  have hA : (fun z : Fin 2 → ℝ => !![(2 : ℝ), 0; 0, 0] *ᵥ z) = fitness := by
    funext z i
    fin_cases i <;> simp [fitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨x, hx0, hx⟩ := exists_isSolution_mulVec !![(2 : ℝ), 0; 0, 0] half_mem
  rw [hA] at hx
  refine ⟨x, hx, hx0, fun h => ?_⟩
  have := two_thirds_lt_of_isSolution hx hx0
  rw [h, expStep_half] at this
  norm_num at this

end ExpStepCounterexample

end Domains.Biology.Dynamics.ReplicatorExpStep
