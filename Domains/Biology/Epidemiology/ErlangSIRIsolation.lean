/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import MathlibExt.Analysis.ODE.IntegralEquationComparison
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Optimal isolation in the SIR model with an Erlang-distributed infectious period

The infectious period has `n` exponential stages of rate `μ = n γ`. In cumulative coordinates
(`State`), `x 0 = S` is the susceptible population and `x k = Yₖ` is the number of infectious
individuals in the first `k` stages, so that `Yₙ` is the whole infectious population. Isolation
at rate `u(t) ∈ [0, u_max]` removes infectious individuals from every stage (`field`). A
control, its Carathéodory trajectory and the first time `T` with `Yₙ = ε` are admissible
(`IsAdmissible`), and the cost (`cost`) integrates `A u + β S Yₙ` (`runningCost`) up to `T`.

## Main results

* `exists_optimal_isolation`: an admissible control attains the least cost among all admissible
  controls.

## Proof

Along an admissible trajectory `Yₙ ≥ ε`, and the sign of each integrand where its coordinate
would become negative keeps `S` and the stage sizes `Yₖ - Yₖ₋₁` nonnegative. The sum
`Y₁ + ⋯ + Yₙ + n S` then decreases at rate at least `μ Yₙ ≥ μ ε`, which bounds the coordinates
and the extinction time independently of the control. The zero control is admissible: a
Lipschitz modification of the field has a global solution, which stays where the modification
is inactive until it reaches `ε`. For a minimizing sequence, the trajectories and the
primitives of the controls, stopped at the extinction times, are uniformly Lipschitz, and by the
Arzelà–Ascoli theorem a subsequence converges, together with the extinction times. The limit
primitive is Lipschitz, so its derivative is a control with values in `[0, u_max]` whose
integrals give back the primitive, and integration by parts passes to the limit in the control
term of the integral equation. The limit trajectory reaches `ε` no later than the limit of the
extinction times; as the running cost is nonnegative, the limit control costs at most the
infimum. This proof is derived here.

## References

* L. Bolzoni, R. Della Marca and M. Groppi, *On the optimal control of SIR model with
  Erlang-distributed infectious period: isolation strategies*, Journal of Mathematical Biology
  83 (2021), article 36, equations (1)–(8) and Theorem 1, doi:10.1007/s00285-021-01668-1.
-/

@[expose] public section

namespace WantedExt.Biology.ErlangSIRIsolationWanted

open MeasureTheory Set

/-- Cumulative infectious-stage coordinates: `x 0 = S` and `x i.succ = Y_{i+1}`. -/
abbrev State (n : ℕ) := Fin (n + 1) → ℝ

/-- The controlled cumulative SIR field, with `S = x 0`, `Yₖ = x k` (so `Yₙ = x (Fin.last n)`),
`μ = n * γ` and predecessor `Y₀ = 0`: `S' = -β * S * Yₙ` and
`Yₖ' = β * S * Yₙ - u * Yₖ - μ * (Yₖ - Yₖ₋₁)` for `k = 1, …, n`.
For the first infectious coordinate this gives `Y₁' = β * S * Yₙ - (μ + u) * Y₁`. -/
noncomputable def field (n : ℕ) (β γ u : ℝ) (x : State n) : State n :=
  Fin.cases (-β * x 0 * x (Fin.last n)) fun i =>
    β * x 0 * x (Fin.last n) - u * x i.succ -
      (n : ℝ) * γ * (x i.succ - if i.val = 0 then 0 else x i.castSucc)

/-- The running cost `A * u + β * S * Yₙ`, with `S = x 0` and `Yₙ = x (Fin.last n)`: the
isolation effort `u` weighted by `A`, the cost of isolation per unit time relative to the cost
of one new infection, plus the new infections per unit time `β * S * Yₙ`. -/
noncomputable def runningCost (n : ℕ) (β A u : ℝ) (x : State n) : ℝ :=
  A * u + β * x 0 * x (Fin.last n)

/-- The control `u`, its trajectory `x` and the time `T` are admissible: `0 < T`; `u` is
integrable on `[0, T]` with `0 ≤ u t ≤ u_max` for almost every `t ∈ [0, T]`; `x` is continuous
on `[0, T]` with `x 0 = x₀`, the field `field n β γ (u t) (x t)` is integrable on `[0, T]`, and
`x t = x₀ + ∫ s in 0..t, field n β γ (u s) (x s)` for every `t ∈ [0, T]` (a Carathéodory
trajectory); `T` is the least `t ≥ 0` with `x t (Fin.last n) = ε` (the first extinction time,
attained); and `runningCost n β A (u t) (x t)` is integrable on `[0, T]`.
`IsLeast` specifies the infimum of the hitting set together with attainment, excluding an empty
hitting set. Integrability of the field and cost excludes totalized nonintegrable integrals. -/
def IsAdmissible (n : ℕ) (β γ u_max A ε : ℝ) (x₀ : State n)
    (u : ℝ → ℝ) (x : ℝ → State n) (T : ℝ) : Prop :=
  0 < T ∧
    IntegrableOn u (Icc 0 T) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ Icc 0 u_max) ∧
    ContinuousOn x (Icc 0 T) ∧
    x 0 = x₀ ∧
    IntervalIntegrable (fun t => field n β γ (u t) (x t)) volume 0 T ∧
    (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, field n β γ (u s) (x s)) ∧
    IsLeast {t : ℝ | 0 ≤ t ∧ x t (Fin.last n) = ε} T ∧
    IntervalIntegrable (fun t => runningCost n β A (u t) (x t)) volume 0 T

/-- The total cost `∫ t in 0..T, (A * u t + β * S t * Yₙ t)`, the interval integral from `0` to
`T` of `runningCost` along the control `u` and the trajectory `x`, with `S t = x t 0` and
`Yₙ t = x t (Fin.last n)`. In `IsAdmissible`, `T` is the control's own extinction time. -/
noncomputable def cost (n : ℕ) (β A : ℝ) (u : ℝ → ℝ) (x : ℝ → State n) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, runningCost n β A (u t) (x t)

/-! ### The field coordinate by coordinate -/

section Field

variable {n : ℕ}

private theorem field_zero (n : ℕ) (β γ u : ℝ) (x : State n) :
    field n β γ u x 0 = -β * x 0 * x (Fin.last n) := by
  simp [field]

private theorem field_succ (n : ℕ) (β γ u : ℝ) (x : State n) (i : Fin n) :
    field n β γ u x i.succ = β * x 0 * x (Fin.last n) - u * x i.succ -
      (n : ℝ) * γ * (x i.succ - if i.val = 0 then 0 else x i.castSucc) := by
  simp [field]

/-- The direction `(0, -Y₁, …, -Yₙ)` along which the control acts. -/
private noncomputable def ctrlDir (x : State n) : State n :=
  Fin.cases 0 fun i => -x i.succ

private theorem field_eq_add (n : ℕ) (β γ u : ℝ) (x : State n) :
    field n β γ u x = field n β γ 0 x + u • ctrlDir x := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [field, ctrlDir]
  · simp [field, ctrlDir]
    ring

private theorem continuous_field (n : ℕ) (β γ : ℝ) :
    Continuous fun p : ℝ × State n => field n β γ p.1 p.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [field, Fin.cases_zero]
    fun_prop
  · simp only [field, Fin.cases_succ]
    split_ifs <;> fun_prop

private theorem continuous_ctrlDir (n : ℕ) : Continuous (ctrlDir (n := n)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [ctrlDir, Fin.cases_zero]
    fun_prop
  · simp only [ctrlDir, Fin.cases_succ]
    fun_prop

/-- The predecessor stages telescope: `∑ₖ (Yₖ - Yₖ₋₁) = Yₙ` with `Y₀ = 0`. -/
private theorem sum_stage (hn : 1 ≤ n) (x : State n) :
    ∑ i : Fin n, (x i.succ - if i.val = 0 then 0 else x i.castSucc) = x (Fin.last n) := by
  set g : ℕ → ℝ := fun k => if h : k ≤ n ∧ k ≠ 0 then x ⟨k, by omega⟩ else 0 with hg
  have key : ∀ i : Fin n,
      (x i.succ - if i.val = 0 then 0 else x i.castSucc) = g (i.val + 1) - g i.val := by
    intro i
    have h1 : g (i.val + 1) = x i.succ := by
      simp only [hg]
      split_ifs with h
      · rfl
      · exact (h ⟨i.isLt, by omega⟩).elim
    rw [h1]
    by_cases hi : i.val = 0
    · simp [hi, hg]
    · have h2 : g i.val = x i.castSucc := by
        simp only [hg]
        split_ifs with h
        · rfl
        · exact (h ⟨i.isLt.le, hi⟩).elim
      simp [hi, h2]
  rw [Finset.sum_congr rfl (fun i _ => key i),
    Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n, Finset.sum_range_sub]
  have hgn : g n = x (Fin.last n) := by
    simp only [hg]
    split_ifs with h
    · rfl
    · exact (h ⟨le_rfl, by omega⟩).elim
  have hg0 : g 0 = 0 := by simp [hg]
  rw [hgn, hg0, sub_zero]

/-- The Lyapunov sum `Y₁ + ⋯ + Yₙ + n S`. -/
private noncomputable def lyap (x : State n) : ℝ :=
  ∑ i : Fin n, x i.succ + n * x 0

private theorem lyap_field (hn : 1 ≤ n) (β γ u : ℝ) (x : State n) :
    lyap (field n β γ u x) = -u * ∑ i : Fin n, x i.succ - n * γ * x (Fin.last n) := by
  have e1 : ∑ i : Fin n, (n : ℝ) * γ * (x i.succ - if i.val = 0 then 0 else x i.castSucc) =
      n * γ * x (Fin.last n) := by
    rw [← Finset.mul_sum, sum_stage hn x]
  have e2 : ∑ i : Fin n, u * x i.succ = u * ∑ i : Fin n, x i.succ := by
    rw [Finset.mul_sum]
  simp only [lyap, field_succ, field_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The Lyapunov sum as a continuous linear functional. -/
private noncomputable def lyapCLM (n : ℕ) : State n →L[ℝ] ℝ :=
  ∑ i : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i.succ +
    (n : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0

private theorem lyapCLM_apply (x : State n) : lyapCLM n x = lyap x := by
  simp [lyapCLM, lyap]

end Field

/-! ### A priori estimates along a trajectory -/

section Trajectory

variable {n : ℕ} {β γ u_max ε : ℝ} {x₀ : State n} {u : ℝ → ℝ} {x : ℝ → State n} {T : ℝ}

/-- `x` is a Carathéodory trajectory of the control `u` on `[0, T]`. -/
private structure IsTraj (n : ℕ) (β γ u_max : ℝ) (x₀ : State n) (u : ℝ → ℝ)
    (x : ℝ → State n) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  ctrl_int : IntegrableOn u (Icc 0 T)
  ctrl_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ Icc 0 u_max
  cont : ContinuousOn x (Icc 0 T)
  init : x 0 = x₀
  field_int : IntervalIntegrable (fun t => field n β γ (u t) (x t)) volume 0 T
  eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, field n β γ (u s) (x s)

private theorem IsAdmissible.isTraj {A : ℝ} (h : IsAdmissible n β γ u_max A ε x₀ u x T) :
    IsTraj n β γ u_max x₀ u x T :=
  ⟨h.1.le, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- The control clamped to `[0, u_max]`. -/
private noncomputable def clampU (u_max : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  max 0 (min u_max (u t))

private theorem clampU_mem (hu : 0 ≤ u_max) (t : ℝ) : clampU u_max u t ∈ Icc 0 u_max :=
  ⟨le_max_left _ _, max_le hu (min_le_left _ _)⟩

private theorem IsTraj.field_clamp_ae (h : IsTraj n β γ u_max x₀ u x T) :
    (fun s => field n β γ (clampU u_max u s) (x s)) =ᵐ[volume.restrict (Icc 0 T)]
      fun s => field n β γ (u s) (x s) := by
  filter_upwards [h.ctrl_mem] with s hs
  simp only [clampU, min_eq_right hs.2, max_eq_right hs.1]

private theorem IsTraj.integrableOn_clamp (h : IsTraj n β γ u_max x₀ u x T) :
    IntegrableOn (fun s => field n β γ (clampU u_max u s) (x s)) (Icc 0 T) :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le h.nonneg).1 h.field_int).congr
    h.field_clamp_ae.symm

private theorem IsTraj.eq_clamp (h : IsTraj n β γ u_max x₀ u x T) :
    ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, field n β γ (clampU u_max u s) (x s) := by
  intro t ht
  rw [h.eq t ht]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have := (ae_restrict_iff' measurableSet_Icc).1 h.field_clamp_ae
  filter_upwards [this] with s hs hs'
  rw [uIoc_of_le ht.1] at hs'
  exact (hs ⟨hs'.1.le, hs'.2.trans ht.2⟩).symm

private theorem intervalIntegrable_of_integrableOn {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (hF : IntegrableOn F (Icc 0 T))
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : IntervalIntegrable F volume a b :=
  (hF.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- Apply a continuous linear functional to an integral equation. -/
private theorem clm_eq {F : ℝ → State n} (hF : IntegrableOn F (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, F s) (L : State n →L[ℝ] ℝ) :
    ∀ t ∈ Icc 0 T, L (x t) = L x₀ + ∫ s in (0 : ℝ)..t, L (F s) := by
  intro t ht
  have hFt : IntervalIntegrable F volume 0 t :=
    intervalIntegrable_of_integrableOn hF ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rw [heq t ht, map_add, L.intervalIntegral_comp_comm hFt]

/-- Each coordinate of an integral equation. -/
private theorem coord_eq {F : ℝ → State n} (hF : IntegrableOn F (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, F s) (i : Fin (n + 1)) :
    ∀ t ∈ Icc 0 T, x t i = x₀ i + ∫ s in (0 : ℝ)..t, F s i := by
  intro t ht
  simpa using clm_eq hF heq (ContinuousLinearMap.proj (R := ℝ) i) t ht

private theorem coord_integrableOn {F : ℝ → State n} (hF : IntegrableOn F (Icc 0 T))
    (i : Fin (n + 1)) : IntegrableOn (fun s => F s i) (Icc 0 T) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i).integrable_comp hF

private theorem IsTraj.S_nonneg (h : IsTraj n β γ u_max x₀ u x T) (hβ : 0 ≤ β)
    (hS₀ : 0 ≤ x₀ 0) (hY : ∀ t ∈ Icc 0 T, 0 ≤ x t (Fin.last n)) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t 0 := by
  intro t ht
  have hF := h.integrableOn_clamp
  have heq := coord_eq hF h.eq_clamp 0
  have key := MathlibExt.Analysis.ODE.neg_integral_le_of_integral_eq (y := fun t => x t 0)
    (f := fun s => field n β γ (clampU u_max u s) (x s) 0) (g := fun _ => 0)
    ((continuous_apply 0).comp_continuousOn h.cont) (by simpa [h.init] using hS₀)
    (coord_integrableOn hF 0) integrableOn_zero (fun _ _ => le_rfl)
    (fun t ht => by simpa [h.init] using heq t ht) ?_ ht
  · simpa using key
  · intro r hr hneg
    rw [field_zero]
    have := mul_nonneg (mul_nonneg hβ (neg_nonneg.2 hneg.le)) (hY r hr)
    linarith

private theorem IsTraj.stage_nonneg (h : IsTraj n β γ u_max x₀ u x T) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hu : 0 ≤ u_max) (hS₀ : 0 ≤ x₀ 0)
    (hY₀ : ∀ i : Fin n, 0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc)
    (hY : ∀ t ∈ Icc 0 T, 0 ≤ x t (Fin.last n)) (i : Fin n) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t i.succ - if i.val = 0 then 0 else x t i.castSucc := by
  have hS := h.S_nonneg hβ hS₀ hY
  have hF := h.integrableOn_clamp
  have heq := coord_eq hF h.eq_clamp
  have hFi := coord_integrableOn hF
  have hcont : ∀ j : Fin (n + 1), ContinuousOn (fun t => x t j) (Icc 0 T) :=
    fun j => (continuous_apply j).comp_continuousOn h.cont
  have hnγ : 0 ≤ (n : ℝ) * γ := mul_nonneg (Nat.cast_nonneg n) hγ
  suffices H : ∀ k (hk : k < n), ∀ t ∈ Icc 0 T,
      0 ≤ x t (⟨k, hk⟩ : Fin n).succ - if k = 0 then 0 else x t (⟨k, hk⟩ : Fin n).castSucc from
    H i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk t ht
    simp only [ite_true, sub_zero]
    have key := MathlibExt.Analysis.ODE.neg_integral_le_of_integral_eq
      (y := fun t => x t (⟨0, hk⟩ : Fin n).succ)
      (f := fun s => field n β γ (clampU u_max u s) (x s) (⟨0, hk⟩ : Fin n).succ)
      (g := fun _ => 0) (hcont _) (by simpa [h.init] using hY₀ ⟨0, hk⟩) (hFi _)
      integrableOn_zero (fun _ _ => le_rfl) (fun t ht => by simpa [h.init] using heq _ t ht) ?_ ht
    · simpa using key
    · intro r hr hneg
      have hc := clampU_mem (u := u) hu r
      have h1 := mul_nonneg (mul_nonneg hβ (hS r hr)) (hY r hr)
      have h2 := mul_nonneg hc.1 (neg_nonneg.2 hneg.le)
      have h3 := mul_nonneg hnγ (neg_nonneg.2 hneg.le)
      simp only [field_succ, ite_true, sub_zero]
      linarith
  | succ k ih =>
    intro hk t ht
    have hk' : k < n := by omega
    set i : Fin n := ⟨k + 1, hk⟩ with hi
    set j : Fin n := ⟨k, hk'⟩ with hj
    have hij : i.castSucc = j.succ := Fin.ext (by simp [hi, hj])
    have hne : (k + 1 = 0) = False := by simp
    simp only [hne, ite_false, hij]
    have hIt : ∀ t ∈ Icc 0 T, IntervalIntegrable
        (fun s => field n β γ (clampU u_max u s) (x s) i.succ) volume 0 t := fun t ht =>
      intervalIntegrable_of_integrableOn (hFi i.succ) ⟨le_rfl, ht.1.trans ht.2⟩ ht
    have hJt : ∀ t ∈ Icc 0 T, IntervalIntegrable
        (fun s => field n β γ (clampU u_max u s) (x s) j.succ) volume 0 t := fun t ht =>
      intervalIntegrable_of_integrableOn (hFi j.succ) ⟨le_rfl, ht.1.trans ht.2⟩ ht
    have hY₀i := hY₀ i
    simp only [hi, Fin.val_mk, hne, ite_false] at hY₀i
    rw [← hi, hij] at hY₀i
    have key := MathlibExt.Analysis.ODE.neg_integral_le_of_integral_eq
      (y := fun t => x t i.succ - x t j.succ)
      (f := fun s => field n β γ (clampU u_max u s) (x s) i.succ -
        field n β γ (clampU u_max u s) (x s) j.succ)
      (g := fun _ => 0) ((hcont _).sub (hcont _)) (by simpa [h.init] using hY₀i)
      ((hFi _).sub (hFi _)) integrableOn_zero (fun _ _ => le_rfl) ?_ ?_ ht
    · simpa using key
    · intro t ht
      rw [heq i.succ t ht, heq j.succ t ht, intervalIntegral.integral_sub (hIt t ht) (hJt t ht),
        h.init]
      ring
    · intro r hr hneg
      have hc := clampU_mem (u := u) hu r
      have hih := ih hk' r hr
      have h2 := mul_nonneg hc.1 (neg_nonneg.2 hneg.le)
      have h3 := mul_nonneg hnγ (neg_nonneg.2 hneg.le)
      have h4 := mul_nonneg hnγ hih
      simp only [field_succ, hi, hj, hne, ite_false] at hneg h4 ⊢
      rw [← hi, ← hj, hij] at *
      linarith

private theorem IsTraj.Y_nonneg (h : IsTraj n β γ u_max x₀ u x T) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hu : 0 ≤ u_max) (hS₀ : 0 ≤ x₀ 0)
    (hY₀ : ∀ i : Fin n, 0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc)
    (hY : ∀ t ∈ Icc 0 T, 0 ≤ x t (Fin.last n)) (i : Fin n) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t i.succ := by
  have hst := h.stage_nonneg hβ hγ hu hS₀ hY₀ hY
  suffices H : ∀ k (hk : k < n), ∀ t ∈ Icc 0 T, 0 ≤ x t (⟨k, hk⟩ : Fin n).succ from
    H i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk t ht
    simpa using hst ⟨0, hk⟩ t ht
  | succ k ih =>
    intro hk t ht
    have hk' : k < n := by omega
    have hij : (⟨k + 1, hk⟩ : Fin n).castSucc = (⟨k, hk'⟩ : Fin n).succ := Fin.ext (by simp)
    have h1 := hst ⟨k + 1, hk⟩ t ht
    simp only [Nat.add_one_ne_zero, ite_false, hij] at h1
    linarith [ih hk' t ht]

private theorem lyap_nonneg {y : State n} (hS : 0 ≤ y 0) (hY : ∀ i : Fin n, 0 ≤ y i.succ) :
    0 ≤ lyap y :=
  add_nonneg (Finset.sum_nonneg fun i _ => hY i) (mul_nonneg (Nat.cast_nonneg n) hS)

private theorem norm_le_lyap (hn : 1 ≤ n) {y : State n} (hS : 0 ≤ y 0)
    (hY : ∀ i : Fin n, 0 ≤ y i.succ) : ‖y‖ ≤ lyap y := by
  refine (pi_norm_le_iff_of_nonneg (lyap_nonneg hS hY)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have hsum : 0 ≤ ∑ j : Fin n, y j.succ := Finset.sum_nonneg fun j _ => hY j
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [abs_of_nonneg hS]
    have : y 0 ≤ n * y 0 := le_mul_of_one_le_left hS (by exact_mod_cast hn)
    unfold lyap
    linarith
  · rw [abs_of_nonneg (hY i)]
    have := Finset.single_le_sum (f := fun j : Fin n => y j.succ) (fun j _ => hY j)
      (Finset.mem_univ i)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hS
    unfold lyap
    linarith

/-- A bound for the field on the ball of radius `M`, uniform in the control. -/
private noncomputable def fieldBound (n : ℕ) (β γ u_max M : ℝ) : ℝ :=
  β * M ^ 2 + u_max * M + 2 * n * γ * M

private theorem norm_field_le {u : ℝ} {M : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hu : u ∈ Icc 0 u_max) (hM : 0 ≤ M) {y : State n} (hy : ‖y‖ ≤ M) :
    ‖field n β γ u y‖ ≤ fieldBound n β γ u_max M := by
  have hc : ∀ j, |y j| ≤ M := fun j => (Real.norm_eq_abs (y j) ▸ norm_le_pi_norm y j).trans hy
  have hum : 0 ≤ u_max := hu.1.trans hu.2
  have hnγ : 0 ≤ (n : ℝ) * γ := mul_nonneg (Nat.cast_nonneg n) hγ
  have hB : 0 ≤ fieldBound n β γ u_max M := by
    unfold fieldBound
    positivity
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have hSY : |β * y 0 * y (Fin.last n)| ≤ β * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hc 0) hβ) (hc _) (abs_nonneg _)
      (mul_nonneg hβ hM)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [field_zero]
    have : -β * y 0 * y (Fin.last n) = -(β * y 0 * y (Fin.last n)) := by ring
    rw [this, abs_neg]
    unfold fieldBound
    nlinarith [mul_nonneg hum hM, mul_nonneg hnγ hM]
  · rw [field_succ]
    set p := if i.val = 0 then 0 else y i.castSucc with hp_def
    have hp : |p| ≤ M := by
      rw [hp_def]
      split_ifs
      · simpa using hM
      · exact hc _
    have h1 : |u * y i.succ| ≤ u_max * M := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact mul_le_mul hu.2 (hc _) (abs_nonneg _) hum
    have h2 : |(n : ℝ) * γ * (y i.succ - p)| ≤ n * γ * (2 * M) := by
      rw [abs_mul, abs_of_nonneg hnγ]
      refine mul_le_mul_of_nonneg_left ?_ hnγ
      calc |y i.succ - p| ≤ |y i.succ| + |p| := abs_sub _ _
        _ ≤ M + M := add_le_add (hc _) hp
        _ = 2 * M := by ring
    calc |β * y 0 * y (Fin.last n) - u * y i.succ - n * γ * (y i.succ - p)|
        ≤ |β * y 0 * y (Fin.last n) - u * y i.succ| + |n * γ * (y i.succ - p)| := abs_sub _ _
      _ ≤ |β * y 0 * y (Fin.last n)| + |u * y i.succ| + |n * γ * (y i.succ - p)| := by
          gcongr
          exact abs_sub _ _
      _ ≤ β * M ^ 2 + u_max * M + n * γ * (2 * M) := add_le_add (add_le_add hSY h1) h2
      _ = fieldBound n β γ u_max M := by
          unfold fieldBound
          ring

private theorem IsTraj.lyap_le (h : IsTraj n β γ u_max x₀ u x T) (hn : 1 ≤ n) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hu : 0 ≤ u_max) (hε : 0 ≤ ε) (hS₀ : 0 ≤ x₀ 0)
    (hY₀ : ∀ i : Fin n, 0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc)
    (hY : ∀ t ∈ Icc 0 T, ε ≤ x t (Fin.last n)) :
    ∀ t ∈ Icc 0 T, lyap (x t) ≤ lyap x₀ - n * γ * ε * t := by
  have hY' : ∀ t ∈ Icc 0 T, 0 ≤ x t (Fin.last n) := fun t ht => hε.trans (hY t ht)
  have hYi := h.Y_nonneg hβ hγ hu hS₀ hY₀ hY'
  have hF := h.integrableOn_clamp
  have heq := clm_eq hF h.eq_clamp (lyapCLM n)
  intro t ht
  have h1 := heq t ht
  simp only [lyapCLM_apply] at h1
  rw [h1]
  have hint : IntervalIntegrable (fun s => lyap (field n β γ (clampU u_max u s) (x s)))
      volume 0 t := by
    have := (lyapCLM n).integrable_comp hF
    simp only [lyapCLM_apply] at this
    exact intervalIntegrable_of_integrableOn this ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have hmono := intervalIntegral.integral_mono_on ht.1 hint
    (intervalIntegrable_const (c := -((n : ℝ) * γ * ε))) ?_
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
  · intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [lyap_field hn]
    have hsum : 0 ≤ ∑ i : Fin n, x s i.succ := Finset.sum_nonneg fun i _ => hYi i s hsT
    have hc := clampU_mem (u := u) hu s
    have := mul_nonneg hc.1 hsum
    have h2 := mul_le_mul_of_nonneg_left (hY s hsT) (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hγ)
    linarith

private theorem IsTraj.norm_sub_le (h : IsTraj n β γ u_max x₀ u x T) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hu : 0 ≤ u_max) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ M) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖x t - x s‖ ≤ fieldBound n β γ u_max M * |t - s| := by
  intro s hs t ht
  have hF := h.integrableOn_clamp
  rw [h.eq_clamp t ht, h.eq_clamp s hs, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_integrableOn hF ⟨le_rfl, ht.1.trans ht.2⟩ ht)
      (intervalIntegrable_of_integrableOn hF ⟨le_rfl, hs.1.trans hs.2⟩ hs)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  exact norm_field_le hβ hγ (clampU_mem hu r) hM (hb r (uIcc_subset_Icc hs ht
    (uIoc_subset_uIcc hr)))

private theorem IsAdmissible.eps_le {A : ℝ} (h : IsAdmissible n β γ u_max A ε x₀ u x T)
    (hY : ε < x₀ (Fin.last n)) : ∀ t ∈ Icc 0 T, ε ≤ x t (Fin.last n) := by
  obtain ⟨-, -, -, hc, h0, -, -, hl, -⟩ := h
  intro t ht
  by_contra hlt
  rw [not_le] at hlt
  have hcont : ContinuousOn (fun s => x s (Fin.last n)) (Icc 0 t) :=
    ((continuous_apply _).comp_continuousOn hc).mono (Icc_subset_Icc_right ht.2)
  obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' ht.1 hcont
    ⟨hlt.le, by simpa [h0] using hY.le⟩
  have hTs := hl.2 ⟨hs.1, hseq⟩
  have : s = t := le_antisymm hs.2 (ht.2.trans hTs)
  subst this
  exact absurd hseq hlt.ne

end Trajectory

/-! ### An admissible control exists -/

section Existence

variable {n : ℕ} {β γ u_max ε : ℝ} {x₀ : State n}

/-- The stages of the initial state are nonnegative. -/
private theorem stage_init (hY₀_nonneg : ∀ i : Fin n, 0 ≤ x₀ i.succ)
    (hY₀_ordered : Monotone (fun i : Fin n => x₀ i.succ)) (i : Fin n) :
    0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc := by
  by_cases hi : i.val = 0
  · simpa [hi] using hY₀_nonneg i
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hk' : k < n := by omega
    have hij : i.castSucc = (⟨k, hk'⟩ : Fin n).succ := Fin.ext (by simp [hk])
    have hle : (⟨k, hk'⟩ : Fin n) ≤ i := by
      rw [Fin.le_def]
      simp [hk]
    simp only [hi, ite_false, hij, sub_nonneg]
    exact hY₀_ordered hle

/-- Clamp every coordinate to `[-R, R]`. -/
private noncomputable def clampState (R : ℝ) (y : State n) : State n :=
  fun i => max (-R) (min R (y i))

private theorem clampState_of_norm_le {R : ℝ} {y : State n} (hy : ‖y‖ ≤ R) :
    clampState R y = y := by
  ext i
  have := abs_le.1 ((Real.norm_eq_abs (y i) ▸ norm_le_pi_norm y i).trans hy)
  simp only [clampState]
  rw [min_eq_right this.2, max_eq_right this.1]

private theorem norm_clampState_le {R : ℝ} (hR : 0 ≤ R) (y : State n) :
    ‖clampState R y‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  simp only [clampState]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem lipschitzWith_clampState (R : ℝ) : LipschitzWith 1 (clampState (n := n) R) := by
  have hc : LipschitzWith 1 fun a : ℝ => max (-R) (min R a) :=
    (LipschitzWith.id.const_min R).const_max (-R)
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  exact (hc.dist_le_mul (y i) (z i)).trans (by simpa using dist_le_pi_dist y z i)

private theorem contDiff_field_zero (n : ℕ) (β γ : ℝ) : ContDiff ℝ 1 (field n β γ 0) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [field, Fin.cases_zero]
    fun_prop
  · simp only [field, Fin.cases_succ]
    split_ifs <;> fun_prop

/-- Some admissible triple exists: the zero control with its trajectory up to its first
extinction time. -/
private theorem exists_admissible_zero (A : ℝ) (hn : 1 ≤ n) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hu : 0 ≤ u_max) (hε : 0 < ε) (hS₀ : 0 ≤ x₀ 0) (hY₀' : ∀ i : Fin n, 0 ≤ x₀ i.succ)
    (hY₀ : ∀ i : Fin n, 0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc)
    (hYₙ : ε < x₀ (Fin.last n)) :
    ∃ x : ℝ → State n, ∃ T : ℝ, IsAdmissible n β γ u_max A ε x₀ (fun _ => 0) x T := by
  set M := lyap x₀ with hM
  have hx₀M : ‖x₀‖ ≤ M := norm_le_lyap hn hS₀ hY₀'
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hx₀M
  set R := M + 1 with hR
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨K, hK⟩ := (contDiff_field_zero n β γ).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : State n) R) (isCompact_closedBall 0 R)
  set F : State n → State n := fun y => field n β γ 0 (clampState R y) with hF
  have hFlip : LipschitzWith K F := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    have hy := mem_closedBall_zero_iff.2 (norm_clampState_le hR0 y)
    have hz := mem_closedBall_zero_iff.2 (norm_clampState_le hR0 z)
    refine (hK.dist_le_mul _ hy _ hz).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    simpa using (lipschitzWith_clampState (n := n) R).dist_le_mul y z
  obtain ⟨x, ⟨hx0, hxd⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ y => F y) 0 x₀ K (hFlip.continuous.comp continuous_snd) (fun _ => hFlip)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hxd t).continuousAt
  have hFx : Continuous fun s => F (x s) := hFlip.continuous.comp hxc
  have hxeq : ∀ t, x t = x₀ + ∫ s in (0 : ℝ)..t, F (x s) := by
    intro t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hxd s)
      (hFx.intervalIntegrable 0 t), hx0]
    abel
  -- On an interval where `x` stays in the ball of radius `R`, it solves the true equation.
  have htraj : ∀ τ, 0 ≤ τ → (∀ t ∈ Icc 0 τ, ‖x t‖ ≤ R) →
      IsTraj n β γ u_max x₀ (fun _ => 0) x τ := by
    intro τ hτ hxR
    refine ⟨hτ, integrableOn_const (by simp), ?_, hxc.continuousOn, hx0, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun _ => ⟨le_rfl, hu⟩
    · exact ((continuous_field n β γ).comp (continuous_const.prodMk hxc)).intervalIntegrable 0 τ
    · intro t ht
      rw [hxeq t]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      simp only [hF, clampState_of_norm_le (hxR s ⟨hs.1, hs.2.trans ht.2⟩)]
  set Tmax := M / (n * γ * ε) with hTmax
  have hnγε : 0 < (n : ℝ) * γ * ε :=
    mul_pos (mul_pos (by exact_mod_cast hn) hγ) hε
  set E : Set ℝ := {t | t ∈ Icc 0 (Tmax + 1) ∧ (x t (Fin.last n) ≤ ε ∨ R ≤ ‖x t‖)} with hE
  have hEc : IsClosed E := isClosed_Icc.inter
    ((isClosed_le ((continuous_apply _).comp hxc) continuous_const).union
      (isClosed_le continuous_const (continuous_norm.comp hxc)))
  have h0E : (0 : ℝ) ∉ E := by
    rintro ⟨-, h | h⟩
    · rw [hx0] at h
      linarith
    · rw [hx0] at h
      linarith
  have hEne : E.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hin : ∀ t ∈ Icc 0 (Tmax + 1), ε < x t (Fin.last n) ∧ ‖x t‖ < R := by
      intro t ht
      have : t ∉ E := by
        rw [hne]
        exact Set.notMem_empty t
      simp only [hE, Set.mem_ofPred_eq, not_and, not_or, not_le] at this
      exact this ht
    have hT : 0 ≤ Tmax + 1 := by positivity
    have hTI : Tmax + 1 ∈ Icc 0 (Tmax + 1) := ⟨hT, le_rfl⟩
    have htr := htraj (Tmax + 1) hT (fun t ht => (hin t ht).2.le)
    have hY : ∀ t ∈ Icc 0 (Tmax + 1), ε ≤ x t (Fin.last n) := fun t ht => (hin t ht).1.le
    have hY' : ∀ t ∈ Icc 0 (Tmax + 1), 0 ≤ x t (Fin.last n) :=
      fun t ht => hε.le.trans (hY t ht)
    have hlyap := htr.lyap_le hn hβ hγ.le hu hε.le hS₀ hY₀ hY (Tmax + 1) hTI
    have hpos := lyap_nonneg (htr.S_nonneg hβ hS₀ hY' _ hTI)
      (fun i => htr.Y_nonneg hβ hγ.le hu hS₀ hY₀ hY' i _ hTI)
    have hTM : (n : ℝ) * γ * ε * Tmax = M := by
      rw [hTmax]
      field_simp
    nlinarith
  have hEbdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
  set τ := sInf E with hτ
  have hτE : τ ∈ E := hEc.csInf_mem hEne hEbdd
  have hτ0 : 0 < τ := lt_of_le_of_ne hτE.1.1 (fun h => h0E (h ▸ hτE))
  have hbefore : ∀ t ∈ Ico 0 τ, ε < x t (Fin.last n) ∧ ‖x t‖ < R := by
    intro t ht
    have htE : t ∉ E := notMem_of_lt_csInf ht.2 hEbdd
    have htI : t ∈ Icc 0 (Tmax + 1) := ⟨ht.1, ht.2.le.trans hτE.1.2⟩
    simp only [hE, Set.mem_ofPred_eq, not_and, not_or, not_le] at htE
    exact htE htI
  have hupto : ∀ t ∈ Icc 0 τ, ε ≤ x t (Fin.last n) ∧ ‖x t‖ ≤ R := by
    intro t ht
    have hG : IsClosed ({y : State n | ε ≤ y (Fin.last n)} ∩ {y | ‖y‖ ≤ R}) :=
      (isClosed_le continuous_const (continuous_apply _)).inter
        (isClosed_le continuous_norm continuous_const)
    have hcl : t ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτ0.ne]
      exact ht
    have := map_mem_closure hxc hcl (t := {y : State n | ε ≤ y (Fin.last n)} ∩ {y | ‖y‖ ≤ R})
      (fun s hs => ⟨(hbefore s hs).1.le, (hbefore s hs).2.le⟩)
    rw [hG.closure_eq] at this
    exact ⟨this.1, this.2⟩
  have htr := htraj τ hτ0.le (fun t ht => (hupto t ht).2)
  have hY : ∀ t ∈ Icc 0 τ, ε ≤ x t (Fin.last n) := fun t ht => (hupto t ht).1
  have hY' : ∀ t ∈ Icc 0 τ, 0 ≤ x t (Fin.last n) := fun t ht => hε.le.trans (hY t ht)
  have hτI : τ ∈ Icc 0 τ := ⟨hτ0.le, le_rfl⟩
  have hnorm : ‖x τ‖ < R := by
    have h1 := norm_le_lyap hn (htr.S_nonneg hβ hS₀ hY' τ hτI)
      (fun i => htr.Y_nonneg hβ hγ.le hu hS₀ hY₀ hY' i τ hτI)
    have h2 := htr.lyap_le hn hβ hγ.le hu hε.le hS₀ hY₀ hY τ hτI
    have h3 : 0 ≤ (n : ℝ) * γ * ε * τ := by positivity
    linarith
  have hlast : x τ (Fin.last n) = ε := by
    rcases hτE.2 with h | h
    · exact le_antisymm h (hY τ hτI)
    · exact absurd h (not_le.2 hnorm)
  refine ⟨x, τ, hτ0, integrableOn_const (by simp), htr.ctrl_mem, htr.cont, hx0, htr.field_int,
    htr.eq, ⟨⟨hτ0.le, hlast⟩, ?_⟩, ?_⟩
  · rintro t ⟨ht0, hteq⟩
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hteq (hbefore t ⟨ht0, hlt⟩).1.ne'
  · refine Continuous.intervalIntegrable ?_ 0 τ
    simp only [runningCost]
    fun_prop

end Existence

/-! ### Limits of controls -/

section WeakLimit

open Filter Topology

/-- If the primitives `∫₀ˢ gₖ` stay bounded on `[0, t]` and converge pointwise there to an
absolutely continuous `G` with `G 0 = 0`, then `∫₀ᵗ gₖ φ → ∫₀ᵗ G' φ` for every absolutely
continuous `φ` (integration by parts on both sides). -/
private theorem tendsto_integral_mul_of_primitive {t B : ℝ} {φ G : ℝ → ℝ}
    (hφ : AbsolutelyContinuousOnInterval φ 0 t) (hG : AbsolutelyContinuousOnInterval G 0 t)
    (hG0 : G 0 = 0) {g : ℕ → ℝ → ℝ}
    (hg : ∀ᶠ k in atTop, IntervalIntegrable (g k) volume 0 t)
    (hB : ∀ᶠ k in atTop, ∀ s ∈ uIcc 0 t, |∫ r in (0 : ℝ)..s, g k r| ≤ B)
    (hlim : ∀ s ∈ uIcc 0 t, Tendsto (fun k => ∫ r in (0 : ℝ)..s, g k r) atTop (𝓝 (G s))) :
    Tendsto (fun k => ∫ s in (0 : ℝ)..t, g k s * φ s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, deriv G s * φ s)) := by
  have key : ∀ᶠ k in atTop, ∫ s in (0 : ℝ)..t, g k s * φ s =
      φ t * (∫ r in (0 : ℝ)..t, g k r) -
        ∫ s in (0 : ℝ)..t, deriv φ s * ∫ r in (0 : ℝ)..s, g k r := by
    filter_upwards [hg] with k hk
    have hGk := hk.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have h1 := hφ.integral_mul_deriv_eq_deriv_mul hGk
    have hder : ∀ᵐ s, s ∈ uIoc 0 t →
        g k s * φ s = φ s * deriv (fun x => ∫ r in (0 : ℝ)..x, g k r) s := by
      filter_upwards [hk.ae_hasDerivAt_integral] with s hs hs'
      rw [(hs (uIoc_subset_uIcc hs') 0 left_mem_uIcc).deriv, mul_comm]
    rw [intervalIntegral.integral_congr_ae hder, h1]
    simp
  have hlimG := hlim t right_mem_uIcc
  have hdct : Tendsto (fun k => ∫ s in (0 : ℝ)..t, deriv φ s * ∫ r in (0 : ℝ)..s, g k r) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, deriv φ s * G s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s => |deriv φ s| * B) ?_ ?_ ?_ ?_
    · filter_upwards [hg] with k hk
      have hc : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, g k r) (uIcc 0 t) :=
        intervalIntegral.continuousOn_primitive_interval' hk left_mem_uIcc
      exact (measurable_deriv φ).aestronglyMeasurable.mul
        ((hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    · filter_upwards [hB] with k hk
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hk s (uIoc_subset_uIcc hs)) (abs_nonneg _)
    · exact hφ.intervalIntegrable_deriv.abs.mul_const B
    · exact Filter.Eventually.of_forall fun s hs =>
        (hlim s (uIoc_subset_uIcc hs)).const_mul (deriv φ s)
  have hlimit := ((hlimG.const_mul (φ t)).sub hdct).congr' (key.mono fun k hk => hk.symm)
  convert hlimit using 2
  rw [show (∫ s in (0 : ℝ)..t, deriv G s * φ s) = ∫ s in (0 : ℝ)..t, φ s * deriv G s by
    congr 1; ext s; ring, hφ.integral_mul_deriv_eq_deriv_mul hG, hG0]
  ring

end WeakLimit

/-! ### Compactness -/

section Compactness

open Filter Topology Metric

/-- Arzelà–Ascoli along a sequence: uniformly Lipschitz functions bounded on `[0, Tm]`, with
times in `[0, Tm]`, have a subsequence converging pointwise on `[0, Tm]` to a continuous limit,
with convergent times, and the values at those times converge as well. -/
private theorem exists_subseq_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Tm R₀ : ℝ} {L : NNReal} (hTm : 0 ≤ Tm) {G : ℕ → ℝ → E}
    {τ : ℕ → ℝ} (hG : ∀ k, LipschitzWith L (G k)) (hR : ∀ k, ∀ t ∈ Icc 0 Tm, ‖G k t‖ ≤ R₀)
    (hτ : ∀ k, τ k ∈ Icc 0 Tm) :
    ∃ (φ : ℕ → ℕ) (H : ℝ → E) (Tl : ℝ), StrictMono φ ∧ Tl ∈ Icc 0 Tm ∧ Continuous H ∧
      Tendsto (fun k => τ (φ k)) atTop (𝓝 Tl) ∧
      (∀ t ∈ Icc 0 Tm, Tendsto (fun k => G (φ k) t) atTop (𝓝 (H t))) ∧
      Tendsto (fun k => G (φ k) (τ (φ k))) atTop (𝓝 (H Tl)) := by
  have : CompactSpace (Icc (0 : ℝ) Tm) := isCompact_iff_compactSpace.1 isCompact_Icc
  let F : ℕ → BoundedContinuousFunction (Icc (0 : ℝ) Tm) E := fun k =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => G k t, (hG k).continuous.comp continuous_subtype_val⟩
  have hF : ∀ k t, F k t = G k t := fun k t => rfl
  have hin : ∀ (f : BoundedContinuousFunction (Icc (0 : ℝ) Tm) E) (t : Icc (0 : ℝ) Tm),
      f ∈ Set.range F → f t ∈ closedBall (0 : E) R₀ := by
    rintro f t ⟨k, rfl⟩
    simpa [hF] using hR k t t.2
  have heq : Equicontinuous ((↑) : Set.range F → Icc (0 : ℝ) Tm → E) := by
    refine (LipschitzWith.uniformEquicontinuous _ L ?_).equicontinuous
    rintro ⟨f, k, rfl⟩
    exact LipschitzWith.of_dist_le_mul fun s t => (hG k).dist_le_mul s t
  have hcpt := (BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) R₀)
    (isCompact_closedBall _ _) (Set.range F) hin heq).prod (isCompact_univ (X := Icc (0 : ℝ) Tm))
  obtain ⟨⟨Fl, T'⟩, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq
    (x := fun k => (F k, (⟨τ k, hτ k⟩ : Icc (0 : ℝ) Tm)))
    (fun k => ⟨subset_closure ⟨k, rfl⟩, trivial⟩)
  refine ⟨φ, fun t => Fl (projIcc 0 Tm hTm t), T'.val, hφ, T'.2,
    Fl.continuous.comp continuous_projIcc, ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
  · intro t ht
    have := ((continuous_eval_const (⟨t, ht⟩ : Icc (0 : ℝ) Tm)).tendsto _).comp
      ((continuous_fst.tendsto _).comp hlim)
    simpa [projIcc_of_mem hTm ht, Function.comp_def, hF] using this
  · have := (continuous_eval.tendsto _).comp hlim
    simpa [projIcc_of_mem hTm T'.2, Function.comp_def, hF] using this

end Compactness

/-! ### Stopped trajectories -/

section Stopped

variable {n : ℕ} {β γ u_max A ε : ℝ} {x₀ : State n} {v : ℝ → ℝ}

/-- The time `t` stopped in `[0, τ]`. -/
private noncomputable def stopT (τ t : ℝ) : ℝ := max 0 (min t τ)

private theorem stopT_mem {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) : stopT τ t ∈ Icc 0 τ :=
  ⟨le_max_left _ _, max_le hτ (min_le_right _ _)⟩

private theorem stopT_of_mem {τ t : ℝ} (ht : t ∈ Icc 0 τ) : stopT τ t = t := by
  simp [stopT, min_eq_left ht.2, max_eq_right ht.1]

private theorem stopT_zero (τ : ℝ) : stopT τ 0 = 0 :=
  max_eq_left (min_le_left _ _)

private theorem lipschitzWith_stopT (τ : ℝ) : LipschitzWith 1 (stopT τ) :=
  (LipschitzWith.id.min_const τ).const_max 0

private theorem abs_stopT_sub_le (τ s t : ℝ) : |stopT τ t - stopT τ s| ≤ |t - s| := by
  simpa [Real.dist_eq] using (lipschitzWith_stopT τ).dist_le_mul t s

private theorem stopT_mono (τ : ℝ) : Monotone (stopT τ) :=
  fun _ _ hst => max_le_max le_rfl (min_le_min_right _ hst)

variable {y : ℝ → State n} {τ : ℝ}

private theorem IsAdmissible.bounds (h : IsAdmissible n β γ u_max A ε x₀ v y τ) (hn : 1 ≤ n)
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hu : 0 ≤ u_max) (hε : 0 < ε) (hS₀ : 0 ≤ x₀ 0)
    (hY₀ : ∀ i : Fin n, 0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc)
    (hYₙ : ε < x₀ (Fin.last n)) :
    τ ≤ lyap x₀ / (n * γ * ε) ∧
      ∀ t ∈ Icc 0 τ, ‖y t‖ ≤ lyap x₀ ∧ 0 ≤ y t 0 ∧ ε ≤ y t (Fin.last n) := by
  have htr := h.isTraj
  have hY := h.eps_le hYₙ
  have hY' : ∀ t ∈ Icc 0 τ, 0 ≤ y t (Fin.last n) := fun t ht => hε.le.trans (hY t ht)
  have hS := htr.S_nonneg hβ hS₀ hY'
  have hYi := htr.Y_nonneg hβ hγ.le hu hS₀ hY₀ hY'
  have hl := htr.lyap_le hn hβ hγ.le hu hε.le hS₀ hY₀ hY
  have hnγε : 0 < (n : ℝ) * γ * ε := mul_pos (mul_pos (by exact_mod_cast hn) hγ) hε
  refine ⟨?_, fun t ht => ⟨?_, hS t ht, hY t ht⟩⟩
  · have hτI : τ ∈ Icc 0 τ := ⟨htr.nonneg, le_rfl⟩
    have h1 := hl τ hτI
    have h2 := lyap_nonneg (hS τ hτI) (fun i => hYi i τ hτI)
    rw [le_div_iff₀ hnγε]
    linarith
  · have h1 := norm_le_lyap hn (hS t ht) (fun i => hYi i t ht)
    have h2 := hl t ht
    have h3 : 0 ≤ (n : ℝ) * γ * ε * t := mul_nonneg hnγε.le ht.1
    linarith

/-- The primitive of the clamped control, stopped at `τ`. -/
private noncomputable def stopU (u_max : ℝ) (v : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..stopT τ t, clampU u_max v s

/-- The trajectory stopped at `τ`. -/
private noncomputable def stopX (y : ℝ → State n) (τ t : ℝ) : State n :=
  y (stopT τ t)

private theorem IsTraj.clampU_ae (h : IsTraj n β γ u_max x₀ v y τ) :
    clampU u_max v =ᵐ[volume.restrict (Icc 0 τ)] v := by
  filter_upwards [h.ctrl_mem] with s hs
  simp only [clampU, min_eq_right hs.2, max_eq_right hs.1]

private theorem IsTraj.integrableOn_clampU (h : IsTraj n β γ u_max x₀ v y τ) :
    IntegrableOn (clampU u_max v) (Icc 0 τ) :=
  h.ctrl_int.congr h.clampU_ae.symm

private theorem IsTraj.stopU_sub (h : IsTraj n β γ u_max x₀ v y τ) (s t : ℝ) :
    stopU u_max v τ t - stopU u_max v τ s =
      ∫ r in stopT τ s..stopT τ t, clampU u_max v r := by
  have hi := h.integrableOn_clampU
  exact intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_integrableOn hi ⟨le_rfl, h.nonneg⟩ (stopT_mem h.nonneg t))
    (intervalIntegrable_of_integrableOn hi ⟨le_rfl, h.nonneg⟩ (stopT_mem h.nonneg s))

private theorem abs_integral_clampU_le (hu : 0 ≤ u_max) (a b : ℝ) :
    |∫ r in a..b, clampU u_max v r| ≤ u_max * |b - a| := by
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := u_max) (f := clampU u_max v) fun r _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (clampU_mem hu r).1]
      exact (clampU_mem hu r).2

private theorem IsTraj.abs_stopU_sub_le (h : IsTraj n β γ u_max x₀ v y τ) (hu : 0 ≤ u_max)
    (s t : ℝ) : |stopU u_max v τ t - stopU u_max v τ s| ≤ u_max * |t - s| := by
  rw [h.stopU_sub]
  exact (abs_integral_clampU_le hu _ _).trans
    (mul_le_mul_of_nonneg_left (abs_stopT_sub_le τ s t) hu)

private theorem IsTraj.stopU_mono (h : IsTraj n β γ u_max x₀ v y τ) (hu : 0 ≤ u_max) :
    Monotone (stopU u_max v τ) := by
  intro s t hst
  rw [← sub_nonneg, h.stopU_sub]
  exact intervalIntegral.integral_nonneg (stopT_mono τ hst) fun r _ => (clampU_mem hu r).1

private theorem stopU_zero : stopU u_max v τ 0 = 0 := by
  simp [stopU, stopT_zero]

private theorem stopU_of_mem {t : ℝ} (ht : t ∈ Icc 0 τ) :
    stopU u_max v τ t = ∫ s in (0 : ℝ)..t, clampU u_max v s := by
  simp [stopU, stopT_of_mem ht]

private theorem IsTraj.abs_stopU_le (h : IsTraj n β γ u_max x₀ v y τ) (hu : 0 ≤ u_max)
    (t : ℝ) : |stopU u_max v τ t| ≤ u_max * τ := by
  have h1 := abs_integral_clampU_le (v := v) hu 0 (stopT τ t)
  have h2 := stopT_mem h.nonneg t
  rw [sub_zero, abs_of_nonneg h2.1] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2.2 hu)

private theorem stopX_zero (h0 : y 0 = x₀) : stopX y τ 0 = x₀ := by
  simp [stopX, stopT_zero, h0]

private theorem stopX_of_mem {t : ℝ} (ht : t ∈ Icc 0 τ) : stopX y τ t = y t := by
  simp [stopX, stopT_of_mem ht]

private theorem IsAdmissible.stopX_bounds (h : IsAdmissible n β γ u_max A ε x₀ v y τ)
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hγ : 0 < γ) (hu : 0 ≤ u_max) (hε : 0 < ε) (hS₀ : 0 ≤ x₀ 0)
    (hY₀ : ∀ i : Fin n, 0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc)
    (hYₙ : ε < x₀ (Fin.last n)) (t : ℝ) :
    ‖stopX y τ t‖ ≤ lyap x₀ ∧ 0 ≤ stopX y τ t 0 ∧ ε ≤ stopX y τ t (Fin.last n) :=
  (h.bounds hn hβ hγ hu hε hS₀ hY₀ hYₙ).2 _ (stopT_mem h.1.le t)

private theorem IsAdmissible.norm_stopX_sub_le (h : IsAdmissible n β γ u_max A ε x₀ v y τ)
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hγ : 0 < γ) (hu : 0 ≤ u_max) (hε : 0 < ε) (hS₀ : 0 ≤ x₀ 0)
    (hY₀ : ∀ i : Fin n, 0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc)
    (hYₙ : ε < x₀ (Fin.last n)) (s t : ℝ) :
    ‖stopX y τ t - stopX y τ s‖ ≤ fieldBound n β γ u_max (lyap x₀) * |t - s| := by
  have hb := (h.bounds hn hβ hγ hu hε hS₀ hY₀ hYₙ).2
  have hM : 0 ≤ lyap x₀ := (norm_nonneg _).trans (hb 0 ⟨le_rfl, h.1.le⟩).1
  have hB : 0 ≤ fieldBound n β γ u_max (lyap x₀) := by
    unfold fieldBound
    positivity
  exact (h.isTraj.norm_sub_le hβ hγ.le hu hM (fun t ht => (hb t ht).1) _ (stopT_mem h.1.le s) _
    (stopT_mem h.1.le t)).trans (mul_le_mul_of_nonneg_left (abs_stopT_sub_le τ s t) hB)

end Stopped

/-! ### The limit of a minimizing sequence -/

section Limit

open Filter Topology

variable {n : ℕ} {β γ u_max A ε : ℝ} {x₀ : State n}

private theorem abs_ctrlDir_sub_le (a b : State n) (i : Fin (n + 1)) :
    |ctrlDir a i - ctrlDir b i| ≤ ‖a - b‖ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ctrlDir]
  · simp only [ctrlDir, Fin.cases_succ]
    rw [show -a j.succ - -b j.succ = -(a - b) j.succ by simp; ring, abs_neg]
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (a - b) j.succ)

/-- Applying a coordinate to an interval integral. -/
private theorem integral_apply {f : ℝ → State n} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin (n + 1)) :
    (∫ s in a..b, f s) i = ∫ s in a..b, f s i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i).intervalIntegral_comp_comm
    hf).symm

/-- A sequence of admissible triples whose costs converge to `c` has a limit, along a
subsequence, that is an admissible triple of cost at most `c`. -/
private theorem exists_admissible_le_of_tendsto (hn : 1 ≤ n) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hu : 0 ≤ u_max) (hA : 0 ≤ A) (hε : 0 < ε) (hS₀ : 0 ≤ x₀ 0)
    (hY₀ : ∀ i : Fin n, 0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc)
    (hYₙ : ε < x₀ (Fin.last n))
    {v : ℕ → ℝ → ℝ} {y : ℕ → ℝ → State n} {τ : ℕ → ℝ} {c : ℝ}
    (hadm : ∀ k, IsAdmissible n β γ u_max A ε x₀ (v k) (y k) (τ k))
    (hc : Tendsto (fun k => cost n β A (v k) (y k) (τ k)) atTop (𝓝 c)) :
    ∃ u x T, IsAdmissible n β γ u_max A ε x₀ u x T ∧ cost n β A u x T ≤ c := by
  set M := lyap x₀ with hM
  set Tm := M / (n * γ * ε) with hTm
  set C := fieldBound n β γ u_max M with hC
  have hnγε : 0 < (n : ℝ) * γ * ε := mul_pos (mul_pos (by exact_mod_cast hn) hγ) hε
  have hbd := fun k => (hadm k).bounds hn hβ hγ hu hε hS₀ hY₀ hYₙ
  have hXb := fun k => (hadm k).stopX_bounds hn hβ hγ hu hε hS₀ hY₀ hYₙ
  have hτpos : ∀ k, 0 < τ k := fun k => (hadm k).1
  have hτmem : ∀ k, τ k ∈ Icc 0 Tm := fun k => ⟨(hτpos k).le, (hbd k).1⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hbd 0).2 0 ⟨le_rfl, (hτpos 0).le⟩).1
  have hTm0 : 0 ≤ Tm := div_nonneg hM0 hnγε.le
  have hC0 : 0 ≤ C := by
    simp only [hC, fieldBound]
    positivity
  set G : ℕ → ℝ → ℝ × State n := fun k t =>
    (stopU u_max (v k) (τ k) t, stopX (y k) (τ k) t) with hG
  set L : NNReal := ⟨max u_max C, le_max_of_le_left hu⟩ with hL
  have hGlip : ∀ k, LipschitzWith L (G k) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun t s => ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, Real.dist_eq]
    refine max_le ?_ ?_
    · exact ((hadm k).isTraj.abs_stopU_sub_le hu s t).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact ((hadm k).norm_stopX_sub_le hn hβ hγ hu hε hS₀ hY₀ hYₙ s t).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hGR : ∀ k, ∀ t ∈ Icc 0 Tm, ‖G k t‖ ≤ max (u_max * Tm) M := by
    intro k t _
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs]
      exact ((hadm k).isTraj.abs_stopU_le hu t).trans
        ((mul_le_mul_of_nonneg_left (hτmem k).2 hu).trans (le_max_left _ _))
    · exact (hXb k t).1.trans (le_max_right _ _)
  obtain ⟨φ, H, Tl, hφ, hTl, hHc, hτlim, hGlim, hGτ⟩ :=
    exists_subseq_tendsto hTm0 hGlip hGR hτmem
  -- The limit functions, extended to `ℝ` by stopping at `0` and `Tm`.
  set U : ℝ → ℝ := fun t => (H (stopT Tm t)).1 with hU
  set X : ℝ → State n := fun t => (H (stopT Tm t)).2 with hX
  have hU_of : ∀ t ∈ Icc 0 Tm, U t = (H t).1 := fun t ht => by simp [hU, stopT_of_mem ht]
  have hX_of : ∀ t ∈ Icc 0 Tm, X t = (H t).2 := fun t ht => by simp [hX, stopT_of_mem ht]
  have hU_stop : ∀ t, U (stopT Tm t) = U t := fun t => hU_of _ (stopT_mem hTm0 t)
  have hX_stop : ∀ t, X (stopT Tm t) = X t := fun t => hX_of _ (stopT_mem hTm0 t)
  have hUlim : ∀ t ∈ Icc 0 Tm,
      Tendsto (fun k => stopU u_max (v (φ k)) (τ (φ k)) t) atTop (𝓝 (U t)) := by
    intro t ht
    rw [hU_of t ht]
    exact (continuous_fst.tendsto _).comp (hGlim t ht)
  have hXlim : ∀ t ∈ Icc 0 Tm,
      Tendsto (fun k => stopX (y (φ k)) (τ (φ k)) t) atTop (𝓝 (X t)) := by
    intro t ht
    rw [hX_of t ht]
    exact (continuous_snd.tendsto _).comp (hGlim t ht)
  -- Properties of `U`.
  have hU0 : U 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 Tm := ⟨le_rfl, hTm0⟩
    exact tendsto_nhds_unique (hUlim 0 h0) (by simp [stopU_zero])
  have hUlip : LipschitzWith ⟨u_max, hu⟩ U := by
    refine LipschitzWith.of_dist_le_mul fun t s => ?_
    rw [Real.dist_eq, Real.dist_eq]
    change |U t - U s| ≤ u_max * |t - s|
    rw [← hU_stop t, ← hU_stop s]
    have hts := stopT_mem hTm0 t
    have hss := stopT_mem hTm0 s
    have h1 : |U (stopT Tm t) - U (stopT Tm s)| ≤ u_max * |stopT Tm t - stopT Tm s| :=
      le_of_tendsto' ((hUlim _ hts).sub (hUlim _ hss)).abs
        (fun k => (hadm (φ k)).isTraj.abs_stopU_sub_le hu _ _)
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_stopT_sub_le Tm s t) hu)
  have hUmono : Monotone U := by
    intro s t hst
    rw [← hU_stop t, ← hU_stop s]
    exact le_of_tendsto_of_tendsto' (hUlim _ (stopT_mem hTm0 s)) (hUlim _ (stopT_mem hTm0 t))
      (fun k => (hadm (φ k)).isTraj.stopU_mono hu (stopT_mono Tm hst))
  -- Properties of `X`.
  have hX0 : X 0 = x₀ := by
    have h0 : (0 : ℝ) ∈ Icc 0 Tm := ⟨le_rfl, hTm0⟩
    exact tendsto_nhds_unique (hXlim 0 h0) (by simp [stopX_zero (hadm _).2.2.2.2.1])
  have hXlip : LipschitzWith ⟨C, hC0⟩ X := by
    refine LipschitzWith.of_dist_le_mul fun t s => ?_
    rw [dist_eq_norm, Real.dist_eq]
    change ‖X t - X s‖ ≤ C * |t - s|
    rw [← hX_stop t, ← hX_stop s]
    have hts := stopT_mem hTm0 t
    have hss := stopT_mem hTm0 s
    have h1 : ‖X (stopT Tm t) - X (stopT Tm s)‖ ≤ C * |stopT Tm t - stopT Tm s| :=
      le_of_tendsto' ((hXlim _ hts).sub (hXlim _ hss)).norm
        (fun k => (hadm (φ k)).norm_stopX_sub_le hn hβ hγ hu hε hS₀ hY₀ hYₙ _ _)
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_stopT_sub_le Tm s t) hC0)
  have hXc : Continuous X := hXlip.continuous
  have hXbd : ∀ t, ‖X t‖ ≤ M ∧ 0 ≤ X t 0 ∧ ε ≤ X t (Fin.last n) := by
    intro t
    rw [← hX_stop t]
    have hl := hXlim _ (stopT_mem hTm0 t)
    refine ⟨le_of_tendsto' hl.norm fun k => (hXb (φ k) _).1,
      ge_of_tendsto' ((continuous_apply 0).tendsto _ |>.comp hl) fun k => (hXb (φ k) _).2.1,
      ge_of_tendsto' ((continuous_apply _).tendsto _ |>.comp hl) fun k => (hXb (φ k) _).2.2⟩
  -- The limit time.
  have hGτ1 : Tendsto (fun k => stopU u_max (v (φ k)) (τ (φ k)) (τ (φ k))) atTop (𝓝 (U Tl)) := by
    rw [hU_of Tl hTl]
    exact (continuous_fst.tendsto _).comp hGτ
  have hGτ2 : Tendsto (fun k => stopX (y (φ k)) (τ (φ k)) (τ (φ k))) atTop (𝓝 (X Tl)) := by
    rw [hX_of Tl hTl]
    exact (continuous_snd.tendsto _).comp hGτ
  have hXTl : X Tl (Fin.last n) = ε := by
    have hlast : ∀ k, stopX (y (φ k)) (τ (φ k)) (τ (φ k)) (Fin.last n) = ε := fun k => by
      rw [stopX_of_mem ⟨(hτpos _).le, le_rfl⟩]
      exact (hadm (φ k)).2.2.2.2.2.2.2.1.1.2
    have h1 : Tendsto (fun k => stopX (y (φ k)) (τ (φ k)) (τ (φ k)) (Fin.last n)) atTop
        (𝓝 (X Tl (Fin.last n))) := ((continuous_apply _).tendsto _).comp hGτ2
    simp only [hlast] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- The control: the derivative of `U`.
  set u : ℝ → ℝ := deriv U with hu_def
  have hu_mem : ∀ t, u t ∈ Icc 0 u_max := by
    intro t
    refine ⟨hUmono.deriv_nonneg, ?_⟩
    have := norm_deriv_le_of_lipschitz (x₀ := t) hUlip
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hu_int_eq : ∀ a b, ∫ s in a..b, u s = U b - U a := fun a b =>
    (hUlip.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hu_meas : Measurable u := measurable_deriv U
  have hu_ii : ∀ a b, IntervalIntegrable u volume a b := by
    intro a b
    refine (Measure.integrableOn_of_bounded (M := u_max) isCompact_uIcc.measure_lt_top.ne
      hu_meas.aestronglyMeasurable ?_).intervalIntegrable
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_mem t).1]
      exact (hu_mem t).2
  have hcf : Continuous (field n β γ 0) :=
    (continuous_field n β γ).comp (continuous_const.prodMk continuous_id)
  have hfX : ∀ a b, IntervalIntegrable (fun s => field n β γ (u s) (X s)) volume a b := by
    intro a b
    have h1 : IntervalIntegrable (fun s => field n β γ 0 (X s)) volume a b :=
      (hcf.comp hXc).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun s => u s • ctrlDir (X s)) volume a b :=
      (hu_ii a b).smul_continuousOn ((continuous_ctrlDir n).comp hXc).continuousOn
    have e : (fun s => field n β γ (u s) (X s)) =
        fun s => field n β γ 0 (X s) + u s • ctrlDir (X s) :=
      funext fun s => field_eq_add n β γ (u s) (X s)
    rw [e]
    exact h1.add h2
  have hXklip : ∀ k, LipschitzWith ⟨C, hC0⟩ (stopX (y k) (τ k)) := fun k =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, Real.dist_eq]
      exact (hadm k).norm_stopX_sub_le hn hβ hγ hu hε hS₀ hY₀ hYₙ b a
  have hcfX : Continuous fun s => field n β γ 0 (X s) := hcf.comp hXc
  have hcdX : Continuous fun s => ctrlDir (X s) := (continuous_ctrlDir n).comp hXc
  have hcfXk : ∀ k, Continuous fun s => field n β γ 0 (stopX (y k) (τ k) s) := fun k =>
    hcf.comp (hXklip k).continuous
  have hcdXk : ∀ k, Continuous fun s => ctrlDir (stopX (y k) (τ k) s) := fun k =>
    (continuous_ctrlDir n).comp (hXklip k).continuous
  -- The limit trajectory solves the equation before `Tl`.
  have heq_lt : ∀ t ∈ Ico 0 Tl, X t = x₀ + ∫ s in (0 : ℝ)..t, field n β γ (u s) (X s) := by
    intro t ht
    have htTm : t ∈ Icc 0 Tm := ⟨ht.1, ht.2.le.trans hTl.2⟩
    have hev : ∀ᶠ k in atTop, t < τ (φ k) := (tendsto_order.1 hτlim).1 t ht.2
    have hsub : ∀ s ∈ uIoc 0 t, s ∈ Icc 0 Tm := fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      exact ⟨hs.1.le, hs.2.trans htTm.2⟩
    have hvi : ∀ᶠ k in atTop, IntervalIntegrable (clampU u_max (v (φ k))) volume 0 t :=
      hev.mono fun k hk => intervalIntegrable_of_integrableOn
        (hadm (φ k)).isTraj.integrableOn_clampU ⟨le_rfl, (hτpos _).le⟩ ⟨ht.1, hk.le⟩
    have hkeq : ∀ᶠ k in atTop, stopX (y (φ k)) (τ (φ k)) t =
        x₀ + ((∫ s in (0 : ℝ)..t, field n β γ 0 (stopX (y (φ k)) (τ (φ k)) s)) +
          ∫ s in (0 : ℝ)..t,
            clampU u_max (v (φ k)) s • ctrlDir (stopX (y (φ k)) (τ (φ k)) s)) := by
      filter_upwards [hev, hvi] with k hk hvk
      have htk : t ∈ Icc 0 (τ (φ k)) := ⟨ht.1, hk.le⟩
      have htr := (hadm (φ k)).isTraj
      have hi1 : IntervalIntegrable (fun s => field n β γ 0 (stopX (y (φ k)) (τ (φ k)) s))
          volume 0 t := (hcfXk (φ k)).intervalIntegrable 0 t
      have hi2 : IntervalIntegrable (fun s => clampU u_max (v (φ k)) s •
          ctrlDir (stopX (y (φ k)) (τ (φ k)) s)) volume 0 t :=
        hvk.smul_continuousOn (hcdXk (φ k)).continuousOn
      rw [stopX_of_mem htk, htr.eq_clamp t htk, ← intervalIntegral.integral_add hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      simp only [stopX_of_mem (⟨hs.1, hs.2.trans hk.le⟩ : s ∈ Icc 0 (τ (φ k)))]
      exact field_eq_add n β γ _ _
    have hlim1 : Tendsto (fun k => ∫ s in (0 : ℝ)..t, field n β γ 0 (stopX (y (φ k)) (τ (φ k)) s))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, field n β γ 0 (X s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
        intervalIntegrable_const ?_
      · exact Eventually.of_forall fun k => (hcfXk (φ k)).aestronglyMeasurable
      · exact Eventually.of_forall fun k => ae_of_all _ fun s _ =>
          norm_field_le hβ hγ.le ⟨le_rfl, hu⟩ hM0 (hXb (φ k) s).1
      · exact ae_of_all _ fun s hs => (hcf.tendsto _).comp (hXlim s (hsub s hs))
    have hlim2 : Tendsto (fun k => ∫ s in (0 : ℝ)..t,
        clampU u_max (v (φ k)) s • ctrlDir (stopX (y (φ k)) (τ (φ k)) s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, u s • ctrlDir (X s))) := by
      rw [tendsto_pi_nhds]
      intro i
      have hl : (∫ s in (0 : ℝ)..t, u s • ctrlDir (X s)) i =
          ∫ s in (0 : ℝ)..t, u s * ctrlDir (X s) i := by
        rw [integral_apply ((hu_ii 0 t).smul_continuousOn hcdX.continuousOn)]
        rfl
      rw [hl]
      have hk_eq : ∀ᶠ k in atTop, (∫ s in (0 : ℝ)..t, clampU u_max (v (φ k)) s •
            ctrlDir (stopX (y (φ k)) (τ (φ k)) s)) i =
          (∫ s in (0 : ℝ)..t, clampU u_max (v (φ k)) s * ctrlDir (X s) i) +
            ∫ s in (0 : ℝ)..t, clampU u_max (v (φ k)) s *
              (ctrlDir (stopX (y (φ k)) (τ (φ k)) s) i - ctrlDir (X s) i) := by
        filter_upwards [hvi] with k hk
        have hc1 : Continuous fun s => ctrlDir (stopX (y (φ k)) (τ (φ k)) s) i :=
          ((continuous_apply i).comp (continuous_ctrlDir n)).comp (hXklip (φ k)).continuous
        have hc2 : Continuous fun s => ctrlDir (X s) i :=
          ((continuous_apply i).comp (continuous_ctrlDir n)).comp hXc
        have hc3 : Continuous fun s =>
            ctrlDir (stopX (y (φ k)) (τ (φ k)) s) i - ctrlDir (X s) i := hc1.sub hc2
        rw [integral_apply (hk.smul_continuousOn (hcdXk (φ k)).continuousOn),
          ← intervalIntegral.integral_add (hk.mul_continuousOn hc2.continuousOn)
            (hk.mul_continuousOn hc3.continuousOn)]
        congr 1
        ext s
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      refine Tendsto.congr' (hk_eq.mono fun k hk => hk.symm) ?_
      rw [← add_zero (∫ s in (0 : ℝ)..t, u s * ctrlDir (X s) i)]
      refine Tendsto.add ?_ ?_
      · have hφL : LipschitzWith ⟨C, hC0⟩ (fun s => ctrlDir (X s) i) :=
          LipschitzWith.of_dist_le_mul fun a b => by
            rw [Real.dist_eq]
            exact (abs_ctrlDir_sub_le _ _ i).trans (by
              rw [← dist_eq_norm]
              exact hXlip.dist_le_mul a b)
        refine tendsto_integral_mul_of_primitive (B := u_max * t)
          hφL.lipschitzOnWith.absolutelyContinuousOnInterval
          hUlip.lipschitzOnWith.absolutelyContinuousOnInterval hU0 hvi ?_ ?_
        · refine Eventually.of_forall fun k s hs => ?_
          have := abs_integral_clampU_le (v := v (φ k)) hu 0 s
          rw [sub_zero] at this
          rw [uIcc_of_le ht.1] at hs
          exact this.trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hs.1]; exact hs.2) hu)
        · intro s hs
          rw [uIcc_of_le ht.1] at hs
          refine (hUlim s ⟨hs.1, hs.2.trans htTm.2⟩).congr' ?_
          filter_upwards [hev] with k hk
          exact stopU_of_mem ⟨hs.1, hs.2.trans hk.le⟩
      · have h0 : Tendsto (fun k => ∫ s in (0 : ℝ)..t, clampU u_max (v (φ k)) s *
            (ctrlDir (stopX (y (φ k)) (τ (φ k)) s) i - ctrlDir (X s) i)) atTop
            (𝓝 (∫ s in (0 : ℝ)..t, (0 : ℝ))) := ?_
        · rwa [intervalIntegral.integral_zero] at h0
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => u_max * (2 * M)) ?_ ?_ intervalIntegrable_const ?_
        · filter_upwards [hvi] with k hk
          exact hk.def'.aestronglyMeasurable.mul
            (((((continuous_apply i).comp (continuous_ctrlDir n)).comp
              (hXklip (φ k)).continuous).sub
              (((continuous_apply i).comp (continuous_ctrlDir n)).comp hXc)).aestronglyMeasurable)
        · refine Eventually.of_forall fun k => ae_of_all _ fun s _ => ?_
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (clampU_mem (u := v (φ k)) hu s).1]
          refine mul_le_mul (clampU_mem hu s).2 ((abs_ctrlDir_sub_le _ _ i).trans ?_)
            (abs_nonneg _) hu
          calc ‖stopX (y (φ k)) (τ (φ k)) s - X s‖
              ≤ ‖stopX (y (φ k)) (τ (φ k)) s‖ + ‖X s‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hXb (φ k) s).1 (hXbd s).1
            _ = 2 * M := by ring
        · refine ae_of_all _ fun s hs => ?_
          have hd : Tendsto (fun k => ctrlDir (stopX (y (φ k)) (τ (φ k)) s) i - ctrlDir (X s) i)
              atTop (𝓝 0) := by
            have := ((((continuous_apply i).comp (continuous_ctrlDir n)).tendsto _).comp
              (hXlim s (hsub s hs))).sub_const (ctrlDir (X s) i)
            simpa using this
          refine squeeze_zero_norm (fun k => ?_) (by simpa using hd.norm.const_mul u_max)
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (clampU_mem (u := v (φ k)) hu s).1]
          exact mul_le_mul_of_nonneg_right (clampU_mem hu s).2 (norm_nonneg _)
    have hlim := (tendsto_const_nhds (x := x₀)).add (hlim1.add hlim2)
    have hX_t := tendsto_nhds_unique (hXlim t htTm) (hlim.congr' (hkeq.mono fun k hk => hk.symm))
    rw [hX_t, ← intervalIntegral.integral_add (hcfX.intervalIntegrable 0 t)
      ((hu_ii 0 t).smul_continuousOn hcdX.continuousOn)]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact (field_eq_add n β γ (u s) (X s)).symm
  -- Up to `Tl` included, by continuity.
  have hTl0 : 0 < Tl := by
    rcases hTl.1.eq_or_lt with h | h
    · exfalso
      rw [← h, hX0] at hXTl
      linarith
    · exact h
  have heq : ∀ t ∈ Icc 0 Tl, X t = x₀ + ∫ s in (0 : ℝ)..t, field n β γ (u s) (X s) := by
    have hcont : Continuous fun t => x₀ + ∫ s in (0 : ℝ)..t, field n β γ (u s) (X s) :=
      continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hfX a b) 0)
    exact Set.EqOn.of_subset_closure heq_lt hXc.continuousOn hcont.continuousOn
      Ico_subset_Icc_self (by rw [closure_Ico hTl0.ne])
  -- The first extinction time of the limit.
  set E : Set ℝ := {t | t ∈ Icc 0 Tl ∧ X t (Fin.last n) = ε} with hE
  have hEc : IsClosed E :=
    isClosed_Icc.inter (isClosed_eq ((continuous_apply _).comp hXc) continuous_const)
  have hEne : E.Nonempty := ⟨Tl, ⟨hTl.1, le_rfl⟩, hXTl⟩
  have hEbdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf E with hT
  have hTE : T ∈ E := hEc.csInf_mem hEne hEbdd
  have hT0 : 0 < T := by
    rcases hTE.1.1.eq_or_lt with h | h
    · exfalso
      have := hTE.2
      rw [← h, hX0] at this
      linarith
    · exact h
  have hTTl : T ≤ Tl := hTE.1.2
  have hleast : IsLeast {t : ℝ | 0 ≤ t ∧ X t (Fin.last n) = ε} T := by
    refine ⟨⟨hT0.le, hTE.2⟩, fun t ht => ?_⟩
    by_cases htl : t ≤ Tl
    · exact csInf_le hEbdd ⟨⟨ht.1, htl⟩, ht.2⟩
    · exact hTTl.trans (not_le.1 htl).le
  have hhc : Continuous fun t => β * X t 0 * X t (Fin.last n) := by
    have h0 : Continuous fun t => X t 0 := (continuous_apply 0).comp hXc
    have hl : Continuous fun t => X t (Fin.last n) := (continuous_apply _).comp hXc
    exact (continuous_const.mul h0).mul hl
  have hrc_ii : ∀ a b, IntervalIntegrable (fun t => runningCost n β A (u t) (X t)) volume a b :=
    fun a b => ((hu_ii a b).const_mul A).add (hhc.intervalIntegrable a b)
  have hadmX : IsAdmissible n β γ u_max A ε x₀ u X T :=
    ⟨hT0, (intervalIntegrable_iff_integrableOn_Icc_of_le hT0.le).1 (hu_ii 0 T),
      ae_of_all _ hu_mem, hXc.continuousOn, hX0, hfX 0 T,
      fun t ht => heq t ⟨ht.1, ht.2.trans hTTl⟩, hleast, hrc_ii 0 T⟩
  refine ⟨u, X, T, hadmX, ?_⟩
  -- Its cost is at most the limit of the costs.
  have hrc_nonneg : ∀ t, 0 ≤ runningCost n β A (u t) (X t) := fun t =>
    add_nonneg (mul_nonneg hA (hu_mem t).1)
      (mul_nonneg (mul_nonneg hβ (hXbd t).2.1) (hε.le.trans (hXbd t).2.2))
  have hle1 : cost n β A u X T ≤ cost n β A u X Tl :=
    intervalIntegral.integral_mono_interval le_rfl hT0.le hTTl
      (ae_of_all _ fun t => hrc_nonneg t) (hrc_ii 0 Tl)
  have hcostTl : cost n β A u X Tl =
      A * U Tl + ∫ t in (0 : ℝ)..Tl, β * X t 0 * X t (Fin.last n) := by
    unfold cost runningCost
    rw [intervalIntegral.integral_add ((hu_ii 0 Tl).const_mul A) (hhc.intervalIntegrable 0 Tl),
      intervalIntegral.integral_const_mul, hu_int_eq, hU0, sub_zero]
  have hhkc : ∀ k, Continuous fun t =>
      β * stopX (y k) (τ k) t 0 * stopX (y k) (τ k) t (Fin.last n) := by
    intro k
    have h0 : Continuous fun t => stopX (y k) (τ k) t 0 :=
      (continuous_apply 0).comp (hXklip k).continuous
    have hl : Continuous fun t => stopX (y k) (τ k) t (Fin.last n) :=
      (continuous_apply _).comp (hXklip k).continuous
    exact (continuous_const.mul h0).mul hl
  have hcost_k : ∀ k, cost n β A (v k) (y k) (τ k) = A * stopU u_max (v k) (τ k) (τ k) +
      ∫ t in (0 : ℝ)..τ k, β * stopX (y k) (τ k) t 0 * stopX (y k) (τ k) t (Fin.last n) := by
    intro k
    have htr := (hadm k).isTraj
    have hτk : τ k ∈ Icc 0 (τ k) := ⟨(hτpos k).le, le_rfl⟩
    unfold cost runningCost
    have hae : ∀ᵐ t, t ∈ uIoc 0 (τ k) →
        A * v k t + β * y k t 0 * y k t (Fin.last n) = A * clampU u_max (v k) t +
          β * stopX (y k) (τ k) t 0 * stopX (y k) (τ k) t (Fin.last n) := by
      have := (ae_restrict_iff' measurableSet_Icc).1 htr.clampU_ae
      filter_upwards [this] with t ht ht'
      rw [uIoc_of_le (hτpos k).le] at ht'
      have htI : t ∈ Icc 0 (τ k) := ⟨ht'.1.le, ht'.2⟩
      rw [ht htI, stopX_of_mem htI]
    have hvi : IntervalIntegrable (clampU u_max (v k)) volume 0 (τ k) :=
      intervalIntegrable_of_integrableOn htr.integrableOn_clampU ⟨le_rfl, (hτpos k).le⟩ hτk
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add (hvi.const_mul A)
      ((hhkc k).intervalIntegrable 0 (τ k)), intervalIntegral.integral_const_mul,
      stopU_of_mem hτk]
  have hbound_h : ∀ z : State n, ‖z‖ ≤ M → |β * z 0 * z (Fin.last n)| ≤ β * M ^ 2 := by
    intro z hz
    have hc : ∀ j, |z j| ≤ M := fun j => (Real.norm_eq_abs (z j) ▸ norm_le_pi_norm z j).trans hz
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hc 0) hβ) (hc _) (abs_nonneg _)
      (mul_nonneg hβ hM0)
  have hlim_cost : Tendsto (fun k => cost n β A (v (φ k)) (y (φ k)) (τ (φ k))) atTop
      (𝓝 (A * U Tl + ∫ t in (0 : ℝ)..Tl, β * X t 0 * X t (Fin.last n))) := by
    simp only [hcost_k]
    refine (hGτ1.const_mul A).add ?_
    have hsplit : ∀ k, (∫ t in (0 : ℝ)..τ (φ k),
        β * stopX (y (φ k)) (τ (φ k)) t 0 * stopX (y (φ k)) (τ (φ k)) t (Fin.last n)) =
        (∫ t in (0 : ℝ)..Tl,
          β * stopX (y (φ k)) (τ (φ k)) t 0 * stopX (y (φ k)) (τ (φ k)) t (Fin.last n)) +
        ∫ t in Tl..τ (φ k),
          β * stopX (y (φ k)) (τ (φ k)) t 0 * stopX (y (φ k)) (τ (φ k)) t (Fin.last n) :=
      fun k => (intervalIntegral.integral_add_adjacent_intervals
        ((hhkc (φ k)).intervalIntegrable _ _) ((hhkc (φ k)).intervalIntegrable _ _)).symm
    simp only [hsplit]
    rw [← add_zero (∫ t in (0 : ℝ)..Tl, β * X t 0 * X t (Fin.last n))]
    refine Tendsto.add ?_ ?_
    · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => β * M ^ 2) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun k => (hhkc (φ k)).aestronglyMeasurable
      · exact Eventually.of_forall fun k => ae_of_all _ fun t _ => by
          rw [Real.norm_eq_abs]
          exact hbound_h _ (hXb (φ k) t).1
      · refine ae_of_all _ fun t ht => ?_
        rw [uIoc_of_le hTl.1] at ht
        have htTm : t ∈ Icc 0 Tm := ⟨ht.1.le, ht.2.trans hTl.2⟩
        have hl := hXlim t htTm
        exact ((tendsto_const_nhds.mul ((continuous_apply 0).tendsto _ |>.comp hl)).mul
          ((continuous_apply _).tendsto _ |>.comp hl))
    · refine squeeze_zero_norm (a := fun k => β * M ^ 2 * |τ (φ k) - Tl|) (fun k => ?_) ?_
      · exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
          rw [Real.norm_eq_abs]
          exact hbound_h _ (hXb (φ k) t).1
      · have := ((hτlim.sub_const Tl).abs).const_mul (β * M ^ 2)
        simpa using this
  have hceq := tendsto_nhds_unique hlim_cost (hc.comp hφ.tendsto_atTop)
  calc cost n β A u X T ≤ cost n β A u X Tl := hle1
    _ = A * U Tl + ∫ t in (0 : ℝ)..Tl, β * X t 0 * X t (Fin.last n) := hcostTl
    _ = c := hceq

end Limit

private theorem IsAdmissible.cost_nonneg {n : ℕ} {β γ u_max A ε : ℝ} {x₀ : State n}
    {v : ℝ → ℝ} {y : ℝ → State n} {τ : ℝ} (h : IsAdmissible n β γ u_max A ε x₀ v y τ)
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hγ : 0 < γ) (hu : 0 ≤ u_max) (hA : 0 ≤ A) (hε : 0 < ε)
    (hS₀ : 0 ≤ x₀ 0)
    (hY₀ : ∀ i : Fin n, 0 ≤ x₀ i.succ - if i.val = 0 then 0 else x₀ i.castSucc)
    (hYₙ : ε < x₀ (Fin.last n)) : 0 ≤ cost n β A v y τ := by
  have hb := (h.bounds hn hβ hγ hu hε hS₀ hY₀ hYₙ).2
  refine intervalIntegral.integral_nonneg_of_ae_restrict h.1.le ?_
  have hmem := (ae_restrict_iff' measurableSet_Icc).1 h.2.2.1
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hmem] with t ht htI
  exact add_nonneg (mul_nonneg hA (ht htI).1)
    (mul_nonneg (mul_nonneg hβ (hb t htI).2.1) (hε.le.trans (hb t htI).2.2))

set_option linter.unusedVariables false in
/-- **Existence of an optimal isolation control for the Erlang SIR model.**
For a positive number of stages, positive transmission and recovery rates, nonnegative
isolation cost, `0 < ε < 1`, positive initial susceptibles, and ordered nonnegative cumulative
infectious populations with `Yₙ(0) > ε`, an admissible isolation control attains the minimum
against every admissible competitor, using each control's own trajectory and first extinction
time. The nonnegative finite bound `u_max` makes the control interval nonempty and includes
`u_max = 0`. The `L¹` formulation uses almost-everywhere bounds and integral trajectories;
finite attained extinction and integrability are explicit in `IsAdmissible`.

Source: L. Bolzoni, R. Della Marca and M. Groppi, "On the optimal control of SIR model with
Erlang-distributed infectious period: isolation strategies", Journal of Mathematical Biology
83 (2021), article 36, equations (1)–(8) and Theorem 1,
https://doi.org/10.1007/s00285-021-01668-1. -/
@[nolint unusedArguments] -- `hε_lt_one` keeps the source's `ε < 1`; the proof does not need it.
public theorem exists_optimal_isolation (n : ℕ) (β γ u_max A ε : ℝ) (x₀ : State n)
    (hn : 1 ≤ n) (hβ : 0 < β) (hγ : 0 < γ) (hu_max : 0 ≤ u_max) (hA : 0 ≤ A)
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1) (hS₀ : 0 < x₀ 0)
    (hY₀_nonneg : ∀ i : Fin n, 0 ≤ x₀ i.succ)
    (hY₀_ordered : Monotone (fun i : Fin n => x₀ i.succ))
    (hYₙ : ε < x₀ (Fin.last n)) :
    ∃ u : ℝ → ℝ, ∃ x : ℝ → State n, ∃ T : ℝ,
      IsAdmissible n β γ u_max A ε x₀ u x T ∧
        ∀ (v : ℝ → ℝ) (y : ℝ → State n) (τ : ℝ),
          IsAdmissible n β γ u_max A ε x₀ v y τ →
            cost n β A u x T ≤ cost n β A v y τ := by
  have hY₀ := stage_init hY₀_nonneg hY₀_ordered
  set S : Set ℝ :=
    {c | ∃ v y τ, IsAdmissible n β γ u_max A ε x₀ v y τ ∧ cost n β A v y τ = c} with hS
  obtain ⟨x0, T0, h0⟩ :=
    exists_admissible_zero A hn hβ.le hγ hu_max hε_pos hS₀.le hY₀_nonneg hY₀ hYₙ
  have hSne : S.Nonempty := ⟨_, _, _, _, h0, rfl⟩
  have hSbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro c ⟨v, y, τ, h, rfl⟩
    exact h.cost_nonneg hn hβ.le hγ hu_max hA hε_pos hS₀.le hY₀ hYₙ
  have hmin : ∀ k : ℕ, ∃ v y τ, IsAdmissible n β γ u_max A ε x₀ v y τ ∧
      cost n β A v y τ < sInf S + 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨c, ⟨v, y, τ, h, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) (Nat.one_div_pos_of_nat))
    exact ⟨v, y, τ, h, hlt⟩
  choose v y τ hadm hlt using hmin
  have hc : Filter.Tendsto (fun k => cost n β A (v k) (y k) (τ k)) Filter.atTop
      (nhds (sInf S)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => csInf_le hSbdd ⟨v k, y k, τ k, hadm k, rfl⟩) (fun k => (hlt k).le)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (sInf S)
  obtain ⟨u, x, T, hadmX, hle⟩ :=
    exists_admissible_le_of_tendsto hn hβ.le hγ hu_max hA hε_pos hS₀.le hY₀ hYₙ hadm hc
  exact ⟨u, x, T, hadmX, fun v' y' τ' h' =>
    hle.trans (csInf_le hSbdd ⟨v', y', τ', h', rfl⟩)⟩

end WantedExt.Biology.ErlangSIRIsolationWanted
