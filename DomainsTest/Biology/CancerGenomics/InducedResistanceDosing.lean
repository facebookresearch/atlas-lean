/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.InducedResistanceDosing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the induced-resistance dosing model

Concrete values of the vector fields, the boundary control, the singular-line coefficients and
the maximum-principle quantities, and positive and negative examples of admissible doses,
trajectories, time optimality, extremal lifts and the switching structure.
-/

open MeasureTheory Set Filter Topology Real
open Domains.Biology.CancerGenomics.InducedResistanceDosing

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.InducedResistanceDosing

/-- Parameters `ε = 0`, `α = 1`, `d = 1`, `p_r = 1/2`, `M = 2`, `V_c = 1/2`. -/
noncomputable def P₁ : Params where
  ε := 0
  α := 1
  d := 1
  pr := 1 / 2
  M := 2
  Vc := 1 / 2
  ε_nonneg := le_rfl
  α_nonneg := zero_le_one
  d_pos := one_pos
  pr_nonneg := by norm_num
  pr_lt_one := by norm_num
  M_pos := by norm_num
  Vc_pos := by norm_num
  Vc_lt := by norm_num

/-- Parameters `ε = 1/2`, `α = 1`, `d = 1`, `p_r = 0`, `M = 1`, `V_c = 1/4`. -/
noncomputable def P₂ : Params where
  ε := 1 / 2
  α := 1
  d := 1
  pr := 0
  M := 1
  Vc := 1 / 4
  ε_nonneg := by norm_num
  α_nonneg := zero_le_one
  d_pos := one_pos
  pr_nonneg := le_rfl
  pr_lt_one := one_pos
  M_pos := one_pos
  Vc_pos := by norm_num
  Vc_lt := by norm_num

/-- Parameters `ε = 1/10`, `α = 1/2`, `d = 2`, `p_r = 1/4`, `M = 1`, `V_c = 1/2`, with `α ≠ d`. -/
noncomputable def P₃ : Params where
  ε := 1 / 10
  α := 1 / 2
  d := 2
  pr := 1 / 4
  M := 1
  Vc := 1 / 2
  ε_nonneg := by norm_num
  α_nonneg := by norm_num
  d_pos := by norm_num
  pr_nonneg := by norm_num
  pr_lt_one := by norm_num
  M_pos := one_pos
  Vc_pos := by norm_num
  Vc_lt := by norm_num

/-! ### Vector fields and the boundary control -/

example : drift P₁ (1 / 4, 1 / 4) = (1 / 8, 1 / 16) := by
  simp only [drift, P₁, Prod.mk.injEq]
  norm_num

example : drift P₁ (1 / 4, 1 / 4) ≠ (1 / 8, 1 / 8) := by
  simp only [drift, P₁, ne_eq, Prod.mk.injEq]
  norm_num

example : doseField P₁ (1 / 4, 1 / 4) = (-1 / 2, 1 / 4) := by
  simp only [doseField, P₁, Prod.mk.injEq]
  norm_num

example : doseField P₁ (1 / 4, 1 / 4) ≠ (-1 / 4, 1 / 4) := by
  simp only [doseField, P₁, ne_eq, Prod.mk.injEq]
  norm_num

example : tumourVolume (1 / 4, 1 / 4) = 1 / 2 := by
  norm_num [tumourVolume]

example : tumourVolume (1 / 4, 1 / 4) ≠ 1 := by
  norm_num [tumourVolume]

example : ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ simplex := by
  norm_num [simplex]

example : ((1 : ℝ), (1 : ℝ)) ∉ simplex := by
  norm_num [simplex]

example : ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ preFailureRegion P₁ := by
  norm_num [preFailureRegion, P₁]

example : ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∉ preFailureRegion P₁ := by
  norm_num [preFailureRegion, P₁]

example : boundaryControl P₁ (1 / 4, 1 / 4) = 3 / 4 := by
  norm_num [boundaryControl, P₁]

example : boundaryControl P₁ (1 / 4, 1 / 4) ≠ 1 := by
  norm_num [boundaryControl, P₁]

/-- Lean's convention: the boundary control vanishes when `x₁ = 0`. -/
example : boundaryControl P₁ (0, 1 / 2) = 0 := by
  norm_num [boundaryControl, P₁]

example : lineA P₁ = 1 ∧ lineB P₁ = 1 ∧ lineC P₁ = 1 / 2 := by
  norm_num [lineA, lineB, lineC, P₁]

example : lineA P₁ ≠ 1 / 2 ∧ lineB P₁ ≠ 1 / 2 ∧ lineC P₁ ≠ 1 := by
  norm_num [lineA, lineB, lineC, P₁]

example : switchingFunction P₁ (1, 2) (1 / 4, 1 / 4) = 0 := by
  norm_num [switchingFunction, doseField, P₁]

example : switchingFunction P₁ (1, 0) (1 / 4, 1 / 4) ≠ 0 := by
  norm_num [switchingFunction, doseField, P₁]

example (v : ℝ) : hamiltonian P₁ 1 (1, 2) (1 / 4, 1 / 4) v = -3 / 4 := by
  norm_num [hamiltonian, switchingFunction, drift, doseField, P₁]

example : hamiltonian P₁ 1 (1, 0) (1 / 4, 1 / 4) 1 ≠ -3 / 4 := by
  norm_num [hamiltonian, switchingFunction, drift, doseField, P₁]

example : adjointRate P₁ (1 / 4, 1 / 4) 0 (1, 0) = (-1 / 4, 1 / 4) := by
  simp only [adjointRate, P₁, Prod.mk.injEq]
  norm_num

example : adjointRate P₁ (1 / 4, 1 / 4) 1 (1, 0) ≠ (-1 / 4, 1 / 4) := by
  simp only [adjointRate, P₁, ne_eq, Prod.mk.injEq]
  norm_num

/-! ### Distinct parameters and nonzero terms -/

example : doseField P₃ (1 / 4, 1 / 4) = (-5 / 8, 1 / 8) := by
  simp only [doseField, P₃, Prod.mk.injEq]
  norm_num

example : boundaryControl P₃ (1 / 4, 1 / 4) = 5 / 16 := by
  norm_num [boundaryControl, P₃]

example : lineA P₃ = 31 / 40 ∧ lineB P₃ = 7 / 8 ∧ lineC P₃ = 23 / 40 := by
  norm_num [lineA, lineB, lineC, P₃]

example : drift P₂ (1 / 4, 0) = (1 / 16, 1 / 8) := by
  simp only [drift, P₂, Prod.mk.injEq]
  norm_num

example : adjointRate P₁ (1 / 4, 1 / 4) 1 (0, 1) = (-7 / 8, -1 / 8) := by
  simp only [adjointRate, P₁, Prod.mk.injEq]
  norm_num

example : adjointRate P₃ (1 / 4, 1 / 4) 1 (0, 1) = (-43 / 80, -1 / 16) := by
  simp only [adjointRate, P₃, Prod.mk.injEq]
  norm_num

example : hamiltonian P₁ 0 (1, 0) (1 / 4, 1 / 4) 2 = -7 / 8 := by
  norm_num [hamiltonian, switchingFunction, drift, doseField, P₁]

/-! ### Admissible doses, trajectories and the critical volume -/

theorem isAdmissible_const {P : Params} {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ P.M) :
    IsAdmissible P fun _ => c :=
  ⟨measurable_const, fun _ => ⟨h0, hc⟩⟩

example : IsAdmissible P₁ fun _ => 1 :=
  isAdmissible_const zero_le_one (by norm_num [P₁])

example : ¬ IsAdmissible P₁ fun _ => 3 := by
  intro h
  have := (h.mem_Icc 0).2
  norm_num [P₁] at this

/-- The origin is an equilibrium: the constant state `0` is a trajectory of every dose. -/
theorem isTrajectory_zero (P : Params) (u : ℝ → ℝ) : IsTrajectory P u fun _ => (0, 0) where
  continuousOn := continuousOn_const
  fst_eq t _ := by simp [drift, doseField]
  snd_eq t _ := by simp [drift, doseField]

/-- A constant state off the equilibria is not a trajectory. -/
example : ¬ IsTrajectory P₁ (fun _ => 0) fun _ => ((1 : ℝ) / 4, (1 : ℝ) / 4) := by
  intro h
  have := h.fst_eq 1 zero_le_one
  norm_num [drift, doseField, P₁] at this

example : IsBelowCritical P₁ (fun _ => ((1 : ℝ) / 4, (1 : ℝ) / 4)) 1 := by
  intro t _
  norm_num [tumourVolume, P₁]

example : ¬ IsBelowCritical P₁ (fun _ => ((1 : ℝ), (0 : ℝ))) 0 := by
  intro h
  have := h 0 ⟨le_rfl, le_rfl⟩
  norm_num [tumourVolume, P₁] at this

/-! ### Time optimality -/

/-- From the origin, an equilibrium, the tumour never reaches `V_c`, so no failure time is
optimal. -/
example (T : ℝ) :
    ¬ IsTimeOptimal P₁ (0, 0) (fun _ => 0) (fun _ => ((0 : ℝ), (0 : ℝ))) T := by
  intro h
  have := h.le (fun _ => 0) (fun _ => (0, 0)) (T + 1) (isAdmissible_const le_rfl P₁.M_pos.le)
    (isTrajectory_zero P₁ _) rfl (fun t _ => by norm_num [tumourVolume, P₁])
  linarith

/-- The logistic curve `e^{t/2} / (1 + e^{t/2})`. -/
noncomputable def logistic (t : ℝ) : ℝ :=
  exp (t / 2) / (1 + exp (t / 2))

theorem hasDerivAt_logistic (t : ℝ) :
    HasDerivAt logistic (1 / 2 * (1 - logistic t) * logistic t) t := by
  have h1 : HasDerivAt (fun t => exp (t / 2)) (exp (t / 2) * (1 / 2)) t :=
    HasDerivAt.exp (HasDerivAt.div_const (hasDerivAt_id' t) 2)
  have hden : (1 + exp (t / 2)) ≠ 0 := by positivity
  have h := HasDerivAt.div h1 (HasDerivAt.add (hasDerivAt_const t (1 : ℝ)) h1) hden
  have key : logistic =
      (fun t => exp (t / 2)) / ((fun _ => (1 : ℝ)) + fun t => exp (t / 2)) := by
    funext s
    simp only [logistic, Pi.div_apply, Pi.add_apply]
  rw [key]
  convert h using 1
  simp only [Pi.div_apply, Pi.add_apply]
  field_simp
  ring

theorem continuous_logistic : Continuous logistic :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_logistic t).continuousAt

/-- On the resistant axis with `p_r = 1/2`, the logistic state is a trajectory of `u = 0`. -/
theorem isTrajectory_logistic :
    IsTrajectory P₁ (fun _ => 0) fun t => ((0 : ℝ), logistic t) where
  continuousOn := (continuous_const.prodMk continuous_logistic).continuousOn
  fst_eq t _ := by simp [drift, doseField]
  snd_eq t _ := by
    have e : (∫ s in (0 : ℝ)..t, ((drift P₁ ((0 : ℝ), logistic s)).2 +
        (fun _ => (0 : ℝ)) s * (doseField P₁ ((0 : ℝ), logistic s)).2)) =
        ∫ s in (0 : ℝ)..t, (1 / 2 * (1 - logistic s) * logistic s) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [drift, doseField, P₁]
      ring
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_logistic s)
      (by have := continuous_logistic; apply Continuous.intervalIntegrable; fun_prop)]
    ring

/-- From `(0, V_c)` on the resistant axis the tumour exceeds `V_c` at once, so the failure
time `0` is optimal. -/
theorem isTimeOptimal_logistic :
    IsTimeOptimal P₁ (0, 1 / 2) (fun _ => 0) (fun t => ((0 : ℝ), logistic t)) 0 := by
  have hl0 : logistic 0 = 1 / 2 := by norm_num [logistic]
  refine ⟨isAdmissible_const le_rfl P₁.M_pos.le, isTrajectory_logistic, by simp [hl0], le_rfl,
    fun t ht => ?_, fun v y S hv hy hy0 hS => ?_⟩
  · rw [le_antisymm ht.2 ht.1]
    norm_num [tumourVolume, hl0, P₁]
  · by_contra hS0
    have hSpos : 0 < S := lt_of_not_ge hS0
    have hy1 : ∀ t, 0 ≤ t → (y t).1 = 0 := fun t ht =>
      hy.fst_eq_zero hv (by rw [hy0]) ht
    have hy20 : (y 0).2 = 1 / 2 := by rw [hy0]
    have hyle : ∀ t ∈ Icc 0 S, (y t).2 ≤ 1 / 2 := fun t ht => by
      have := hS t ht
      simp only [tumourVolume, hy1 t ht.1, zero_add, P₁] at this
      exact this
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1
      (hy.continuousOn 0 (mem_Ici.2 le_rfl)) (1 / 4) (by norm_num)
    set δ' := min (δ / 2) S with hδ'
    have hδ'pos : 0 < δ' := lt_min (by linarith) hSpos
    have hδ'S : δ' ≤ S := min_le_right _ _
    have hδ'δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hlow : ∀ t ∈ Icc 0 δ', 1 / 4 < (y t).2 := fun t ht => by
      have h := hclose (mem_Ici.2 ht.1) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [ht.2])
      have h2 : dist (y t).2 (y 0).2 < 1 / 4 :=
        lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) h
      rw [Real.dist_eq, hy20] at h2
      linarith [(abs_lt.1 h2).1]
    have hcont : ContinuousOn (fun s => 1 / 2 * (1 - (y s).2) * (y s).2) (uIcc 0 δ') := by
      have : ContinuousOn y (uIcc 0 δ') :=
        hy.continuousOn.mono (by rw [uIcc_of_le hδ'pos.le]; exact Icc_subset_Ici_self)
      fun_prop
    have hpos : 0 < ∫ s in (0 : ℝ)..δ', (1 / 2 * (1 - (y s).2) * (y s).2) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable
        (fun s hs => ?_) hδ'pos
      have h1 := hlow s (Ioo_subset_Icc_self hs)
      have h2 := hyle s ⟨hs.1.le, hs.2.le.trans hδ'S⟩
      have : 0 < 1 - (y s).2 := by linarith
      positivity
    have he := hy.snd_eq δ' hδ'pos.le
    have e : (∫ s in (0 : ℝ)..δ', ((drift P₁ (y s)).2 + v s * (doseField P₁ (y s)).2)) =
        ∫ s in (0 : ℝ)..δ', (1 / 2 * (1 - (y s).2) * (y s).2) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by
        rw [uIcc_of_le hδ'pos.le] at hs
        exact hs.1
      simp only [drift, doseField, hy1 s hs0, P₁]
      ring
    rw [e, hy20] at he
    linarith [hyle δ' ⟨hδ'pos.le, hδ'S⟩]

/-! ### Extremal lifts -/

/-- At the origin with `u = 0`, `p = (1/2, -1/2)` is constant under the adjoint equation and
gives an abnormal extremal lift (`p₀ = 0`). -/
theorem isExtremalLift_origin :
    IsExtremalLift P₂ (fun _ => 0) (fun _ => ((0 : ℝ), (0 : ℝ))) 1 0
      (fun _ => ((1 : ℝ) / 2, (-1 : ℝ) / 2)) where
  p₀_nonneg := le_rfl
  continuousOn := continuousOn_const
  fst_eq t _ := by
    simp only [adjointRate, P₂]
    norm_num
  snd_eq t _ := by
    simp only [adjointRate, P₂]
    norm_num
  ne_zero t _ := Or.inr (by norm_num [Prod.ext_iff])
  minimizes := ae_of_all _ fun t v _ => by
    norm_num [hamiltonian, switchingFunction, drift, doseField]
  hamiltonian_eq_zero := ae_of_all _ fun t => by
    norm_num [hamiltonian, switchingFunction, drift, doseField]

/-- With `p₀ = 1` the Hamiltonian is `-1` along the same curve, so it is no extremal lift. -/
example :
    ¬ IsExtremalLift P₂ (fun _ => 0) (fun _ => ((0 : ℝ), (0 : ℝ))) 1 1
      (fun _ => ((1 : ℝ) / 2, (-1 : ℝ) / 2)) := by
  intro h
  have hH := h.hamiltonian_eq_zero
  simp only [hamiltonian, switchingFunction, drift, doseField] at hH
  have h2 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), False := hH.mono fun t ht => by
    norm_num at ht
  have := ae_iff.1 h2
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.ofReal_eq_zero] at this
  norm_num at this

/-- `p = (1, 0)` does not solve the adjoint equation at the origin. -/
example :
    ¬ IsExtremalLift P₂ (fun _ => 0) (fun _ => ((0 : ℝ), (0 : ℝ))) 1 0
      (fun _ => ((1 : ℝ), (0 : ℝ))) := by
  intro h
  have := h.fst_eq 1 ⟨zero_le_one, le_rfl⟩
  norm_num [adjointRate, P₂] at this

/-! ### The switching structure -/

/-- A maximal dose throughout is the structure `Y` (`n = 0`, no boundary arc). -/
example (x : ℝ → ℝ × ℝ) : HasSwitchingStructure P₁ (fun _ => 2) x 1 := by
  refine ⟨0, fun k => if k ≤ 1 then 0 else 1, fun i j hij => ?_, by simp, by simp,
    fun k hk => absurd hk (Nat.not_lt_zero k), ae_of_all _ fun t ht => ?_, fun t ht => ?_,
    ae_of_all _ fun t _ => by simp [P₁]⟩
  · simp only
    split_ifs <;> first | (exfalso; omega) | norm_num
  · simp at ht
  · simp at ht

private theorem le_of_ae_false {a b : ℝ} (h : ∀ᵐ t, t ∈ Ioo a b → False) : b ≤ a := by
  by_contra hab
  rw [ae_iff] at h
  have hsub : Ioo a b ⊆ {t | ¬ (t ∈ Ioo a b → False)} := fun t ht => by simpa using ht
  have := measure_mono_null hsub h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  exact hab (by linarith)

/-- A dose that never equals `0` or `M`, and never equals `u_p` at a state on the critical line,
has no switching structure on `[0, T]` with `T > 0`. -/
private theorem not_hasSwitchingStructure {P : Params} {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T : ℝ}
    (hT : 0 < T) (hM : ∀ t, u t ≠ P.M) (h0 : ∀ t, u t ≠ 0)
    (hp : ∀ t, u t ≠ boundaryControl P (x t) ∨ tumourVolume (x t) ≠ P.Vc) :
    ¬ HasSwitchingStructure P u x T := by
  rintro ⟨n, τ, hτ, hτ0, hτT, harcs, hpa, hvol, hY⟩
  have step : ∀ i ≤ 2 * n + 1, τ (i + 1) ≤ τ i := by
    intro i hi
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases lt_or_ge k n with hk | hk
      · refine le_of_ae_false ?_
        filter_upwards [(harcs k hk).1] with t ht hmem
        exact hM t (ht (by rwa [show k + k = 2 * k by ring] at hmem))
      · have hk' : k = n := by omega
        subst hk'
        refine le_of_ae_false ?_
        filter_upwards [hpa] with t ht hmem
        have hmem' : t ∈ Ioo (τ (2 * k)) (τ (2 * k + 1)) := by
          rwa [show k + k = 2 * k by ring] at hmem
        rcases hp t with h | h
        · exact h (ht hmem')
        · exact h (hvol t hmem')
    · rcases lt_or_ge k n with hk | hk
      · refine le_of_ae_false ?_
        filter_upwards [(harcs k hk).2] with t ht hmem
        exact h0 t (ht (by rwa [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at hmem))
      · have hk' : k = n := by omega
        subst hk'
        refine le_of_ae_false ?_
        filter_upwards [hY] with t ht hmem
        exact hM t (ht (by rwa [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at hmem))
  have hall : ∀ i ≤ 2 * n + 2, τ i ≤ τ 0 := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (step i (by omega)).trans (ih (by omega))
  have := hall (2 * n + 2) le_rfl
  rw [hτT, hτ0] at this
  linarith

/-- On the critical line at `(1/4, 1/4)`, where `u_p = 3/4`, holding `u_p` on `[0, 1]` is the
structure `u_p` (`n = 0`, no final maximal-dose arc). -/
example : HasSwitchingStructure P₁ (fun _ => 3 / 4) (fun _ => ((1 : ℝ) / 4, (1 : ℝ) / 4)) 1 := by
  refine ⟨0, fun k => if k = 0 then 0 else 1, fun i j hij => ?_, by simp, by simp,
    fun k hk => absurd hk (Nat.not_lt_zero k), ae_of_all _ fun t _ => ?_, fun t _ => ?_,
    ae_of_all _ fun t ht => ?_⟩
  · simp only
    split_ifs <;> first | (exfalso; omega) | norm_num
  · norm_num [boundaryControl, P₁]
  · norm_num [tumourVolume, P₁]
  · simp at ht

/-- A constant dose `1`, neither `0` nor `M = 2` nor `u_p(0, 0) = 0`, has no switching structure
on `[0, 1]`. -/
example : ¬ HasSwitchingStructure P₁ (fun _ => 1) (fun _ => ((0 : ℝ), (0 : ℝ))) 1 :=
  not_hasSwitchingStructure one_pos (fun _ => by norm_num [P₁]) (fun _ => by norm_num)
    (fun _ => Or.inl (by norm_num [boundaryControl]))

/-- On the critical line at `(1/4, 1/4)`, where `u_p = 3/4`, the constant dose `1` has no
switching structure on `[0, 1]`. -/
example : ¬ HasSwitchingStructure P₁ (fun _ => 1) (fun _ => ((1 : ℝ) / 4, (1 : ℝ) / 4)) 1 :=
  not_hasSwitchingStructure one_pos (fun _ => by norm_num [P₁]) (fun _ => by norm_num)
    (fun _ => Or.inl (by norm_num [boundaryControl, P₁]))

example : boundaryControl P₁ (1 / 8, 1 / 8) = 9 / 8 := by
  norm_num [boundaryControl, P₁]

/-- At `(1/8, 1/8)` the dose `9/8` equals `u_p`, but the state is off the critical line, so the
constant dose `9/8` has no switching structure on `[0, 1]`. -/
example : ¬ HasSwitchingStructure P₁ (fun _ => 9 / 8) (fun _ => ((1 : ℝ) / 8, (1 : ℝ) / 8)) 1 :=
  not_hasSwitchingStructure one_pos (fun _ => by norm_num [P₁]) (fun _ => by norm_num)
    (fun _ => Or.inr (by norm_num [tumourVolume, P₁]))

end DomainsTest.Biology.CancerGenomics.InducedResistanceDosing
