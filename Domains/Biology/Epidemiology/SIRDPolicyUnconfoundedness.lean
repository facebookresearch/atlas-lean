/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Unconfoundedness and ATT identification under stochastic SIRD dynamics

This module proves `sird_policy_unconfoundedness_and_att`, with the statement and docstring that
the wanted statement of the same full name had, and holds `stateHistory`, which the statement
uses, moved here from that wanted module under its full name. The hypotheses `hNpos`,
`hu_integrable` and `hmean_zero`, which the proof does not use, are named `_hNpos`,
`_hu_integrable` and `_hmean_zero`, and the docstring says why. The conditional independence
of the shocks already gives that the law of the next state given the treatment and the whole
history depends on the history only through the latest state, so neither the positivity of `N`,
the integrability of the shocks nor their conditional mean-zero property is needed.

## Proof

1. The three recurrences and the conservation of the population say that, almost surely,
   `F t = stepMap (F (t - 1)) + shockMap (u t)` (`step_eq`).
2. The conditional independence of `u t` from `(D, F 1, …, F (t - 2))` given `F (t - 1)` says that
   the conditional law of `u t` given `(F (t - 1), D, F 1, …, F (t - 2))` is its conditional law
   given `F (t - 1)` (`condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight`). Hence the conditional
   mean of a function of `F t` given the treatment and the history up to period `t - 1` is a
   function of `F (t - 1)` alone (`markov_step`), and iterating by the tower property, for
   `t ≥ a` the conditional mean of a function of `F t` given the treatment and `F (a - 1)` is a
   function `Ψ` of `F (a - 1)` alone (`markov_iter`).
3. Under each group law, the conditional mean given the pre-policy state is then `Ψ` of the
   pre-policy state (`group_condExp`). An almost sure equality of two functions of the
   pre-policy state under the untreated law holds under the treated law, because the propensity
   score is at most `1 - ε` (`ac_overlap`). This gives the first claim (`unconf_one`).
4. The mean of the untreated conditional mean `m₀` under the treated law is the mean of `C₀`, by
   the first claim and the tower property. The residual of `m₀` is orthogonal to bounded
   functions of the pre-policy state (`resid_identity`, `integral_pre_mul`), so the untreated part
   of the weighted residual has mean zero, and the treated part is the mean of `C₁ - C₀` under the
   treated law (`att_identity`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.SIRDPolicyUnconfoundednessWanted

/-- The untreated states in periods `1, …, k`, including the empty history when `k = 0`. -/
def stateHistory {Ω : Type*} (F : ℕ → Ω → Fin 4 → ℝ) (k : ℕ) (ω : Ω) :
    Fin k → Fin 4 → ℝ :=
  fun j => F (j.val + 1) ω

section Groups

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit mΩ [IsProbabilityMeasure μ] in
private theorem compl_true (D : Ω → Bool) : (D ⁻¹' {true})ᶜ = D ⁻¹' {false} := by
  ext ω
  simp

omit [IsProbabilityMeasure μ] in
private theorem integrable_cond {f : Ω → ℝ} (hf : Integrable f μ) {s : Set Ω} (hs : μ s ≠ 0) :
    Integrable f (μ[|s]) := by
  unfold ProbabilityTheory.cond
  exact hf.restrict.smul_measure (ENNReal.inv_ne_top.2 hs)

/-- The mass of the treated part of an event determined by the pre-policy state is at most
`1 - ε` times the mass of the event, because the propensity score is at most `1 - ε`. -/
private theorem mass_bound {D : Ω → Bool} (hD : Measurable D) {Fpre : Ω → Fin 4 → ℝ}
    (hFpre : Measurable Fpre) {p : (Fin 4 → ℝ) → ℝ}
    (hpropensity : (fun ω => p (Fpre ω)) =ᵐ[μ]
      μ[(fun ω => if D ω then (1 : ℝ) else 0) | MeasurableSpace.comap Fpre inferInstance])
    {ε : ℝ} (hoverlap : ∀ᵐ ω ∂μ, p (Fpre ω) < 1 - ε) {Z : Set Ω}
    (hZ : MeasurableSet[MeasurableSpace.comap Fpre inferInstance] Z) :
    μ.real (Z ∩ D ⁻¹' {true}) ≤ (1 - ε) * μ.real Z := by
  have hm : MeasurableSpace.comap Fpre inferInstance ≤ mΩ := hFpre.comap_le
  have hZ' : MeasurableSet Z := hm Z hZ
  have hG : MeasurableSet (D ⁻¹' {true}) := hD (measurableSet_singleton true)
  have hdd : (fun ω => if D ω then (1 : ℝ) else 0) =
      (D ⁻¹' {true}).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : D ω = true <;> simp [h]
  have hdd_int : Integrable (fun ω => if D ω then (1 : ℝ) else 0) μ := by
    rw [hdd]
    exact (integrable_const (1 : ℝ)).indicator hG
  have h1 := setIntegral_condExp hm hdd_int hZ
  have h2 : ∫ x in Z, (if D x then (1 : ℝ) else 0) ∂μ = μ.real (Z ∩ D ⁻¹' {true}) := by
    rw [hdd, setIntegral_indicator hG, setIntegral_const]
    simp
  have hpint : Integrable (fun ω => p (Fpre ω)) μ := integrable_condExp.congr hpropensity.symm
  have h3 : ∫ x in Z, p (Fpre x) ∂μ = ∫ x in Z, (μ[(fun ω => if D ω then (1 : ℝ) else 0) |
      MeasurableSpace.comap Fpre inferInstance]) x ∂μ :=
    setIntegral_congr_ae hZ' (hpropensity.mono fun ω h _ => h)
  have h4 : ∫ x in Z, p (Fpre x) ∂μ ≤ ∫ x in Z, (1 - ε) ∂μ :=
    setIntegral_mono_ae hpint.integrableOn (integrable_const _).integrableOn
      (hoverlap.mono fun ω h => h.le)
  rw [setIntegral_const] at h4
  simp only [smul_eq_mul] at h4
  rw [← h2, ← h1, ← h3]
  linarith [mul_comm (μ.real Z) (1 - ε)]

omit [IsProbabilityMeasure μ] in
private theorem measure_group_ne_zero_true {D : Ω → Bool} {ε : ℝ}
    (htreated : ε < μ.real (D ⁻¹' {true})) (hε : 0 < ε) : μ (D ⁻¹' {true}) ≠ 0 := by
  intro h
  have : μ.real (D ⁻¹' {true}) = 0 := by simp [measureReal_def, h]
  linarith

private theorem measure_group_ne_zero_false {D : Ω → Bool} (hD : Measurable D)
    {Fpre : Ω → Fin 4 → ℝ} (hFpre : Measurable Fpre) {p : (Fin 4 → ℝ) → ℝ}
    (hpropensity : (fun ω => p (Fpre ω)) =ᵐ[μ]
      μ[(fun ω => if D ω then (1 : ℝ) else 0) | MeasurableSpace.comap Fpre inferInstance])
    {ε : ℝ} (hε : 0 < ε) (hoverlap : ∀ᵐ ω ∂μ, p (Fpre ω) < 1 - ε) :
    μ (D ⁻¹' {false}) ≠ 0 := by
  intro h
  have hG : MeasurableSet (D ⁻¹' {true}) := hD (measurableSet_singleton true)
  have hb := mass_bound hD hFpre hpropensity hoverlap (Z := Set.univ) MeasurableSet.univ
  have h0 : μ.real (D ⁻¹' {false}) = 0 := by simp [measureReal_def, h]
  have h1 : μ.real (D ⁻¹' {true}) = 1 := by
    have := measureReal_add_measureReal_compl (μ := μ) hG
    rw [compl_true, h0] at this
    simpa using this
  simp only [Set.univ_inter, probReal_univ, mul_one] at hb
  linarith



/-- An event determined by the pre-policy state that is null for the untreated law is null for
the treated law: the propensity score is bounded away from `1`. -/
private theorem ac_overlap {D : Ω → Bool} (hD : Measurable D) {Fpre : Ω → Fin 4 → ℝ}
    (hFpre : Measurable Fpre) {p : (Fin 4 → ℝ) → ℝ}
    (hpropensity : (fun ω => p (Fpre ω)) =ᵐ[μ]
      μ[(fun ω => if D ω then (1 : ℝ) else 0) | MeasurableSpace.comap Fpre inferInstance])
    {ε : ℝ} (hε : 0 < ε) (hoverlap : ∀ᵐ ω ∂μ, p (Fpre ω) < 1 - ε)
    {f g : Ω → ℝ} (hf : StronglyMeasurable[MeasurableSpace.comap Fpre inferInstance] f)
    (hg : StronglyMeasurable[MeasurableSpace.comap Fpre inferInstance] g)
    (h : f =ᵐ[μ[|D ⁻¹' {false}]] g) : f =ᵐ[μ[|D ⁻¹' {true}]] g := by
  have hm : MeasurableSpace.comap Fpre inferInstance ≤ mΩ := hFpre.comap_le
  have hG : MeasurableSet (D ⁻¹' {true}) := hD (measurableSet_singleton true)
  have hG' : MeasurableSet (D ⁻¹' {false}) := hD (measurableSet_singleton false)
  set Z : Set Ω := {ω | ¬ f ω = g ω} with hZdef
  have hZm : MeasurableSet[MeasurableSpace.comap Fpre inferInstance] Z :=
    (measurableSet_eq_fun (m := MeasurableSpace.comap Fpre inferInstance)
      hf.measurable hg.measurable).compl
  have hZ : MeasurableSet Z := hm Z hZm
  have h0 : (μ[|D ⁻¹' {false}]) Z = 0 := h
  rw [ProbabilityTheory.cond_apply hG' μ Z] at h0
  have hne : (μ (D ⁻¹' {false}))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top μ _)
  have h1 : μ (D ⁻¹' {false} ∩ Z) = 0 := by
    rcases mul_eq_zero.1 h0 with h' | h'
    · exact absurd h' hne
    · exact h'
  have h2 : μ.real (Z ∩ D ⁻¹' {false}) = 0 := by
    rw [Set.inter_comm, measureReal_def, h1]; simp
  have hb := mass_bound hD hFpre hpropensity hoverlap hZm
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := Z) hG
  have hdiff : Z \ D ⁻¹' {true} = Z ∩ D ⁻¹' {false} := by
    ext ω; simp
  rw [hdiff, h2, add_zero] at hsplit
  have hZ0 : μ.real Z = 0 := by nlinarith [measureReal_nonneg (μ := μ) (s := Z)]
  have hZ1 : μ Z = 0 := by
    have := (measureReal_eq_zero_iff (μ := μ)).1 hZ0
    exact this
  have : (μ[|D ⁻¹' {true}]) Z = 0 := by
    rw [ProbabilityTheory.cond_apply hG μ Z]
    have : μ (D ⁻¹' {true} ∩ Z) = 0 := measure_mono_null Set.inter_subset_right hZ1
    simp [this]
  exact this

/-- The overlap hypotheses on the treatment and the pre-policy state. -/
private structure Overlap (μ : Measure Ω) (D : Ω → Bool) (Fpre : Ω → Fin 4 → ℝ)
    (p : (Fin 4 → ℝ) → ℝ) (ε : ℝ) : Prop where
  hD : Measurable D
  hFpre : Measurable Fpre
  hpropensity : (fun ω => p (Fpre ω)) =ᵐ[μ]
    μ[(fun ω => if D ω then (1 : ℝ) else 0) | MeasurableSpace.comap Fpre inferInstance]
  hε : 0 < ε
  hoverlap : ∀ᵐ ω ∂μ, p (Fpre ω) < 1 - ε
  htreated : ε < μ.real (D ⁻¹' {true})

variable {D : Ω → Bool} {Fpre : Ω → Fin 4 → ℝ} {p : (Fin 4 → ℝ) → ℝ} {ε : ℝ}

private theorem Overlap.prob_true (O : Overlap μ D Fpre p ε) :
    IsProbabilityMeasure (μ[|D ⁻¹' {true}]) :=
  ProbabilityTheory.cond_isProbabilityMeasure (measure_group_ne_zero_true O.htreated O.hε)

private theorem Overlap.prob_false (O : Overlap μ D Fpre p ε) :
    IsProbabilityMeasure (μ[|D ⁻¹' {false}]) :=
  ProbabilityTheory.cond_isProbabilityMeasure
    (measure_group_ne_zero_false O.hD O.hFpre O.hpropensity O.hε O.hoverlap)

private theorem condExp_eq_self_of_ae {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (ν : @Measure Ω mΩ) [IsFiniteMeasure ν] {f ĝ : Ω → ℝ} (hĝ : StronglyMeasurable[m] ĝ)
    (hfg : f =ᵐ[ν] ĝ)
    (hint : Integrable f ν) : ν[f | m] =ᵐ[ν] ĝ := by
  refine (condExp_congr_ae hfg).trans ?_
  exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hĝ (hint.congr hfg))

/-- The conditional means of `C s` given the pre-policy state agree between the groups, for
`s = a - 1` as well, where `C (a - 1)` is a function of the pre-policy state. -/
private theorem condExp_groups_eq (O : Overlap μ D Fpre p ε) {a T : ℕ} (C : ℕ → Ω → ℝ)
    (hCint : ∀ s, a - 1 ≤ s → s ≤ T → Integrable (C s) μ) (hpre : a - 1 ≤ T)
    (hpre' : ∃ ĝ : Ω → ℝ, StronglyMeasurable[MeasurableSpace.comap Fpre inferInstance] ĝ ∧
      C (a - 1) =ᵐ[μ] ĝ)
    (hident : ∀ s, a ≤ s → s ≤ T →
      (μ[|D ⁻¹' {true}])[C s | MeasurableSpace.comap Fpre inferInstance] =ᵐ[μ[|D ⁻¹' {true}]]
        (μ[|D ⁻¹' {false}])[C s | MeasurableSpace.comap Fpre inferInstance]) :
    ∀ s, a - 1 ≤ s → s ≤ T →
      (μ[|D ⁻¹' {true}])[C s | MeasurableSpace.comap Fpre inferInstance] =ᵐ[μ[|D ⁻¹' {true}]]
        (μ[|D ⁻¹' {false}])[C s | MeasurableSpace.comap Fpre inferInstance] := by
  intro s hs hsT
  have hm : MeasurableSpace.comap Fpre inferInstance ≤ mΩ := O.hFpre.comap_le
  have := O.prob_true
  have := O.prob_false
  by_cases has : a ≤ s
  · exact hident s has hsT
  · have hsa : s = a - 1 := by omega
    subst hsa
    obtain ⟨ĝ, hĝ, hCg⟩ := hpre'
    have hint : Integrable (C (a - 1)) μ := hCint _ le_rfl hpre
    have hac₁ : μ[|D ⁻¹' {true}] ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
    have hac₀ : μ[|D ⁻¹' {false}] ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
    have h1 := condExp_eq_self_of_ae hm (μ[|D ⁻¹' {true}]) hĝ (hac₁.ae_le hCg)
      (integrable_cond hint (measure_group_ne_zero_true O.htreated O.hε))
    have h0 := condExp_eq_self_of_ae hm (μ[|D ⁻¹' {false}]) hĝ (hac₀.ae_le hCg)
      (integrable_cond hint
        (measure_group_ne_zero_false O.hD O.hFpre O.hpropensity O.hε O.hoverlap))
    have h0' : (μ[|D ⁻¹' {false}])[C (a - 1) | MeasurableSpace.comap Fpre inferInstance]
        =ᵐ[μ[|D ⁻¹' {true}]] ĝ :=
      ac_overlap O.hD O.hFpre O.hpropensity O.hε O.hoverlap stronglyMeasurable_condExp hĝ h0
    exact h1.trans h0'.symm



/-! ### The stochastic SIRD recurrences as a one-step map -/

/-- The deterministic part of one step of the stochastic SIRD recurrences, in the coordinates
susceptible, infected, recovered, dead, with the population `x 0 + x 1 + x 2 + x 3`. -/
private noncomputable def stepMap (β lam γ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 - β * (x 1 / (x 0 + x 1 + x 2 + x 3)) * x 0,
    x 1 + β * (x 1 / (x 0 + x 1 + x 2 + x 3)) * x 0 - lam * x 1 - γ * x 1,
    x 2 + lam * x 1, x 3 + γ * x 1]

/-- The effect of the shock `(u⁰, u¹, u²)` on the state. -/
private def shockMap (v : Fin 3 → ℝ) : Fin 4 → ℝ := ![-v 0, v 0 - v 1 - v 2, v 1, v 2]

omit mΩ [IsProbabilityMeasure μ] in
private theorem measurable_stepMap (β lam γ : ℝ) : Measurable (stepMap β lam γ) := by
  refine measurable_pi_iff.2 fun j => ?_
  fin_cases j
  · simp only [stepMap, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
  · simp only [stepMap, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  · simp only [stepMap, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]; fun_prop
  · simp only [stepMap, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]; fun_prop

omit mΩ [IsProbabilityMeasure μ] in
private theorem measurable_shockMap : Measurable shockMap := by
  refine measurable_pi_iff.2 fun j => ?_
  fin_cases j
  · simp only [shockMap, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, measurable_neg_iff]
    fun_prop
  · simp only [shockMap, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  · simp only [shockMap, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]; fun_prop
  · simp only [shockMap, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]; fun_prop

omit mΩ [IsProbabilityMeasure μ] in
/-- Pointwise: the three recurrences and the conservation of the population say that the state is
the step map of the previous state plus the effect of the shock. -/
private theorem step_eq {N β lam γ : ℝ} {x y : Fin 4 → ℝ} {v : Fin 3 → ℝ}
    (hx : N = x 0 + x 1 + x 2 + x 3) (hy : N = y 0 + y 1 + y 2 + y 3)
    (hinf : y 1 = x 1 + β * (x 1 / N) * x 0 + v 0 - (y 2 - x 2) - (y 3 - x 3))
    (hrec : y 2 = x 2 + lam * x 1 + v 1) (hdead : y 3 = x 3 + γ * x 1 + v 2) :
    y = stepMap β lam γ x + shockMap v := by
  subst hx
  funext j
  simp only [stepMap, shockMap, Pi.add_apply]
  fin_cases j
  · simp
    linarith
  · simp
    linarith
  · simp
    linarith
  · simp
    linarith


/-! ### The Markov step -/

/-- The state of period `k - 1`, paired with the treatment and the states of periods
`1, …, k - 2`. -/
private abbrev pastOf (F : ℕ → Ω → Fin 4 → ℝ) (D : Ω → Bool) (k : ℕ) (ω : Ω) :
    (Fin 4 → ℝ) × (Bool × (Fin (k - 2) → Fin 4 → ℝ)) :=
  (F (k - 1) ω, (D ω, stateHistory F (k - 2) ω))

omit [IsProbabilityMeasure μ] in
private theorem measurable_stateHistory {F : ℕ → Ω → Fin 4 → ℝ} {k : ℕ}
    (hF : ∀ j, j < k → Measurable (F (j + 1))) : Measurable (stateHistory F k) :=
  measurable_pi_iff.2 fun j => hF j.val j.isLt

/-- One step of the Markov property: the conditional mean of a function of the state of period
`k` given the treatment and the history up to period `k - 1` is a function of the state of period
`k - 1` alone. The function is the mean of the next state under the conditional law of the
shocks given the state of period `k - 1`, which by conditional independence is also their
conditional law given the whole past. -/
private theorem markov_step [StandardBorelSpace Ω] {F : ℕ → Ω → Fin 4 → ℝ} {D : Ω → Bool}
    {u : ℕ → Ω → Fin 3 → ℝ}
    {T k : ℕ} {β lam γ : ℝ}
    (hF : ∀ t, 1 ≤ t → t ≤ T → Measurable (F t)) (hD : Measurable D)
    (hu : ∀ t, 2 ≤ t → t ≤ T → Measurable (u t))
    (hstep : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
      F t ω = stepMap β lam γ (F (t - 1) ω) + shockMap (u t ω))
    (hshock : ∀ t (ht : 2 ≤ t) (htT : t ≤ T),
      CondIndepFun (MeasurableSpace.comap (F (t - 1)) inferInstance)
        (hF (t - 1) (by omega) (by omega)).comap_le
        (u t) (fun ω => (D ω, stateHistory F (t - 2) ω)) μ)
    (hk2 : 2 ≤ k) (hkT : k ≤ T) {φ : (Fin 4 → ℝ) → ℝ} (hφ : Measurable φ)
    (hint : Integrable (fun ω => φ (F k ω)) μ) :
    ∃ g : (Fin 4 → ℝ) → ℝ, Measurable g ∧ Integrable (fun ω => g (F (k - 1) ω)) μ ∧
      μ[fun ω => φ (F k ω) | MeasurableSpace.comap (pastOf F D k) inferInstance]
        =ᵐ[μ] fun ω => g (F (k - 1) ω) := by
  have hFk1 : Measurable (F (k - 1)) := hF (k - 1) (by omega) (by omega)
  have hW : Measurable (fun ω => (D ω, stateHistory F (k - 2) ω)) :=
    hD.prodMk (measurable_stateHistory fun j hj => hF (j + 1) (by omega) (by omega))
  have hX : Measurable (pastOf F D k) := hFk1.prodMk hW
  have hY : Measurable (u k) := hu k hk2 hkT
  set f : ((Fin 4 → ℝ) × (Bool × (Fin (k - 2) → Fin 4 → ℝ))) × (Fin 3 → ℝ) → ℝ :=
    fun z => φ (stepMap β lam γ z.1.1 + shockMap z.2) with hf
  have hfm : Measurable f :=
    hφ.comp (((measurable_stepMap β lam γ).comp (measurable_fst.comp measurable_fst)).add
      (measurable_shockMap.comp measurable_snd))
  have hae : (fun ω => φ (F k ω)) =ᵐ[μ] fun ω => f (pastOf F D k ω, u k ω) := by
    filter_upwards [hstep k hk2 hkT] with ω hω
    simp only [hf, pastOf]
    rw [hω]
  have hfint : Integrable (fun ω => f (pastOf F D k ω, u k ω)) μ := hint.congr hae
  have hcond := condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable
    hfm.stronglyMeasurable hfint
  have hker := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hY hW hFk1).1
    (hshock k hk2 hkT).symm
  have hker' : ∀ᵐ ω ∂μ, condDistrib (u k) (pastOf F D k) μ (pastOf F D k ω) =
      condDistrib (u k) (F (k - 1)) μ (F (k - 1) ω) := by
    filter_upwards [ae_of_ae_map hX.aemeasurable hker] with ω hω
    simpa [Kernel.prodMkRight_apply] using hω
  have hgm : Measurable fun x : Fin 4 → ℝ =>
      ∫ v, φ (stepMap β lam γ x + shockMap v) ∂condDistrib (u k) (F (k - 1)) μ x := by
    have : Measurable fun z : (Fin 4 → ℝ) × (Fin 3 → ℝ) =>
        φ (stepMap β lam γ z.1 + shockMap z.2) :=
      hφ.comp (((measurable_stepMap β lam γ).comp measurable_fst).add
        (measurable_shockMap.comp measurable_snd))
    exact this.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hmain : μ[fun ω => φ (F k ω) | MeasurableSpace.comap (pastOf F D k) inferInstance]
      =ᵐ[μ] fun ω => ∫ v, φ (stepMap β lam γ (F (k - 1) ω) + shockMap v)
        ∂condDistrib (u k) (F (k - 1)) μ (F (k - 1) ω) := by
    refine (condExp_congr_ae hae).trans (hcond.trans ?_)
    filter_upwards [hker'] with ω hω
    simp only [hf, pastOf]
    rw [hω]
  refine ⟨fun x => ∫ v, φ (stepMap β lam γ x + shockMap v) ∂condDistrib (u k) (F (k - 1)) μ x,
    hgm, ?_, hmain⟩
  exact integrable_condExp.congr hmain


/-! ### Iterating the Markov step -/

omit mΩ [IsProbabilityMeasure μ] in
/-- The treatment and the state of period `a - 1` are determined by the past before period `k`,
for `a ≤ k`. -/
private theorem comap_le_pastOf {F : ℕ → Ω → Fin 4 → ℝ} {D : Ω → Bool} {a k : ℕ}
    (ha : 2 ≤ a) (hak : a ≤ k) :
    MeasurableSpace.comap (fun ω => (D ω, F (a - 1) ω)) inferInstance ≤
      MeasurableSpace.comap (pastOf F D k) inferInstance := by
  have hD' : Measurable[MeasurableSpace.comap (pastOf F D k) inferInstance] D :=
    (measurable_fst.comp measurable_snd).comp (comap_measurable (pastOf F D k))
  have hF' : Measurable[MeasurableSpace.comap (pastOf F D k) inferInstance] (F (a - 1)) := by
    rcases Nat.eq_or_lt_of_le hak with h | h
    · subst h
      exact measurable_fst.comp (comap_measurable (pastOf F D a))
    · have h2 : a - 2 < k - 2 := by omega
      have h3 : Measurable[MeasurableSpace.comap (pastOf F D k) inferInstance]
          (fun ω => stateHistory F (k - 2) ω ⟨a - 2, h2⟩) :=
        (measurable_pi_apply (⟨a - 2, h2⟩ : Fin (k - 2))).comp
          (measurable_snd.comp (measurable_snd.comp (comap_measurable (pastOf F D k))))
      have h4 : a - 2 + 1 = a - 1 := by omega
      simpa [stateHistory, h4] using h3
  exact (hD'.prodMk hF').comap_le

/-- The Markov property over several periods: the conditional mean of a function of the state of
period `a - 1 + n` given the treatment and the state of period `a - 1` is a function of the
state of period `a - 1` alone. -/
private theorem markov_iter [StandardBorelSpace Ω] {F : ℕ → Ω → Fin 4 → ℝ} {D : Ω → Bool}
    {u : ℕ → Ω → Fin 3 → ℝ} {T a : ℕ} {β lam γ : ℝ} (ha : 2 ≤ a) (haT : a ≤ T)
    (hF : ∀ t, 1 ≤ t → t ≤ T → Measurable (F t)) (hD : Measurable D)
    (hu : ∀ t, 2 ≤ t → t ≤ T → Measurable (u t))
    (hstep : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
      F t ω = stepMap β lam γ (F (t - 1) ω) + shockMap (u t ω))
    (hshock : ∀ t (ht : 2 ≤ t) (htT : t ≤ T),
      CondIndepFun (MeasurableSpace.comap (F (t - 1)) inferInstance)
        (hF (t - 1) (by omega) (by omega)).comap_le
        (u t) (fun ω => (D ω, stateHistory F (t - 2) ω)) μ) (n : ℕ) :
    a - 1 + n ≤ T → ∀ {φ : (Fin 4 → ℝ) → ℝ}, Measurable φ →
      Integrable (fun ω => φ (F (a - 1 + n) ω)) μ →
      ∃ Ψ : (Fin 4 → ℝ) → ℝ, Measurable Ψ ∧ Integrable (fun ω => Ψ (F (a - 1) ω)) μ ∧
        μ[fun ω => φ (F (a - 1 + n) ω) |
          MeasurableSpace.comap (fun ω => (D ω, F (a - 1) ω)) inferInstance]
          =ᵐ[μ] fun ω => Ψ (F (a - 1) ω) := by
  have hFa : Measurable (F (a - 1)) := hF (a - 1) (by omega) (by omega)
  have hm : MeasurableSpace.comap (fun ω => (D ω, F (a - 1) ω)) inferInstance ≤ mΩ :=
    (hD.prodMk hFa).comap_le
  induction n with
  | zero =>
    intro _ φ hφ hint
    refine ⟨φ, hφ, by simpa using hint, ?_⟩
    simp only [Nat.add_zero] at hint ⊢
    have hmeas : Measurable[MeasurableSpace.comap (fun ω => (D ω, F (a - 1) ω)) inferInstance]
        (fun ω => φ (F (a - 1) ω)) :=
      hφ.comp (measurable_snd.comp (comap_measurable (fun ω => (D ω, F (a - 1) ω))))
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hmeas.stronglyMeasurable hint)
  | succ n ih =>
    intro hnT φ hφ hint
    have hk2 : 2 ≤ a - 1 + (n + 1) := by omega
    obtain ⟨g, hgm, hgint, hg⟩ := markov_step hF hD hu hstep hshock hk2 hnT hφ hint
    have hkk : a - 1 + (n + 1) - 1 = a - 1 + n := by omega
    rw [hkk] at hgint hg
    obtain ⟨Ψ, hΨm, hΨint, hΨ⟩ := ih (by omega) hgm hgint
    refine ⟨Ψ, hΨm, hΨint, ?_⟩
    have hle := comap_le_pastOf (F := F) (D := D) (a := a) (k := a - 1 + (n + 1)) ha (by omega)
    have hX : Measurable (pastOf F D (a - 1 + (n + 1))) := by
      have hW : Measurable (fun ω => (D ω, stateHistory F (a - 1 + (n + 1) - 2) ω)) :=
        hD.prodMk (measurable_stateHistory fun j hj => hF (j + 1) (by omega) (by omega))
      exact (hF _ (by omega) (by omega)).prodMk hW
    refine (condExp_condExp_of_le hle hX.comap_le).symm.trans ?_
    exact ((condExp_congr_ae hg).trans hΨ)


/-! ### Conditional means under the group laws -/

omit [IsProbabilityMeasure μ] in
private theorem setIntegral_cond' {G s : Set Ω} (hs : MeasurableSet s) (h : Ω → ℝ) :
    ∫ x in s, h x ∂(μ[|G]) = (μ G).toReal⁻¹ * ∫ x in s ∩ G, h x ∂μ := by
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_smul, Measure.restrict_restrict hs, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul]

omit [IsProbabilityMeasure μ] in
/-- If the conditional mean of `f` given the treatment and the state `Fa` is a function `Ψ` of `Fa`
alone, then under each group law the conditional mean of `f` given the pre-policy state is
`Ψ` of the pre-policy state, where the pre-policy state equals `Fa` almost surely. -/
private theorem group_condExp [IsFiniteMeasure μ] {D : Ω → Bool} {Fpre Fa : Ω → Fin 4 → ℝ}
    (hD : Measurable D) (hFa : Measurable Fa) (hFpre : Measurable Fpre) (hpre : Fpre =ᵐ[μ] Fa)
    {f : Ω → ℝ} (hf : Integrable f μ) {Ψ : (Fin 4 → ℝ) → ℝ} (hΨ : Measurable Ψ)
    (hcond : μ[f | MeasurableSpace.comap (fun ω => (D ω, Fa ω)) inferInstance]
      =ᵐ[μ] fun ω => Ψ (Fa ω))
    (d : Bool) (hd : μ (D ⁻¹' {d}) ≠ 0) :
    (μ[|D ⁻¹' {d}])[f | MeasurableSpace.comap Fpre inferInstance]
      =ᵐ[μ[|D ⁻¹' {d}]] fun ω => Ψ (Fpre ω) := by
  have hG : MeasurableSet (D ⁻¹' {d}) := hD (measurableSet_singleton d)
  have hm : MeasurableSpace.comap Fpre inferInstance ≤ mΩ := hFpre.comap_le
  have hA : MeasurableSpace.comap (fun ω => (D ω, Fa ω)) inferInstance ≤ mΩ :=
    (hD.prodMk hFa).comap_le
  have hΨint : Integrable (fun ω => Ψ (Fa ω)) μ := integrable_condExp.congr hcond
  have hΨint' : Integrable (fun ω => Ψ (Fpre ω)) μ :=
    hΨint.congr (hpre.mono fun ω h => by simp [h])
  have hac : μ[|D ⁻¹' {d}] ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
  have : IsProbabilityMeasure (μ[|D ⁻¹' {d}]) := ProbabilityTheory.cond_isProbabilityMeasure hd
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_cond hf hd)
    (fun s _ _ => (integrable_cond hΨint' hd).integrableOn) ?_ ?_).symm
  · intro s hs _
    obtain ⟨B, hB, rfl⟩ := hs
    have hs : MeasurableSet (Fpre ⁻¹' B) := hFpre hB
    have hs' : MeasurableSet (Fa ⁻¹' B) := hFa hB
    rw [setIntegral_cond' hs, setIntegral_cond' hs]
    congr 1
    have hset : (Fpre ⁻¹' B ∩ D ⁻¹' {d}) =ᵐ[μ] (Fa ⁻¹' B ∩ D ⁻¹' {d}) :=
      Filter.eventuallyEqSet_iff.2 (hpre.mono fun ω h => by simp [h])
    have hsA : MeasurableSet[MeasurableSpace.comap (fun ω => (D ω, Fa ω)) inferInstance]
        (Fa ⁻¹' B ∩ D ⁻¹' {d}) :=
      ⟨{d} ×ˢ B, (measurableSet_singleton d).prod hB, by ext ω; simp [and_comm]⟩
    calc ∫ x in Fpre ⁻¹' B ∩ D ⁻¹' {d}, Ψ (Fpre x) ∂μ
        = ∫ x in Fpre ⁻¹' B ∩ D ⁻¹' {d}, Ψ (Fa x) ∂μ :=
          setIntegral_congr_ae (hs.inter hG) (hpre.mono fun ω h _ => by simp [h])
      _ = ∫ x in Fa ⁻¹' B ∩ D ⁻¹' {d}, Ψ (Fa x) ∂μ := setIntegral_congr_set hset
      _ = ∫ x in Fa ⁻¹' B ∩ D ⁻¹' {d}, (μ[f | MeasurableSpace.comap
            (fun ω => (D ω, Fa ω)) inferInstance]) x ∂μ :=
          setIntegral_congr_ae (hs'.inter hG) (hcond.mono fun ω h _ => h.symm)
      _ = ∫ x in Fa ⁻¹' B ∩ D ⁻¹' {d}, f x ∂μ := setIntegral_condExp hA hf hsA
      _ = ∫ x in Fpre ⁻¹' B ∩ D ⁻¹' {d}, f x ∂μ := (setIntegral_congr_set hset).symm
  · exact (hΨ.comp (comap_measurable Fpre)).stronglyMeasurable.aestronglyMeasurable


/-- The first conclusion for a function of the state: the conditional mean given the pre-policy
state is the same function of the pre-policy state under both group laws. -/
private theorem unconf_one [StandardBorelSpace Ω] {F : ℕ → Ω → Fin 4 → ℝ} {D : Ω → Bool}
    {u : ℕ → Ω → Fin 3 → ℝ} {T a : ℕ} {β lam γ : ℝ} {Fpre : Ω → Fin 4 → ℝ}
    {p : (Fin 4 → ℝ) → ℝ} {ε : ℝ} (O : Overlap μ D Fpre p ε) (ha : 2 ≤ a) (haT : a ≤ T)
    (hF : ∀ t, 1 ≤ t → t ≤ T → Measurable (F t))
    (hu : ∀ t, 2 ≤ t → t ≤ T → Measurable (u t))
    (hstep : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
      F t ω = stepMap β lam γ (F (t - 1) ω) + shockMap (u t ω))
    (hshock : ∀ t (ht : 2 ≤ t) (htT : t ≤ T),
      CondIndepFun (MeasurableSpace.comap (F (t - 1)) inferInstance)
        (hF (t - 1) (by omega) (by omega)).comap_le
        (u t) (fun ω => (D ω, stateHistory F (t - 2) ω)) μ)
    (hpre : Fpre =ᵐ[μ] F (a - 1)) {t : ℕ} (hat : a ≤ t) (htT : t ≤ T)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : Measurable φ) (hint : Integrable (fun ω => φ (F t ω)) μ) :
    ∃ Ψ : (Fin 4 → ℝ) → ℝ, Measurable Ψ ∧
      (μ[|D ⁻¹' {true}])[fun ω => φ (F t ω) | MeasurableSpace.comap Fpre inferInstance]
        =ᵐ[μ[|D ⁻¹' {true}]] (fun ω => Ψ (Fpre ω)) ∧
      (μ[|D ⁻¹' {false}])[fun ω => φ (F t ω) | MeasurableSpace.comap Fpre inferInstance]
        =ᵐ[μ[|D ⁻¹' {false}]] (fun ω => Ψ (Fpre ω)) := by
  have hFa : Measurable (F (a - 1)) := hF (a - 1) (by omega) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, t = a - 1 + n := ⟨t - (a - 1), by omega⟩
  subst hn
  obtain ⟨Ψ, hΨm, hΨint, hΨ⟩ :=
    markov_iter ha haT hF O.hD hu hstep hshock n htT hφ hint
  refine ⟨Ψ, hΨm, ?_, ?_⟩
  · exact group_condExp O.hD hFa O.hFpre hpre hint hΨm hΨ true
      (measure_group_ne_zero_true O.htreated O.hε)
  · exact group_condExp O.hD hFa O.hFpre hpre hint hΨm hΨ false
      (measure_group_ne_zero_false O.hD O.hFpre O.hpropensity O.hε O.hoverlap)


/-! ### The identification of the effect on the treated -/

private theorem setIntegral_group {G : Set Ω} (hGne : μ G ≠ 0) (h : Ω → ℝ) :
    ∫ x in G, h x ∂μ = (μ G).toReal * ∫ x, h x ∂(μ[|G]) := by
  have h1 := setIntegral_cond' (μ := μ) (G := G) MeasurableSet.univ h
  rw [setIntegral_univ, Set.univ_inter] at h1
  rw [h1, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact ENNReal.toReal_ne_zero.2 ⟨hGne, measure_ne_top μ G⟩

/-- A bounded function of the conditioning σ-algebra is orthogonal to the residual of the
conditional mean. -/
private theorem integral_mul_resid {ν : @Measure Ω mΩ} [IsFiniteMeasure ν]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {g X : Ω → ℝ} (hg : StronglyMeasurable[m] g) {K : ℝ}
    (hgb : ∀ᵐ ω ∂ν, |g ω| ≤ K) (hX : Integrable X ν) :
    ∫ ω, g ω * (X ω - ν[X | m] ω) ∂ν = 0 := by
  have hgm : AEStronglyMeasurable[mΩ] g ν := (hg.mono hm).aestronglyMeasurable
  have hgb' : ∀ᵐ ω ∂ν, ‖g ω‖ ≤ K := hgb.mono fun ω h => by simpa using h
  have hgX : Integrable (fun ω => g ω * X ω) ν := hX.bdd_mul hgm hgb'
  have hcE : Integrable (ν[X | m]) ν := integrable_condExp
  have hgE : Integrable (fun ω => g ω * ν[X | m] ω) ν := hcE.bdd_mul hgm hgb'
  have hpull : ν[fun ω => g ω * X ω | m] =ᵐ[ν] fun ω => g ω * ν[X | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hg hgX hX
  have h1 : ∫ ω, g ω * ν[X | m] ω ∂ν = ∫ ω, g ω * X ω ∂ν := by
    rw [← integral_congr_ae hpull]
    exact integral_condExp hm
  simp only [mul_sub]
  rw [integral_sub hgX hgE, h1, sub_self]


private theorem integrable_ind {D : Ω → Bool} (hD : Measurable D) :
    Integrable (fun ω => if D ω then (1 : ℝ) else 0) μ := by
  have h1 : (fun ω => if D ω then (1 : ℝ) else 0) =
      (D ⁻¹' {true}).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : D ω = true <;> simp [h]
  rw [h1]
  exact (integrable_const (1 : ℝ)).indicator (hD (measurableSet_singleton true))

/-- The conditional probability of being untreated given the pre-policy state. -/
private theorem condExp_oneSub (O : Overlap μ D Fpre p ε) :
    μ[fun ω => 1 - (if D ω then (1 : ℝ) else 0) | MeasurableSpace.comap Fpre inferInstance]
      =ᵐ[μ] fun ω => 1 - p (Fpre ω) := by
  have hm : MeasurableSpace.comap Fpre inferInstance ≤ mΩ := O.hFpre.comap_le
  have h1 := condExp_sub (integrable_const (1 : ℝ)) (integrable_ind (μ := μ) O.hD)
    (MeasurableSpace.comap Fpre inferInstance) (μ := μ)
  rw [condExp_const hm] at h1
  refine h1.trans ?_
  filter_upwards [O.hpropensity] with ω hω
  simp only [Pi.sub_apply]
  rw [hω]

/-- The integral over a set of a function times the indicator of the untreated group is the mass of
the group times the integral under the group law. -/
private theorem setIntegral_oneSub {D : Ω → Bool} (hD : Measurable D) {Z : Set Ω}
    (hne : μ (D ⁻¹' {false}) ≠ 0) (f : Ω → ℝ) (hZ : MeasurableSet Z) :
    ∫ x in Z, (1 - (if D x then (1 : ℝ) else 0)) * f x ∂μ =
      (μ (D ⁻¹' {false})).toReal * ∫ x in Z, f x ∂(μ[|D ⁻¹' {false}]) := by
  have hG0 : MeasurableSet (D ⁻¹' {false}) := hD (measurableSet_singleton false)
  have h1 : (fun x => (1 - (if D x then (1 : ℝ) else 0)) * f x) =
      (D ⁻¹' {false}).indicator f := by
    funext x
    by_cases h : D x = true <;> simp [h]
  rw [h1, setIntegral_indicator hG0, setIntegral_cond' hZ, ← mul_assoc, mul_inv_cancel₀,
    one_mul]
  exact ENNReal.toReal_ne_zero.2 ⟨hne, measure_ne_top μ _⟩

/-- Conditioning the observed outcome of the untreated, `(1 - d) X`, given the pre-policy state
gives the untreated conditional mean, scaled by the probability of being untreated. -/
private theorem resid_identity (O : Overlap μ D Fpre p ε) {X : Ω → ℝ} (hX : Integrable X μ) :
    μ[fun ω => (1 - (if D ω then (1 : ℝ) else 0)) * X ω |
        MeasurableSpace.comap Fpre inferInstance]
      =ᵐ[μ] fun ω => (1 - p (Fpre ω)) * (μ[|D ⁻¹' {false}])[X |
        MeasurableSpace.comap Fpre inferInstance] ω := by
  have hm : MeasurableSpace.comap Fpre inferInstance ≤ mΩ := O.hFpre.comap_le
  have hne := measure_group_ne_zero_false O.hD O.hFpre O.hpropensity O.hε O.hoverlap
  have h0 := O.prob_false
  have hG0 : MeasurableSet (D ⁻¹' {false}) := O.hD (measurableSet_singleton false)
  set m₀ := (μ[|D ⁻¹' {false}])[X | MeasurableSpace.comap Fpre inferInstance] with hm₀
  have hm₀sm : StronglyMeasurable[MeasurableSpace.comap Fpre inferInstance] m₀ :=
    stronglyMeasurable_condExp
  have hm₀int : Integrable m₀ (μ[|D ⁻¹' {false}]) := integrable_condExp
  have hone : Measurable (fun ω => (1 - (if D ω then (1 : ℝ) else 0))) := by
    refine measurable_const.sub ?_
    exact Measurable.ite (O.hD (measurableSet_singleton true)) measurable_const measurable_const
  have hmu0 : μ.restrict (D ⁻¹' {false}) = (μ (D ⁻¹' {false})) • (μ[|D ⁻¹' {false}]) := by
    unfold ProbabilityTheory.cond
    rw [smul_smul, ENNReal.mul_inv_cancel hne (measure_ne_top μ _), one_smul]
  have hint2 : Integrable (fun ω => (1 - (if D ω then (1 : ℝ) else 0)) * m₀ ω) μ := by
    have h1 : (fun ω => (1 - (if D ω then (1 : ℝ) else 0)) * m₀ ω) =
        (D ⁻¹' {false}).indicator m₀ := by
      funext x
      by_cases h : D x = true <;> simp [h]
    rw [h1, integrable_indicator_iff hG0]
    unfold IntegrableOn
    rw [hmu0]
    exact hm₀int.smul_measure (measure_ne_top μ _)
  have hint1 : Integrable (fun ω => (1 - (if D ω then (1 : ℝ) else 0)) * X ω) μ := by
    have h1 : (fun ω => (1 - (if D ω then (1 : ℝ) else 0)) * X ω) =
        (D ⁻¹' {false}).indicator X := by
      funext x
      by_cases h : D x = true <;> simp [h]
    rw [h1]
    exact hX.indicator hG0
  -- equal integrals over every set of the pre-policy σ-algebra
  have hA : ∀ s, MeasurableSet[MeasurableSpace.comap Fpre inferInstance] s →
      ∫ x in s, (1 - (if D x then (1 : ℝ) else 0)) * X x ∂μ =
        ∫ x in s, (1 - (if D x then (1 : ℝ) else 0)) * m₀ x ∂μ := by
    intro s hs
    rw [setIntegral_oneSub O.hD hne X (hm s hs), setIntegral_oneSub O.hD hne m₀ (hm s hs)]
    congr 1
    exact (setIntegral_condExp hm (integrable_cond hX hne) hs).symm
  have hdint := integrable_ind (μ := μ) O.hD
  have hcd := condExp_oneSub O
  have hB : μ[fun ω => (1 - (if D ω then (1 : ℝ) else 0)) * X ω |
        MeasurableSpace.comap Fpre inferInstance]
      =ᵐ[μ] μ[fun ω => (1 - (if D ω then (1 : ℝ) else 0)) * m₀ ω |
        MeasurableSpace.comap Fpre inferInstance] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hint2
      (fun s _ _ => integrable_condExp.integrableOn)
      (fun s hs _ => by rw [setIntegral_condExp hm hint1 hs, hA s hs])
      stronglyMeasurable_condExp.aestronglyMeasurable
  have hC : μ[fun ω => m₀ ω * (1 - (if D ω then (1 : ℝ) else 0)) |
        MeasurableSpace.comap Fpre inferInstance]
      =ᵐ[μ] fun ω => m₀ ω * μ[fun ω => 1 - (if D ω then (1 : ℝ) else 0) |
        MeasurableSpace.comap Fpre inferInstance] ω := by
    have := condExp_mul_of_stronglyMeasurable_left (μ := μ) hm₀sm
      (hint2.congr (Filter.Eventually.of_forall fun ω => mul_comm _ _))
      ((integrable_const (1 : ℝ)).sub hdint)
    exact this
  refine hB.trans ?_
  have hC' : μ[fun ω => (1 - (if D ω then (1 : ℝ) else 0)) * m₀ ω |
        MeasurableSpace.comap Fpre inferInstance]
      =ᵐ[μ] fun ω => m₀ ω * μ[fun ω => 1 - (if D ω then (1 : ℝ) else 0) |
        MeasurableSpace.comap Fpre inferInstance] ω := by
    refine (condExp_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)).trans hC
  refine hC'.trans ?_
  filter_upwards [hcd] with ω hω
  rw [hω, mul_comm]


/-- The untreated conditional mean given the pre-policy state is integrable under the whole law,
because the propensity score is at most `1 - ε`. -/
private theorem m0_integrable (O : Overlap μ D Fpre p ε) {X : Ω → ℝ} (hX : Integrable X μ) :
    Integrable ((μ[|D ⁻¹' {false}])[X | MeasurableSpace.comap Fpre inferInstance]) μ := by
  have hm : MeasurableSpace.comap Fpre inferInstance ≤ mΩ := O.hFpre.comap_le
  have hid := resid_identity O hX
  have hg : Integrable (μ[fun ω => (1 - (if D ω then (1 : ℝ) else 0)) * X ω |
      MeasurableSpace.comap Fpre inferInstance]) μ := integrable_condExp
  have hmeas : AEStronglyMeasurable
      ((μ[|D ⁻¹' {false}])[X | MeasurableSpace.comap Fpre inferInstance]) μ :=
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
  refine Integrable.mono' (hg.norm.const_mul ε⁻¹) hmeas ?_
  filter_upwards [hid, O.hoverlap] with ω h1 h2
  rw [h1, norm_mul, Real.norm_eq_abs (1 - p (Fpre ω)), abs_of_pos (by linarith [O.hε]),
    ← mul_assoc]
  have hmn : 0 ≤ ‖(μ[|D ⁻¹' {false}])[X | MeasurableSpace.comap Fpre inferInstance] ω‖ :=
    norm_nonneg _
  have : 1 ≤ ε⁻¹ * (1 - p (Fpre ω)) := by
    rw [inv_mul_eq_div, le_div_iff₀ O.hε]
    linarith
  nlinarith

omit [IsProbabilityMeasure μ] in
/-- The propensity score is almost surely in `[0, 1 - ε)`. -/
private theorem propensity_bounds (O : Overlap μ D Fpre p ε) :
    ∀ᵐ ω ∂μ, 0 ≤ p (Fpre ω) ∧ p (Fpre ω) < 1 - ε := by
  have hnn : 0 ≤ᵐ[μ] μ[fun ω => if D ω then (1 : ℝ) else 0 |
      MeasurableSpace.comap Fpre inferInstance] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => by
      by_cases h : D ω = true <;> simp [h])
  filter_upwards [O.hpropensity, hnn, O.hoverlap] with ω h1 h2 h3
  exact ⟨by rw [h1]; exact h2, h3⟩

omit [IsProbabilityMeasure μ] in
/-- Under the untreated law the treatment is `false` almost surely. -/
private theorem ae_cond_false (O : Overlap μ D Fpre p ε) :
    ∀ᵐ ω ∂(μ[|D ⁻¹' {false}]), D ω = false := by
  have hG1 : MeasurableSet (D ⁻¹' {true}) := O.hD (measurableSet_singleton true)
  have hG0 : MeasurableSet (D ⁻¹' {false}) := O.hD (measurableSet_singleton false)
  have h : (μ[|D ⁻¹' {false}]) (D ⁻¹' {true}) = 0 := by
    rw [ProbabilityTheory.cond_apply hG0]
    have : D ⁻¹' {false} ∩ D ⁻¹' {true} = ∅ := by
      ext ω; simp
    rw [this]; simp
  have := (measure_eq_zero_iff_ae_notMem.1 h)
  filter_upwards [this] with ω hω
  simpa using hω

/-- For a function of the pre-policy state: integrating against `Y` is the same as integrating
against the conditional mean of `Y`. -/
private theorem integral_pre_mul {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {g Y : Ω → ℝ}
    (hg : StronglyMeasurable[m] g) (hY : Integrable Y μ)
    (hgY : Integrable (fun ω => g ω * Y ω) μ) :
    ∫ ω, g ω * Y ω ∂μ = ∫ ω, g ω * μ[Y | m] ω ∂μ := by
  have hpull : μ[fun ω => g ω * Y ω | m] =ᵐ[μ] fun ω => g ω * μ[Y | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hg hgY hY
  rw [← integral_congr_ae hpull]
  exact (integral_condExp hm).symm


/-- The effect on the treated is identified by the propensity-weighted residual from the untreated
regression. -/
private theorem att_identity (O : Overlap μ D Fpre p ε) (hp : Measurable p) {C₀ C₁ : Ω → ℝ}
    (h₀ : Integrable C₀ μ) (h₁ : Integrable C₁ μ)
    (hone : (μ[|D ⁻¹' {true}])[C₀ | MeasurableSpace.comap Fpre inferInstance]
      =ᵐ[μ[|D ⁻¹' {true}]]
        (μ[|D ⁻¹' {false}])[C₀ | MeasurableSpace.comap Fpre inferInstance]) :
    ∫ ω, C₁ ω - C₀ ω ∂(μ[|D ⁻¹' {true}]) =
      ∫ ω, ((if D ω then (1 : ℝ) else 0) / ∫ η, (if D η then (1 : ℝ) else 0) ∂μ -
          (p (Fpre ω) / (1 - p (Fpre ω)) * (1 - (if D ω then (1 : ℝ) else 0))) /
            ∫ η, p (Fpre η) / (1 - p (Fpre η)) * (1 - (if D η then (1 : ℝ) else 0)) ∂μ) *
        ((if D ω then C₁ ω else C₀ ω) -
          (μ[|D ⁻¹' {false}])[fun ω => if D ω then C₁ ω else C₀ ω |
            MeasurableSpace.comap Fpre inferInstance] ω) ∂μ := by
  have hm : MeasurableSpace.comap Fpre inferInstance ≤ mΩ := O.hFpre.comap_le
  have hG1 : MeasurableSet (D ⁻¹' {true}) := O.hD (measurableSet_singleton true)
  have hG0 : MeasurableSet (D ⁻¹' {false}) := O.hD (measurableSet_singleton false)
  have hne1 := measure_group_ne_zero_true O.htreated O.hε
  have hne0 := measure_group_ne_zero_false O.hD O.hFpre O.hpropensity O.hε O.hoverlap
  have hν1 := O.prob_true
  have hν0 := O.prob_false
  have hac1 : μ[|D ⁻¹' {true}] ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
  -- the observed outcome
  have hdm : Measurable (fun ω => if D ω then (1 : ℝ) else 0) :=
    Measurable.ite hG1 measurable_const measurable_const
  have hCeq : (fun ω => if D ω then C₁ ω else C₀ ω) =
      fun ω => (if D ω then (1 : ℝ) else 0) * C₁ ω +
        (1 - (if D ω then (1 : ℝ) else 0)) * C₀ ω := by
    funext ω
    by_cases h : D ω = true <;> simp [h]
  have hdb : ∀ᵐ ω ∂μ, ‖(if D ω then (1 : ℝ) else 0)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun ω => by by_cases h : D ω = true <;> simp [h]
  have hdb' : ∀ᵐ ω ∂μ, ‖1 - (if D ω then (1 : ℝ) else 0)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun ω => by by_cases h : D ω = true <;> simp [h]
  have hC : Integrable (fun ω => if D ω then C₁ ω else C₀ ω) μ := by
    rw [hCeq]
    exact (h₁.bdd_mul hdm.aestronglyMeasurable hdb).add
      (h₀.bdd_mul (hdm.const_sub 1).aestronglyMeasurable hdb')
  have hm0 := m0_integrable O hC
  set m₀ := (μ[|D ⁻¹' {false}])[fun ω => if D ω then C₁ ω else C₀ ω |
    MeasurableSpace.comap Fpre inferInstance] with hm₀
  have hm₀sm : StronglyMeasurable[MeasurableSpace.comap Fpre inferInstance] m₀ :=
    stronglyMeasurable_condExp
  -- the mean of `m₀` under the treated law is the mean of `C₀`
  have hmm : m₀ =ᵐ[μ[|D ⁻¹' {true}]] (μ[|D ⁻¹' {false}])[C₀ |
      MeasurableSpace.comap Fpre inferInstance] := by
    have h0ae : m₀ =ᵐ[μ[|D ⁻¹' {false}]] (μ[|D ⁻¹' {false}])[C₀ |
        MeasurableSpace.comap Fpre inferInstance] := by
      refine condExp_congr_ae ?_
      filter_upwards [ae_cond_false O] with ω hω
      simp [hω]
    exact ac_overlap O.hD O.hFpre O.hpropensity O.hε O.hoverlap hm₀sm
      stronglyMeasurable_condExp h0ae
  have hint_m : ∫ ω, m₀ ω ∂(μ[|D ⁻¹' {true}]) = ∫ ω, C₀ ω ∂(μ[|D ⁻¹' {true}]) := by
    calc ∫ ω, m₀ ω ∂(μ[|D ⁻¹' {true}])
        = ∫ ω, ((μ[|D ⁻¹' {false}])[C₀ | MeasurableSpace.comap Fpre inferInstance]) ω
            ∂(μ[|D ⁻¹' {true}]) := integral_congr_ae hmm
      _ = ∫ ω, ((μ[|D ⁻¹' {true}])[C₀ | MeasurableSpace.comap Fpre inferInstance]) ω
            ∂(μ[|D ⁻¹' {true}]) := integral_congr_ae hone.symm
      _ = ∫ ω, C₀ ω ∂(μ[|D ⁻¹' {true}]) := integral_condExp hm
  -- the treated part
  have hA : ∫ ω, (if D ω then (1 : ℝ) else 0) * ((if D ω then C₁ ω else C₀ ω) - m₀ ω) ∂μ =
      (μ (D ⁻¹' {true})).toReal * ∫ ω, C₁ ω - C₀ ω ∂(μ[|D ⁻¹' {true}]) := by
    have h1 : (fun ω => (if D ω then (1 : ℝ) else 0) * ((if D ω then C₁ ω else C₀ ω) - m₀ ω)) =
        (D ⁻¹' {true}).indicator (fun ω => C₁ ω - m₀ ω) := by
      funext ω
      by_cases h : D ω = true <;> simp [h]
    rw [h1, integral_indicator hG1, setIntegral_group hne1]
    congr 1
    rw [integral_sub (integrable_cond h₁ hne1) (integrable_cond hm0 hne1),
      integral_sub (integrable_cond h₁ hne1) (integrable_cond h₀ hne1), hint_m]
  -- the untreated part: the weighted residual has mean zero
  have hq : StronglyMeasurable[MeasurableSpace.comap Fpre inferInstance]
      (fun ω => p (Fpre ω) / (1 - p (Fpre ω))) :=
    ((hp.div (measurable_const.sub hp)).comp (comap_measurable Fpre)).stronglyMeasurable
  have hqb : ∀ᵐ ω ∂μ, ‖p (Fpre ω) / (1 - p (Fpre ω))‖ ≤ ε⁻¹ := by
    filter_upwards [propensity_bounds O] with ω hω
    obtain ⟨h0, h1⟩ := hω
    have h2 : 0 < 1 - p (Fpre ω) := by linarith [O.hε]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 h2.le), div_le_iff₀ h2]
    have : 1 < ε⁻¹ * (1 - p (Fpre ω)) := by
      rw [inv_mul_eq_div, lt_div_iff₀ O.hε]
      linarith
    linarith [O.hε]
  have hqm : AEStronglyMeasurable (fun ω => p (Fpre ω) / (1 - p (Fpre ω))) μ :=
    (hq.mono hm).aestronglyMeasurable
  have hdm' : Measurable (fun ω => 1 - (if D ω then (1 : ℝ) else 0)) := hdm.const_sub 1
  have hY1 : Integrable (fun ω => (1 - (if D ω then (1 : ℝ) else 0)) *
      (if D ω then C₁ ω else C₀ ω)) μ := hC.bdd_mul hdm'.aestronglyMeasurable hdb'
  have hY1' : Integrable (fun ω => p (Fpre ω) / (1 - p (Fpre ω)) *
      ((1 - (if D ω then (1 : ℝ) else 0)) * (if D ω then C₁ ω else C₀ ω))) μ :=
    hY1.bdd_mul hqm hqb
  have hY2 : Integrable (fun ω => p (Fpre ω) / (1 - p (Fpre ω)) * m₀ ω) μ :=
    hm0.bdd_mul hqm hqb
  have hY2' : Integrable (fun ω => (p (Fpre ω) / (1 - p (Fpre ω)) * m₀ ω) *
      (1 - (if D ω then (1 : ℝ) else 0))) μ := hY2.mul_bdd hdm'.aestronglyMeasurable hdb'
  have i1 : ∫ ω, p (Fpre ω) / (1 - p (Fpre ω)) * ((1 - (if D ω then (1 : ℝ) else 0)) *
        (if D ω then C₁ ω else C₀ ω)) ∂μ =
      ∫ ω, p (Fpre ω) / (1 - p (Fpre ω)) * ((1 - p (Fpre ω)) * m₀ ω) ∂μ := by
    rw [integral_pre_mul hm hq hY1 hY1']
    refine integral_congr_ae ?_
    filter_upwards [resid_identity O hC] with ω hω
    rw [hω]
  have i2 : ∫ ω, (p (Fpre ω) / (1 - p (Fpre ω)) * m₀ ω) *
        (1 - (if D ω then (1 : ℝ) else 0)) ∂μ =
      ∫ ω, (p (Fpre ω) / (1 - p (Fpre ω)) * m₀ ω) * (1 - p (Fpre ω)) ∂μ := by
    have hYd : Integrable (fun ω => 1 - (if D ω then (1 : ℝ) else 0)) μ :=
      (integrable_const (1 : ℝ)).sub (integrable_ind (μ := μ) O.hD)
    rw [integral_pre_mul (g := fun ω => p (Fpre ω) / (1 - p (Fpre ω)) * m₀ ω)
      (Y := fun ω => 1 - (if D ω then (1 : ℝ) else 0)) hm (hq.mul hm₀sm) hYd hY2']
    refine integral_congr_ae ?_
    filter_upwards [condExp_oneSub O] with ω hω
    rw [hω]
  have hB : ∫ ω, (p (Fpre ω) / (1 - p (Fpre ω)) * (1 - (if D ω then (1 : ℝ) else 0))) *
      ((if D ω then C₁ ω else C₀ ω) - m₀ ω) ∂μ = 0 := by
    have e1 : (fun ω => (p (Fpre ω) / (1 - p (Fpre ω)) * (1 - (if D ω then (1 : ℝ) else 0))) *
        ((if D ω then C₁ ω else C₀ ω) - m₀ ω)) =
        fun ω => p (Fpre ω) / (1 - p (Fpre ω)) * ((1 - (if D ω then (1 : ℝ) else 0)) *
          (if D ω then C₁ ω else C₀ ω)) - (p (Fpre ω) / (1 - p (Fpre ω)) * m₀ ω) *
          (1 - (if D ω then (1 : ℝ) else 0)) := by
      funext ω; ring
    rw [e1, integral_sub hY1' hY2', i1, i2, sub_eq_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  -- assemble
  have hEd : ∫ η, (if D η then (1 : ℝ) else 0) ∂μ = (μ (D ⁻¹' {true})).toReal := by
    have h1 : (fun η => if D η then (1 : ℝ) else 0) =
        (D ⁻¹' {true}).indicator (fun _ => (1 : ℝ)) := by
      funext η
      by_cases h : D η = true <;> simp [h]
    rw [h1, integral_indicator hG1]
    simp [measureReal_def]
  have hEd0 : (μ (D ⁻¹' {true})).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hne1, measure_ne_top μ _⟩
  have hCm : Integrable (fun ω => (if D ω then C₁ ω else C₀ ω) - m₀ ω) μ := hC.sub hm0
  have hI1 : Integrable (fun ω => (if D ω then (1 : ℝ) else 0) *
      ((if D ω then C₁ ω else C₀ ω) - m₀ ω)) μ := hCm.bdd_mul hdm.aestronglyMeasurable hdb
  have hw0b : ∀ᵐ ω ∂μ, ‖p (Fpre ω) / (1 - p (Fpre ω)) * (1 - (if D ω then (1 : ℝ) else 0))‖
      ≤ ε⁻¹ := by
    filter_upwards [hqb] with ω h1
    rw [norm_mul]
    have h2 : ‖1 - (if D ω then (1 : ℝ) else 0)‖ ≤ 1 := by
      by_cases h : D ω = true <;> simp [h]
    calc ‖p (Fpre ω) / (1 - p (Fpre ω))‖ * ‖1 - (if D ω then (1 : ℝ) else 0)‖
        ≤ ε⁻¹ * 1 := mul_le_mul h1 h2 (norm_nonneg _) (inv_nonneg.2 O.hε.le)
      _ = ε⁻¹ := mul_one _
  have hw0m : AEStronglyMeasurable (fun ω => p (Fpre ω) / (1 - p (Fpre ω)) *
      (1 - (if D ω then (1 : ℝ) else 0))) μ := hqm.mul hdm'.aestronglyMeasurable
  have hI2 : Integrable (fun ω => (p (Fpre ω) / (1 - p (Fpre ω)) *
      (1 - (if D ω then (1 : ℝ) else 0))) * ((if D ω then C₁ ω else C₀ ω) - m₀ ω)) μ :=
    hCm.bdd_mul hw0m hw0b
  set Ed := ∫ η, (if D η then (1 : ℝ) else 0) ∂μ with hEdd
  set Ew := ∫ η, p (Fpre η) / (1 - p (Fpre η)) * (1 - (if D η then (1 : ℝ) else 0)) ∂μ with hEwd
  have e : (fun ω => ((if D ω then (1 : ℝ) else 0) / Ed -
        (p (Fpre ω) / (1 - p (Fpre ω)) * (1 - (if D ω then (1 : ℝ) else 0))) / Ew) *
        ((if D ω then C₁ ω else C₀ ω) - m₀ ω)) =
      fun ω => Ed⁻¹ * ((if D ω then (1 : ℝ) else 0) *
          ((if D ω then C₁ ω else C₀ ω) - m₀ ω)) -
        Ew⁻¹ * ((p (Fpre ω) / (1 - p (Fpre ω)) * (1 - (if D ω then (1 : ℝ) else 0))) *
          ((if D ω then C₁ ω else C₀ ω) - m₀ ω)) := by
    funext ω; ring
  rw [e, integral_sub (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
    integral_const_mul, hA, hB, mul_zero, sub_zero, hEd, ← mul_assoc, inv_mul_cancel₀ hEd0,
    one_mul]

end Groups

/-- **Unconfoundedness and ATT identification under stochastic SIRD dynamics.**
For periods `1, …, T` and policy adoption at `a ∈ [2, T]`, suppose the untreated state `F`
satisfies the three stochastic SIRD recurrences, population conservation, conditional mean-zero
joint shocks given the entire preceding history and treatment, and joint conditional independence
of the shocks from treatment and earlier history given the immediately preceding state.
The parameters `β`, `lam` (the source’s `λ`) and `γ` are common to locations;
the positive population `N` may vary.
Assume one-sided overlap: `P(D = true) > ε > 0` and `p(Fpre) < 1 - ε` almost surely, where
`p(Fpre)` is a version of the conditional treatment probability given the pre-policy state.

Then in every observed period `t ≥ a`, the conditional means of untreated cumulative cases
`C₀ = N - Sₜ(0)` given the pre-policy state agree between treated and untreated locations,
and the ATT equals the population mean of the normalized propensity-weighted observed-case
residual from the untreated regression. The first equality is almost sure under the treated
law: no treated conditional mean is prescribed at states with zero treatment propensity.
The regression `m₀` is a conditional expectation under the untreated law, lifted to the sample
space through the σ-algebra generated by `Fpre`; it represents `m₀,t(Fpre)` in the source.

The measurable random variables, integrable shocks and population, nonnegative compartment
counts and cumulative cases bounded by population make the expectations finite. Observed-case
consistency is encoded by `C = if D then C₁ else C₀`; `hpre` expresses the source's absence of
policy effects before adoption, so the observed adjustment state is the untreated state at `a - 1`.
These regularity and consistency conditions make explicit the source's finite-population
potential-outcome interpretation.

The hypotheses `_hNpos`, `_hu_integrable` and `_hmean_zero` are the source's assumptions, kept
here, but neither conclusion needs them.

Source: B. Callaway and T. Li, "Policy evaluation during a pandemic", Journal of Econometrics
236 (2023), 105454, https://doi.org/10.1016/j.jeconom.2023.03.009, Section 4.2 (Assumption 1,
Proposition 1 and Theorem 2, Eqs. (9)–(10)); Appendix A.1, Eqs. (A.1)–(A.7);
Appendix B, Lemmas 1–2. -/
public theorem sird_policy_unconfoundedness_and_att
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T a : ℕ) (ha : 2 ≤ a) (haT : a ≤ T)
    (F : ℕ → Ω → Fin 4 → ℝ) (N : Ω → ℝ) (D : Ω → Bool)
    (C₁ : ℕ → Ω → ℝ) (u : ℕ → Ω → Fin 3 → ℝ)
    (Fpre : Ω → Fin 4 → ℝ) (β lam γ : ℝ)
    (hF : ∀ t, 1 ≤ t → t ≤ T → Measurable (F t))
    (hN : Integrable N μ) (_hNpos : ∀ᵐ ω ∂μ, 0 < N ω)
    (hD : Measurable D) (hFpre : Measurable Fpre)
    (hpre : Fpre =ᵐ[μ] F (a - 1))
    (hcounts : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, ∀ j, 0 ≤ F t ω j)
    (hpopulation : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
      N ω = F t ω 0 + F t ω 1 + F t ω 2 + F t ω 3)
    (hC₁ : ∀ t, a ≤ t → t ≤ T → Measurable (C₁ t))
    (hC₁bounds : ∀ t, a ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
      0 ≤ C₁ t ω ∧ C₁ t ω ≤ N ω)
    (hu : ∀ t, 2 ≤ t → t ≤ T → Measurable (u t))
    (_hu_integrable : ∀ t, 2 ≤ t → t ≤ T → Integrable (u t) μ)
    (hinfected : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
      F t ω 1 = F (t - 1) ω 1 + β * (F (t - 1) ω 1 / N ω) * F (t - 1) ω 0 +
        u t ω 0 - (F t ω 2 - F (t - 1) ω 2) - (F t ω 3 - F (t - 1) ω 3))
    (hrecovered : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
      F t ω 2 = F (t - 1) ω 2 + lam * F (t - 1) ω 1 + u t ω 1)
    (hdead : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
      F t ω 3 = F (t - 1) ω 3 + γ * F (t - 1) ω 1 + u t ω 2)
    (_hmean_zero : ∀ t, 2 ≤ t → t ≤ T →
      μ[u t | MeasurableSpace.comap
        (fun ω => (D ω, stateHistory F (t - 1) ω)) inferInstance] =ᵐ[μ] 0)
    (hshock_indep : ∀ t (ht : 2 ≤ t) (htT : t ≤ T),
      CondIndepFun (MeasurableSpace.comap (F (t - 1)) inferInstance)
        (hF (t - 1) (Nat.le_sub_of_add_le ht) ((Nat.sub_le t 1).trans htT)).comap_le
        (u t) (fun ω => (D ω, stateHistory F (t - 2) ω)) μ)
    (p : (Fin 4 → ℝ) → ℝ) (hp : Measurable p)
    (hpropensity : (fun ω => p (Fpre ω)) =ᵐ[μ]
      μ[(fun ω => if D ω then (1 : ℝ) else 0) |
        MeasurableSpace.comap Fpre inferInstance])
    (ε : ℝ) (hε : 0 < ε) (htreated : ε < μ.real (D ⁻¹' {true}))
    (hoverlap : ∀ᵐ ω ∂μ, p (Fpre ω) < 1 - ε) :
    let pre := MeasurableSpace.comap Fpre inferInstance
    let μ₁ := μ[|D ⁻¹' {true}]
    let μ₀ := μ[|D ⁻¹' {false}]
    let d : Ω → ℝ := fun ω => if D ω then 1 else 0
    let w₀ : Ω → ℝ := fun ω => p (Fpre ω) / (1 - p (Fpre ω)) * (1 - d ω)
    let weight : Ω → ℝ := fun ω =>
      d ω / (∫ η, d η ∂μ) - w₀ ω / (∫ η, w₀ η ∂μ)
    ∀ t, a ≤ t → t ≤ T →
      let C₀ : Ω → ℝ := fun ω => N ω - F t ω 0
      let C : Ω → ℝ := fun ω => if D ω then C₁ t ω else C₀ ω
      let m₀ := μ₀[C | pre]
      (μ₁[C₀ | pre] =ᵐ[μ₁] μ₀[C₀ | pre]) ∧
        (∫ ω, C₁ t ω - C₀ ω ∂μ₁) = ∫ ω, weight ω * (C ω - m₀ ω) ∂μ := by
  have key : ∀ t, a ≤ t → t ≤ T →
      ((μ[|D ⁻¹' {true}])[fun ω => N ω - F t ω 0 | MeasurableSpace.comap Fpre inferInstance]
        =ᵐ[μ[|D ⁻¹' {true}]]
          (μ[|D ⁻¹' {false}])[fun ω => N ω - F t ω 0 |
            MeasurableSpace.comap Fpre inferInstance]) ∧
      ∫ ω, C₁ t ω - (N ω - F t ω 0) ∂(μ[|D ⁻¹' {true}]) =
        ∫ ω, ((if D ω then (1 : ℝ) else 0) / ∫ η, (if D η then (1 : ℝ) else 0) ∂μ -
            (p (Fpre ω) / (1 - p (Fpre ω)) * (1 - (if D ω then (1 : ℝ) else 0))) /
              ∫ η, p (Fpre η) / (1 - p (Fpre η)) * (1 - (if D η then (1 : ℝ) else 0)) ∂μ) *
          ((if D ω then C₁ t ω else N ω - F t ω 0) -
            (μ[|D ⁻¹' {false}])[fun ω => if D ω then C₁ t ω else N ω - F t ω 0 |
              MeasurableSpace.comap Fpre inferInstance] ω) ∂μ := by
    intro t hat htT
    set C₀ : Ω → ℝ := fun ω => N ω - F t ω 0 with hC₀def
    have O : Overlap μ D Fpre p ε := ⟨hD, hFpre, hpropensity, hε, hoverlap, htreated⟩
    have hstep : ∀ s, 2 ≤ s → s ≤ T → ∀ᵐ ω ∂μ,
        F s ω = stepMap β lam γ (F (s - 1) ω) + shockMap (u s ω) := by
      intro s hs hsT
      filter_upwards [hpopulation s (by omega) hsT, hpopulation (s - 1) (by omega) (by omega),
        hinfected s hs hsT, hrecovered s hs hsT, hdead s hs hsT] with ω h1 h2 h3 h4 h5
      exact step_eq h2 h1 h3 h4 h5
    have hφ : Measurable (fun x : Fin 4 → ℝ => x 1 + x 2 + x 3) := by fun_prop
    have hFt : Measurable (F t) := hF t (by omega) htT
    have hCae : C₀ =ᵐ[μ] fun ω => F t ω 1 + F t ω 2 + F t ω 3 := by
      filter_upwards [hpopulation t (by omega) htT] with ω hω
      simp only [C₀]
      linarith
    have hS0 : Integrable (fun ω => F t ω 1 + F t ω 2 + F t ω 3) μ := by
      refine hN.mono' (hφ.comp hFt).aestronglyMeasurable ?_
      filter_upwards [hpopulation t (by omega) htT, hcounts t (by omega) htT] with ω h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (add_nonneg (h2 1) (h2 2)) (h2 3))]
      linarith [h2 0]
    have hC0 : Integrable C₀ μ := hS0.congr hCae.symm
    have hC1 : Integrable (C₁ t) μ := by
      refine hN.mono' (hC₁ t hat htT).aestronglyMeasurable ?_
      filter_upwards [hC₁bounds t hat htT] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    obtain ⟨Ψ, hΨm, h1, h0⟩ :=
      unconf_one O ha haT hF hu hstep hshock_indep hpre hat htT hφ hS0
    have hac1 : μ[|D ⁻¹' {true}] ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
    have hac0 : μ[|D ⁻¹' {false}] ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
    have hone : (μ[|D ⁻¹' {true}])[C₀ | MeasurableSpace.comap Fpre inferInstance]
        =ᵐ[μ[|D ⁻¹' {true}]]
          (μ[|D ⁻¹' {false}])[C₀ | MeasurableSpace.comap Fpre inferInstance] := by
      have e1 : (μ[|D ⁻¹' {true}])[C₀ | MeasurableSpace.comap Fpre inferInstance]
          =ᵐ[μ[|D ⁻¹' {true}]] fun ω => Ψ (Fpre ω) :=
        (condExp_congr_ae (hac1.ae_le hCae)).trans h1
      have e0 : (μ[|D ⁻¹' {false}])[C₀ | MeasurableSpace.comap Fpre inferInstance]
          =ᵐ[μ[|D ⁻¹' {false}]] fun ω => Ψ (Fpre ω) :=
        (condExp_congr_ae (hac0.ae_le hCae)).trans h0
      have e0' := ac_overlap O.hD O.hFpre O.hpropensity O.hε O.hoverlap
        stronglyMeasurable_condExp (hΨm.comp (comap_measurable Fpre)).stronglyMeasurable e0
      exact e1.trans e0'.symm
    exact ⟨hone, att_identity O hp hC0 hC1 hone⟩
  exact key

end WantedExt.Biology.SIRDPolicyUnconfoundednessWanted
