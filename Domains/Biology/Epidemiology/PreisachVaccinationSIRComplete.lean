/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PreisachVaccinationSIR
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Proofs of periodic orbits and global convergence for the Preisach SIR model

This module proves both main theorems of J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf,
*Dynamics of SIR model with vaccination and heterogeneous behavioral response of individuals modeled
by the Preisach operator*, J. Math. Biol. 83 (2021), article 11:

* `tendsto_endemic_or_periodicOrbit` (Theorem 1): Poincaré–Bendixson-type alternative for $R_0 > 1$.
* `tendsto_endemic_of_hasConvexLoops` (Theorem 2): absence of non-constant periodic solutions and
  global convergence to an endemic equilibrium for convex, narrow hysteresis loops.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted

open Set Filter MeasureTheory Metric Real
open scoped Topology
open Domains.Biology.Epidemiology.PreisachVaccinationSIR

/-- **Relative width of the hysteresis loops.** For a simple periodic input oscillating between `I₁`
and `I₂`, the gap between the descending and ascending branches of the Preisach operator at the
input value `x` is `∬ q` over `{I₁ < α₁ < x < α₂ < I₂}`. The loop width is the supremum, over
`0 ≤ I₁ < I₂ ≤ 1`, of the largest gap divided by `I₂ - I₁`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (21)–(22). -/
noncomputable def loopWidth (q : ℝ × ℝ → ℝ) : ℝ :=
  ⨆ p : {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1},
    (⨆ x : Icc p.1.1 p.1.2,
      ∫ α in {α : ℝ × ℝ | p.1.1 < α.1 ∧ α.1 < (x : ℝ) ∧ (x : ℝ) < α.2 ∧ α.2 < p.1.2}, q α) /
      (p.1.2 - p.1.1)

/-- **Convex hysteresis loops.** For every `0 ≤ I₁ < I₂ ≤ 1`, the part of the ascending branch that
varies with the input, `x ↦ ∬ q` over `{I₁ < α₁ < α₂ < x}`, is convex on `[I₁, I₂]`, and the varying
part of the descending branch, `x ↦ ∬ q` over `{I₁ < α₁ < x, α₁ < α₂ < I₂}`, is concave on
`[I₁, I₂]`. This is assumption (A): the input-output loop of the Preisach operator for a simple
periodic input between `I₁` and `I₂` has a convex ascending and a concave descending branch.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, assumption (A) and eq. (17). -/
def HasConvexLoops (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ I₁ I₂ : ℝ, 0 ≤ I₁ → I₁ < I₂ → I₂ ≤ 1 →
    ConvexOn ℝ (Icc I₁ I₂)
        (fun x => ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < α.2 ∧ α.2 < x}, q α) ∧
      ConcaveOn ℝ (Icc I₁ I₂)
        (fun x => ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ α.1 < α.2 ∧ α.2 < I₂}, q α)

/-- **Simple periodic densities.** The pair `(I, S)` is periodic on `[0, ∞)` with some period
`p > 0`, and over one period starting at some `t₀ ≥ 0` the density `I` strictly increases on
`[t₀, t₁]` and strictly decreases on `[t₁, t₀ + p]` for some `t₁ ∈ (t₀, t₀ + p)`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, the definition of simple periodic inputs before eq. (17). -/
def IsSimplePeriodic (I S : ℝ → ℝ) : Prop :=
  ∃ p > 0, (∀ t, 0 ≤ t → I (t + p) = I t ∧ S (t + p) = S t) ∧
    ∃ t₀ ≥ 0, ∃ t₁ ∈ Ioo t₀ (t₀ + p),
      StrictMonoOn I (Icc t₀ t₁) ∧ StrictAntiOn I (Icc t₁ (t₀ + p))

/-! ### Section 1: Relay semigroup, wiping-out, Lipschitzness, and equilibrium uniqueness -/

section RelayAndPreisach

private lemma params_δ_pos (P : Params) : 0 < P.δ := add_pos P.γ_pos P.μ_pos

private lemma params_qMax_pos (P : Params) : 0 < P.qMax :=
  lt_of_lt_of_le (P.q_pos (0, 1 / 2) ⟨le_rfl, by norm_num, by norm_num⟩)
    (P.q_le (0, 1 / 2) ⟨le_rfl, by norm_num, by norm_num⟩)

private lemma plane_subset_box : plane ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro α hα
  exact ⟨⟨hα.1, hα.2.1.le.trans hα.2.2⟩, ⟨hα.1.trans hα.2.1.le, hα.2.2⟩⟩

private lemma volume_plane_le_one : volume plane ≤ 1 := by
  calc volume plane ≤ volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := measure_mono plane_subset_box
    _ = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      norm_num

private lemma integrableOn_q_plane (P : Params) : IntegrableOn P.q plane volume := by
  have hfin : volume plane < ⊤ := lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top
  refine Integrable.mono' (integrableOn_const hfin.ne (C := P.qMax))
    P.measurable_q.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
  rw [Real.norm_eq_abs, abs_of_pos (P.q_pos α hα)]
  exact P.q_le α hα

private lemma integrableOn_q_mul_relay {P : Params} {ν : ℝ × ℝ → ℝ} {I : ℝ → ℝ} {t : ℝ}
    (hν : IsInitialState ν (I 0)) :
    IntegrableOn (fun α => P.q α * relay I α (ν α) t) plane volume := by
  have hmeas : AEMeasurable (fun α => relay I α (ν α) t) (volume.restrict plane) :=
    aemeasurable_relay hν.1 t
  refine (integrableOn_q_plane P).mono'
    (P.measurable_q.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.q_pos α hα)]
  rcases relay_eq_zero_or_eq_one (hν.2 α hα).1 (I := I) (t := t) with h0 | h1
  · rw [h0, abs_zero, mul_zero]; exact (P.q_pos α hα).le
  · rw [h1, abs_one, mul_one]

private lemma relay_isCompatible {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t : ℝ}
    (hα : α.1 < α.2) (ht : 0 ≤ t) (hν : ν₀ = 0 ∨ ν₀ = 1) :
    IsCompatible (I t) α (relay I α ν₀ t) := by
  refine ⟨relay_eq_zero_or_eq_one hν, fun hle => ?_, fun hle => ?_⟩
  · exact relay_eq_zero_of_le ht hle
  · exact relay_eq_one_of_le hα ht hle

private lemma continuousOn_I_of_isSolution {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) : ContinuousOn I (Ici 0) :=
  fun t ht => (h.hasDerivWithinAt_I t ht).continuousWithinAt

private lemma continuousOn_S_of_isSolution {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) : ContinuousOn S (Ici 0) :=
  fun t ht => (h.hasDerivWithinAt_S t ht).continuousWithinAt

/-- Semigroup property of the non-ideal relay for continuous inputs: restarting at $T \ge 0$
from `relay I α ν₀ T` yields the same evolution on $[0, \infty)$. -/
private lemma relay_shift {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ T s : ℝ}
    (hα : α.1 < α.2) (hT : 0 ≤ T) (hs : 0 ≤ s) (hI : ContinuousOn I (Icc T (T + s))) :
    relay (fun τ => I (T + τ)) α (relay I α ν₀ T) s = relay I α ν₀ (T + s) := by
  by_cases hoff_s : ∃ u ∈ Icc (0 : ℝ) s, I (T + u) ≤ α.1 ∧ ∀ τ ∈ Ioc u s, I (T + τ) < α.2
  · obtain ⟨u, hu, hu1, hu2⟩ := hoff_s
    have hoff_Ts : ∃ r ∈ Icc (0 : ℝ) (T + s), I r ≤ α.1 ∧ ∀ τ ∈ Ioc r (T + s), I τ < α.2 := by
      refine ⟨T + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hu1, fun τ hτ => ?_⟩
      have h1 := hu2 (τ - T) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rwa [add_sub_cancel] at h1
    have h1 : ∃ u ∈ Icc (0 : ℝ) s, I (T + u) ≤ α.1 ∧ ∀ τ ∈ Ioc u s, I (T + τ) < α.2 :=
      ⟨u, hu, hu1, hu2⟩
    simp only [relay, h1, hoff_Ts, ↓reduceIte]
  · by_cases hon_s : ∃ u ∈ Icc (0 : ℝ) s, α.2 ≤ I (T + u) ∧ ∀ τ ∈ Ioc u s, α.1 < I (T + τ)
    · obtain ⟨u, hu, hu1, hu2⟩ := hon_s
      have hoff_Ts : ¬ ∃ r ∈ Icc (0 : ℝ) (T + s), I r ≤ α.1 ∧ ∀ τ ∈ Ioc r (T + s), I τ < α.2 := by
        rintro ⟨r, hr, hr1, hr2⟩
        rcases le_or_gt r (T + u) with hle | hlt
        · rcases hle.lt_or_eq with hlt' | rfl
          · exact (hr2 (T + u) ⟨hlt', by linarith [hu.2]⟩).not_ge hu1
          · linarith
        · exact (hu2 (r - T) ⟨by linarith, by linarith [hr.2]⟩).not_ge
            (by simpa [add_sub_cancel] using hr1)
      have hon_Ts : ∃ r ∈ Icc (0 : ℝ) (T + s), α.2 ≤ I r ∧ ∀ τ ∈ Ioc r (T + s), α.1 < I τ := by
        refine ⟨T + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hu1, fun τ hτ => ?_⟩
        have h1 := hu2 (τ - T) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        rwa [add_sub_cancel] at h1
      have h1 : ∃ u ∈ Icc (0 : ℝ) s, α.2 ≤ I (T + u) ∧ ∀ τ ∈ Ioc u s, α.1 < I (T + τ) :=
        ⟨u, hu, hu1, hu2⟩
      unfold relay
      simp only [hoff_s, hoff_Ts, hon_Ts, h1, ↓reduceIte]
    · -- Neither switch occurs on `[0, s]`: `I (T + u) ∈ (α.1, α.2)` for all `u ∈ [0, s]`.
      have hmid : ∀ u ∈ Icc (0 : ℝ) s, α.1 < I (T + u) ∧ I (T + u) < α.2 := by
        by_contra hnot
        push Not at hnot
        let K : Set ℝ := {u ∈ Icc (0 : ℝ) s | I (T + u) ≤ α.1 ∨ α.2 ≤ I (T + u)}
        have hKne : K.Nonempty := by
          obtain ⟨u, hu, hbad⟩ := hnot
          by_cases h1 : I (T + u) ≤ α.1
          · exact ⟨u, hu, Or.inl h1⟩
          · exact ⟨u, hu, Or.inr (hbad (not_le.mp h1))⟩
        have hcont : ContinuousOn (fun u => I (T + u)) (Icc 0 s) :=
          hI.comp (continuousOn_const.add continuousOn_id) fun u hu =>
            ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hKclosed : IsClosed K := by
          have hcl1 : IsClosed {u ∈ Icc (0 : ℝ) s | I (T + u) ≤ α.1} :=
            hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          have hcl2 : IsClosed {u ∈ Icc (0 : ℝ) s | α.2 ≤ I (T + u)} :=
            hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          convert hcl1.union hcl2 using 1
          ext u; simp only [K, mem_ofPred_eq, mem_union, and_or_left]
        have hKcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hKclosed fun _ hu => hu.1
        obtain ⟨u₀, hu₀, hmax⟩ := hKcomp.exists_isMaxOn hKne continuousOn_id
        rcases hu₀.2 with h1 | h2
        · apply hoff_s
          refine ⟨u₀, hu₀.1, h1, fun τ hτ => ?_⟩
          by_contra hge; push Not at hge
          have hmem : τ ∈ K := ⟨⟨hu₀.1.1.trans hτ.1.le, hτ.2⟩, Or.inr hge⟩
          exact hτ.1.not_ge (hmax hmem)
        · apply hon_s
          refine ⟨u₀, hu₀.1, h2, fun τ hτ => ?_⟩
          by_contra hle; push Not at hle
          have hmem : τ ∈ K := ⟨⟨hu₀.1.1.trans hτ.1.le, hτ.2⟩, Or.inl hle⟩
          exact hτ.1.not_ge (hmax hmem)
      have hoff_iff : (∃ r ∈ Icc (0 : ℝ) (T + s), I r ≤ α.1 ∧ ∀ τ ∈ Ioc r (T + s), I τ < α.2) ↔
          (∃ r ∈ Icc (0 : ℝ) T, I r ≤ α.1 ∧ ∀ τ ∈ Ioc r T, I τ < α.2) := by
        constructor
        · rintro ⟨r, hr, hr1, hr2⟩
          have hrT : r ≤ T := by
            by_contra hgt; push Not at hgt
            have := (hmid (r - T) ⟨by linarith, by linarith [hr.2]⟩).1
            rw [add_sub_cancel] at this; linarith
          exact ⟨r, ⟨hr.1, hrT⟩, hr1, fun τ hτ => hr2 τ ⟨hτ.1, hτ.2.trans (by linarith)⟩⟩
        · rintro ⟨r, hr, hr1, hr2⟩
          refine ⟨r, ⟨hr.1, hr.2.trans (by linarith)⟩, hr1, fun τ hτ => ?_⟩
          rcases le_or_gt τ T with hτT | hτT
          · exact hr2 τ ⟨hτ.1, hτT⟩
          · have := (hmid (τ - T) ⟨by linarith, by linarith [hτ.2]⟩).2
            rwa [add_sub_cancel] at this
      have hon_iff : (∃ r ∈ Icc (0 : ℝ) (T + s), α.2 ≤ I r ∧ ∀ τ ∈ Ioc r (T + s), α.1 < I τ) ↔
          (∃ r ∈ Icc (0 : ℝ) T, α.2 ≤ I r ∧ ∀ τ ∈ Ioc r T, α.1 < I τ) := by
        constructor
        · rintro ⟨r, hr, hr1, hr2⟩
          have hrT : r ≤ T := by
            by_contra hgt; push Not at hgt
            have := (hmid (r - T) ⟨by linarith, by linarith [hr.2]⟩).2
            rw [add_sub_cancel] at this; linarith
          exact ⟨r, ⟨hr.1, hrT⟩, hr1, fun τ hτ => hr2 τ ⟨hτ.1, hτ.2.trans (by linarith)⟩⟩
        · rintro ⟨r, hr, hr1, hr2⟩
          refine ⟨r, ⟨hr.1, hr.2.trans (by linarith)⟩, hr1, fun τ hτ => ?_⟩
          rcases le_or_gt τ T with hτT | hτT
          · exact hr2 τ ⟨hτ.1, hτT⟩
          · have := (hmid (τ - T) ⟨by linarith, by linarith [hτ.2]⟩).1
            rwa [add_sub_cancel] at this
      have hL : relay (fun τ => I (T + τ)) α (relay I α ν₀ T) s = relay I α ν₀ T := by
        unfold relay
        rw [ite_eq_right hoff_s, ite_eq_right hon_s]
      rw [hL]
      unfold relay
      by_cases c1 : ∃ r ∈ Icc (0 : ℝ) T, I r ≤ α.1 ∧ ∀ τ ∈ Ioc r T, I τ < α.2
      · rw [ite_eq_left c1, ite_eq_left (hoff_iff.mpr c1)]
      · rw [ite_eq_right c1, ite_eq_right (mt hoff_iff.mp c1)]
        by_cases c2 : ∃ r ∈ Icc (0 : ℝ) T, α.2 ≤ I r ∧ ∀ τ ∈ Ioc r T, α.1 < I τ
        · rw [ite_eq_left c2, ite_eq_left (hon_iff.mpr c2)]
        · rw [ite_eq_right c2, ite_eq_right (mt hon_iff.mp c2)]

/-- Time-shift invariance of `IsSolution`. -/
private lemma isSolution_shift {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) {T : ℝ} (hT : 0 ≤ T) :
    IsSolution P (fun α => relay I α (ν α) T) (fun s => I (T + s)) (fun s => S (T + s)) := by
  have hIcont := continuousOn_I_of_isSolution h
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨aemeasurable_relay h.initialState.1 T, fun α hα => ?_⟩
    simpa using relay_isCompatible hα.2.1 hT (h.initialState.2 α hα).1
  · simpa using h.mem_domain_of_nonneg hT
  · intro s hs
    have hd := h.hasDerivWithinAt_I (T + s) (by linarith)
    have hcomp : HasDerivWithinAt (fun τ => T + τ) 1 (Ici 0) s :=
      ((hasDerivAt_id s).const_add T).hasDerivWithinAt
    have hmaps : MapsTo (fun τ => T + τ) (Ici 0) (Ici 0) := fun τ hτ => by
      change 0 ≤ T + τ; linarith [show 0 ≤ τ from hτ]
    simpa only [Function.comp_def, mul_one] using hd.comp s hcomp hmaps
  · intro s hs
    have hpreis : preisach P.q P.vNat (fun α => relay I α (ν α) T) (fun τ => I (T + τ)) s =
        preisach P.q P.vNat ν I (T + s) := by
      unfold preisach
      congr 1
      refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
      rw [relay_shift hα.2.1 hT hs (hIcont.mono fun t ht => hT.trans ht.1)]
    rw [hpreis]
    have hd := h.hasDerivWithinAt_S (T + s) (by linarith)
    have hcomp : HasDerivWithinAt (fun τ => T + τ) 1 (Ici 0) s :=
      ((hasDerivAt_id s).const_add T).hasDerivWithinAt
    have hmaps : MapsTo (fun τ => T + τ) (Ici 0) (Ici 0) := fun τ hτ => by
      change 0 ≤ T + τ; linarith [show 0 ≤ τ from hτ]
    simpa only [Function.comp_def, mul_one] using hd.comp s hcomp hmaps

/-- Wiping-out monotonicity on ascending branches: if $I$ rises from $m_1 = I(t_0)$ to
$M_1 = I(t_1)$, then falls to $m_2 = I(t_2) \ge m_1$, and rises again to $x = I(t_3)$ on
$[t_2, t_3]$, then at the same input value $x = I(s)$ on $[t_0, t_1]$ every relay state on the
second ascending branch is $\ge$ its state on the first ascending branch. -/
private lemma relay_asc_ge_of_min_ge {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t₀ t₁ t₂ s t₃ : ℝ}
    (hα : α.1 < α.2) (ht₀ : 0 ≤ t₀) (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (hs : s ∈ Icc t₀ t₁) (ht₃ : t₂ ≤ t₃)
    (hmono1 : MonotoneOn I (Icc t₀ t₁)) (hanti : AntitoneOn I (Icc t₁ t₂))
    (hmono2 : MonotoneOn I (Icc t₂ t₃))
    (hmin : I t₀ ≤ I t₂) (hxeq : I t₃ = I s) (hν : ν₀ = 0 ∨ ν₀ = 1) :
    relay I α ν₀ s ≤ relay I α ν₀ t₃ := by
  have hr_s := relay_of_monotoneOn (ν₀ := ν₀) hα ht₀ hs.1 (hmono1.mono (Icc_subset_Icc_right hs.2))
  have hr_t1 := relay_of_monotoneOn (ν₀ := ν₀) hα ht₀ h01 hmono1
  have hr_t2 := relay_of_antitoneOn (ν₀ := ν₀) hα (ht₀.trans h01) h12 hanti
  have hr_t3 := relay_of_monotoneOn (ν₀ := ν₀) hα (ht₀.trans (h01.trans h12)) ht₃ hmono2
  rw [hr_s, hr_t3, hxeq]
  by_cases h2 : α.2 ≤ I s
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    rw [hr_t2, hr_t1]
    by_cases h1 : I t₂ ≤ α.1
    · have h0 : I t₀ ≤ α.1 := hmin.trans h1
      rw [relay_eq_zero_of_le ht₀ h0]
      simp [h1]
    · simp only [h1, ↓reduceIte]
      split_ifs
      · rcases relay_eq_zero_or_eq_one hν (I := I) (α := α) (t := t₀) with h | h <;> linarith
      · exact le_rfl

/-- Wiping-out monotonicity on descending branches (dual to `relay_asc_ge_of_min_ge`): if $I$ falls
from $M_1 = I(t_1)$ to $m_2 = I(t_2)$, rises to $M_2 = I(t_3) \le M_1$, and falls to $x = I(t_4)$,
then at the same input value $x = I(s)$ on $[t_1, t_2]$ every relay state on the second descending
branch is $\le$ its state on the first descending branch. -/
private lemma relay_desc_le_of_max_le {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t₁ t₂ t₃ s t₄ : ℝ}
    (hα : α.1 < α.2) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃)
    (hs : s ∈ Icc t₁ t₂) (ht₄ : t₃ ≤ t₄)
    (hanti1 : AntitoneOn I (Icc t₁ t₂)) (hmono : MonotoneOn I (Icc t₂ t₃))
    (hanti2 : AntitoneOn I (Icc t₃ t₄))
    (hmax : I t₃ ≤ I t₁) (hxeq : I t₄ = I s) (hν : ν₀ = 0 ∨ ν₀ = 1) :
    relay I α ν₀ t₄ ≤ relay I α ν₀ s := by
  have hr_s := relay_of_antitoneOn (ν₀ := ν₀) hα ht₁ hs.1 (hanti1.mono (Icc_subset_Icc_right hs.2))
  have hr_t2 := relay_of_antitoneOn (ν₀ := ν₀) hα ht₁ h12 hanti1
  have hr_t3 := relay_of_monotoneOn (ν₀ := ν₀) hα (ht₁.trans h12) h23 hmono
  have hr_t4 := relay_of_antitoneOn (ν₀ := ν₀) hα (ht₁.trans (h12.trans h23)) ht₄ hanti2
  rw [hr_s, hr_t4, hxeq]
  by_cases h1 : I s ≤ α.1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    rw [hr_t3, hr_t2]
    by_cases h2 : α.2 ≤ I t₃
    · have h0 : α.2 ≤ I t₁ := h2.trans hmax
      rw [relay_eq_one_of_le hα ht₁ h0]
      simp [h2]
    · simp only [h2, ↓reduceIte]
      split_ifs
      · rcases relay_eq_zero_or_eq_one hν (I := I) (α := α) (t := t₁) with h | h <;> linarith
      · exact le_rfl

/-- General Lipschitz bound on the Preisach operator from any time $T \ge 0$: if
$|I(\tau) - I(T)| \le M$ for all $\tau \in [T, t]$, then
$|\text{preisach}(t) - \text{preisach}(T)| \le 4 q_{\max} M$. -/
private lemma abs_preisach_sub_le_of_sup {P : Params} {ν : ℝ × ℝ → ℝ} {I : ℝ → ℝ} {T t M : ℝ}
    (hν : IsInitialState ν (I 0)) (hT : 0 ≤ T) (hTt : T ≤ t) (hM : 0 ≤ M)
    (hI : ContinuousOn I (Icc 0 t)) (hsup : ∀ τ ∈ Icc T t, |I τ - I T| ≤ M) :
    |preisach P.q P.vNat ν I t - preisach P.q P.vNat ν I T| ≤ 4 * P.qMax * M := by
  have hint_t := integrableOn_q_mul_relay (P := P) (t := t) hν
  have hint_T := integrableOn_q_mul_relay (P := P) (t := T) hν
  have hsub : preisach P.q P.vNat ν I t - preisach P.q P.vNat ν I T =
      ∫ α in plane, P.q α * (relay I α (ν α) t - relay I α (ν α) T) := by
    unfold preisach
    rw [add_sub_add_left_eq_sub, ← integral_sub hint_t hint_T]
    refine setIntegral_congr_fun measurableSet_plane fun α _ => by ring
  rw [hsub]
  let S₁ : Set (ℝ × ℝ) := Icc (I T - M) (I T + M) ×ˢ Icc (0 : ℝ) 1
  let S₂ : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (I T - M) (I T + M)
  let S : Set (ℝ × ℝ) := S₁ ∪ S₂
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)
  -- For any `α ∈ plane \ S`, the relay does not switch on `[T, t]`.
  have hno_switch : ∀ α ∈ plane, α ∉ S → relay I α (ν α) t = relay I α (ν α) T := by
    intro α hα hnotS
    have h1 : α.1 < I T - M ∨ I T + M < α.1 := by
      by_contra h; push Not at h
      exact hnotS (Or.inl ⟨h, ⟨hα.1.trans hα.2.1.le, hα.2.2⟩⟩)
    have h2 : α.2 < I T - M ∨ I T + M < α.2 := by
      by_contra h; push Not at h
      exact hnotS (Or.inr ⟨⟨hα.1, hα.2.1.le.trans hα.2.2⟩, h⟩)
    have hsh := relay_shift (ν₀ := ν α) hα.2.1 hT (sub_nonneg.mpr hTt)
      (by simpa [add_sub_cancel] using hI.mono (Icc_subset_Icc_left hT))
    rw [add_sub_cancel] at hsh
    rw [← hsh]
    rcases h1 with h1lt | h1gt
    · rcases h2 with h2lt | h2gt
      · -- `α.2 < I T - M ≤ I τ` on `[T, t]`: relay is `1` at `T` and at `t`.
        have hT2 : α.2 ≤ I T := by linarith
        have ht2 : α.2 ≤ I t := by
          have := (abs_le.mp (hsup t ⟨hTt, le_rfl⟩)).1; linarith
        rw [relay_eq_one_of_le hα.2.1 hT hT2,
          relay_eq_one_of_le hα.2.1 (sub_nonneg.mpr hTt) (by simpa [add_sub_cancel] using ht2)]
      · -- `α.1 < I T - M ≤ I τ ≤ I T + M < α.2` on `[T, t]`: never switches!
        have hmid : ∀ u ∈ Icc (0 : ℝ) (t - T), α.1 < I (T + u) ∧ I (T + u) < α.2 := by
          intro u hu
          have hmem : T + u ∈ Icc T t := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have habs := abs_le.mp (hsup (T + u) hmem)
          exact ⟨by linarith, by linarith⟩
        have hoff : ¬ ∃ u ∈ Icc (0 : ℝ) (t - T), I (T + u) ≤ α.1 ∧
            ∀ τ ∈ Ioc u (t - T), I (T + τ) < α.2 := by
          rintro ⟨u, hu, hle, _⟩; linarith [(hmid u hu).1]
        have hon : ¬ ∃ u ∈ Icc (0 : ℝ) (t - T), α.2 ≤ I (T + u) ∧
            ∀ τ ∈ Ioc u (t - T), α.1 < I (T + τ) := by
          rintro ⟨u, hu, hle, _⟩; linarith [(hmid u hu).2]
        simp only [relay, hoff, hon, ↓reduceIte]
    · -- `I T + M < α.1 < α.2`: relay is `0` at `T` and at `t`.
      have hT1 : I T ≤ α.1 := by linarith
      have ht1 : I t ≤ α.1 := by
        have := (abs_le.mp (hsup t ⟨hTt, le_rfl⟩)).2; linarith
      rw [relay_eq_zero_of_le hT hT1,
        relay_eq_zero_of_le (sub_nonneg.mpr hTt) (by simpa [add_sub_cancel] using ht1)]
  have hbound : ∀ α ∈ plane,
      ‖P.q α * (relay I α (ν α) t - relay I α (ν α) T)‖ ≤
        S.indicator (fun _ => P.qMax) α := by
    intro α hα
    by_cases hαS : α ∈ S
    · rw [Set.indicator_of_mem hαS, Real.norm_eq_abs, abs_mul, abs_of_pos (P.q_pos α hα)]
      have hdiff : |relay I α (ν α) t - relay I α (ν α) T| ≤ 1 := by
        rcases relay_eq_zero_or_eq_one (hν.2 α hα).1 (I := I) (t := t) with h1 | h1 <;>
        rcases relay_eq_zero_or_eq_one (hν.2 α hα).1 (I := I) (t := T) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
      calc P.q α * |relay I α (ν α) t - relay I α (ν α) T|
          ≤ P.q α * 1 := mul_le_mul_of_nonneg_left hdiff (P.q_pos α hα).le
        _ = P.q α := mul_one _
        _ ≤ P.qMax := P.q_le α hα
    · rw [Set.indicator_of_notMem hαS, hno_switch α hα hαS, sub_self, mul_zero, norm_zero]
  have hvol_S₁ : volume S₁ = ENNReal.ofReal (2 * M) := by
    simp only [S₁, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    have : I T + M - (I T - M) = 2 * M := by ring
    rw [this]; norm_num
  have hvol_S₂ : volume S₂ = ENNReal.ofReal (2 * M) := by
    simp only [S₂, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    have : I T + M - (I T - M) = 2 * M := by ring
    rw [this]; norm_num
  have hvol_S : (volume (plane ∩ S)).toReal ≤ 4 * M := by
    have h1 : volume (plane ∩ S) ≤ volume S₁ + volume S₂ :=
      (measure_mono Set.inter_subset_right).trans (measure_union_le S₁ S₂)
    rw [hvol_S₁, hvol_S₂, ← ENNReal.ofReal_add (by linarith) (by linarith)] at h1
    have hfin : ENNReal.ofReal (2 * M + 2 * M) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h2 := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_ofReal (by linarith)] at h2
    linarith
  have hfin_plane : volume plane < ⊤ := lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top
  have hint_ind : IntegrableOn (S.indicator (fun _ => P.qMax)) plane volume :=
    (integrableOn_const hfin_plane.ne (C := P.qMax)).indicator hS_meas
  calc |∫ α in plane, P.q α * (relay I α (ν α) t - relay I α (ν α) T)|
      = ‖∫ α in plane, P.q α * (relay I α (ν α) t - relay I α (ν α) T)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ α in plane, ‖P.q α * (relay I α (ν α) t - relay I α (ν α) T)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ α in plane, S.indicator (fun _ => P.qMax) α := by
        refine setIntegral_mono_on ?_ hint_ind measurableSet_plane hbound
        exact ((hint_t.sub hint_T).congr_fun
          (fun α _ => (mul_sub _ _ _).symm) measurableSet_plane).norm
    _ = (volume (plane ∩ S)).toReal * P.qMax := by
        rw [setIntegral_indicator hS_meas, setIntegral_const, smul_eq_mul, measureReal_def]
    _ ≤ (4 * M) * P.qMax := mul_le_mul_of_nonneg_right hvol_S (params_qMax_pos P).le
    _ = 4 * P.qMax * M := by ring

/-- Equilibrium uniqueness: if a solution hits the equilibrium line $S(t_0) = \delta / \beta$
with zero derivative $S'(t_0) = 0$, then $(I(t), S(t)) = (I(t_0), \delta / \beta)$ for all
$t \ge t_0$. -/
private lemma eq_const_of_S_eq_and_deriv_eq_zero {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hS0 : S t₀ = P.δ / P.β)
    (hS'0 : -(P.β * I t₀ * S t₀) - preisach P.q P.vNat ν I t₀ * S t₀ - P.μ * S t₀ + P.μ = 0) :
    ∀ t, t₀ ≤ t → I t = I t₀ ∧ S t = P.δ / P.β := by
  have hβ := P.β_pos
  have hδ := params_δ_pos P
  have hμ := P.μ_pos
  have hqM := params_qMax_pos P
  set Ss := P.δ / P.β with hSs
  set C : ℝ := P.β + P.β + (P.vNat + P.qMax) + P.μ + P.β + 4 * P.qMax with hC
  have hC_pos : 0 < C := by
    have := P.vNat_nonneg; dsimp [C]; linarith
  set ε : ℝ := 1 / (2 * C) with hε
  have hε_pos : 0 < ε := by positivity
  -- Key step: if `(I, S)` equals `(I t₀, Ss)` at `T ≥ t₀` with `S'(T) = 0`, it stays equal on `[T,
  -- T + ε]`.
  have hstep : ∀ T, t₀ ≤ T → I T = I t₀ → S T = Ss →
      -(P.β * I T * S T) - preisach P.q P.vNat ν I T * S T - P.μ * S T + P.μ = 0 →
      ∀ t ∈ Icc T (T + ε), I t = I t₀ ∧ S t = Ss := by
    intro T hT hIT hST hS'T
    have hT0 : 0 ≤ T := ht₀.trans hT
    have hIcont := continuousOn_I_of_isSolution h
    have hScont := continuousOn_S_of_isSolution h
    let f : ℝ → ℝ := fun τ => |I τ - I T| + |S τ - S T|
    have hfcont : ContinuousOn f (Icc T (T + ε)) :=
      (continuous_abs.comp_continuousOn
        ((hIcont.mono (show Icc T (T + ε) ⊆ Ici 0 from fun τ hτ => hT0.trans hτ.1)).sub
          continuousOn_const)).add
        (continuous_abs.comp_continuousOn
          ((hScont.mono (show Icc T (T + ε) ⊆ Ici 0 from fun τ hτ => hT0.trans hτ.1)).sub
            continuousOn_const))
    obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨T, le_rfl, by linarith⟩ hfcont
    set M : ℝ := f tm with hM
    have hM_nn : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hM_bound : ∀ τ ∈ Icc T (T + ε), |I τ - I T| + |S τ - S T| ≤ M := fun τ hτ => hmax hτ
    have hI_le : ∀ τ ∈ Icc T (T + ε), |I τ - I T| ≤ M := fun τ hτ => by
      have := hM_bound τ hτ; linarith [abs_nonneg (S τ - S T)]
    have hS_le : ∀ τ ∈ Icc T (T + ε), |S τ - S T| ≤ M := fun τ hτ => by
      have := hM_bound τ hτ; linarith [abs_nonneg (I τ - I T)]
    -- Derivative bounds on `[T, T + ε]`.
    have hI'_bound : ∀ τ ∈ Icc T (T + ε), |P.β * I τ * S τ - P.δ * I τ| ≤ P.β * M := by
      intro τ hτ
      have hdom := h.mem_domain_of_nonneg (hT0.trans hτ.1)
      have hI1 : I τ ≤ 1 := by linarith [hdom.2.1, hdom.2.2]
      have hfac : P.β * I τ * S τ - P.δ * I τ = P.β * I τ * (S τ - S T) := by
        rw [hST, hSs]; field_simp [hβ.ne']
      rw [hfac, abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hdom.1]
      calc P.β * I τ * |S τ - S T| ≤ P.β * 1 * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left hI1 hβ.le) (hS_le τ hτ) (abs_nonneg _)
              (by positivity)
        _ = P.β * M := by ring
    have hS'_bound : ∀ τ ∈ Icc T (T + ε),
        |-(P.β * I τ * S τ) - preisach P.q P.vNat ν I τ * S τ - P.μ * S τ + P.μ| ≤
          (P.β + (P.vNat + P.qMax) + P.μ + P.β + 4 * P.qMax) * M := by
      intro τ hτ
      have hdom := h.mem_domain_of_nonneg (hT0.trans hτ.1)
      have hI1 : I τ ≤ 1 := by linarith [hdom.2.1, hdom.2.2]
      have hS1 : S τ ≤ 1 := by linarith [hdom.1, hdom.2.2]
      have hST_dom := h.mem_domain_of_nonneg hT0
      have hST1 : S T ≤ 1 := by linarith [hST_dom.1, hST_dom.2.2]
      have hv_nn : 0 ≤ preisach P.q P.vNat ν I τ :=
        P.vNat_nonneg.trans (le_preisach (fun α hα => (P.q_pos α hα).le)
          (fun α hα => (h.initialState.2 α hα).1))
      have hv_le : preisach P.q P.vNat ν I τ ≤ P.vNat + P.qMax := by
        have h1 := preisach_le (vNat := P.vNat) (M := P.qMax)
          (fun α hα => ⟨(P.q_pos α hα).le, P.q_le α hα⟩)
          (fun α hα => (h.initialState.2 α hα).1)
          (hT0.trans hτ.1) hdom.1.le
        nlinarith [hqM, hI1]
      have hv_lip : |preisach P.q P.vNat ν I τ - preisach P.q P.vNat ν I T| ≤ 4 * P.qMax * M :=
        abs_preisach_sub_le_of_sup h.initialState hT0 hτ.1 hM_nn
          (hIcont.mono fun x hx => hx.1) fun r hr => hI_le r ⟨hr.1, hr.2.trans hτ.2⟩
      have hdiff : -(P.β * I τ * S τ) - preisach P.q P.vNat ν I τ * S τ - P.μ * S τ + P.μ =
          -(P.β * I τ + preisach P.q P.vNat ν I τ + P.μ) * (S τ - S T) -
            P.β * S T * (I τ - I T) -
            S T * (preisach P.q P.vNat ν I τ - preisach P.q P.vNat ν I T) := by
        linarith [hS'T]
      rw [hdiff]
      have ht1 : |-(P.β * I τ + preisach P.q P.vNat ν I τ + P.μ) * (S τ - S T)| ≤
          (P.β + (P.vNat + P.qMax) + P.μ) * M := by
        have hpos : 0 ≤ P.β * I τ + preisach P.q P.vNat ν I τ + P.μ := by
          linarith [mul_pos hβ hdom.1, hv_nn, hμ]
        rw [abs_mul, abs_neg, abs_of_nonneg hpos]
        exact mul_le_mul (by nlinarith [hdom.1, hI1, hβ, hv_le]) (hS_le τ hτ) (abs_nonneg _)
          (by linarith [P.vNat_nonneg])
      have ht2 : |P.β * S T * (I τ - I T)| ≤ P.β * M := by
        rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hST_dom.2.1]
        calc P.β * S T * |I τ - I T| ≤ P.β * 1 * M :=
              mul_le_mul (mul_le_mul_of_nonneg_left hST1 hβ.le) (hI_le τ hτ) (abs_nonneg _)
                (by positivity)
          _ = P.β * M := by ring
      have ht3 : |S T * (preisach P.q P.vNat ν I τ - preisach P.q P.vNat ν I T)| ≤
          4 * P.qMax * M := by
        rw [abs_mul, abs_of_pos hST_dom.2.1]
        calc S T * |preisach P.q P.vNat ν I τ - preisach P.q P.vNat ν I T|
            ≤ 1 * (4 * P.qMax * M) :=
              mul_le_mul hST1 hv_lip (abs_nonneg _) zero_le_one
          _ = 4 * P.qMax * M := one_mul _
      calc |-(P.β * I τ + preisach P.q P.vNat ν I τ + P.μ) * (S τ - S T) -
              P.β * S T * (I τ - I T) -
              S T * (preisach P.q P.vNat ν I τ - preisach P.q P.vNat ν I T)|
          ≤ |-(P.β * I τ + preisach P.q P.vNat ν I τ + P.μ) * (S τ - S T) -
              P.β * S T * (I τ - I T)| +
            |S T * (preisach P.q P.vNat ν I τ - preisach P.q P.vNat ν I T)| := abs_sub _ _
        _ ≤ |-(P.β * I τ + preisach P.q P.vNat ν I τ + P.μ) * (S τ - S T)| +
            |P.β * S T * (I τ - I T)| +
            |S T * (preisach P.q P.vNat ν I τ - preisach P.q P.vNat ν I T)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (P.β + (P.vNat + P.qMax) + P.μ) * M + P.β * M + 4 * P.qMax * M :=
            add_le_add (add_le_add ht1 ht2) ht3
        _ = (P.β + (P.vNat + P.qMax) + P.μ + P.β + 4 * P.qMax) * M := by ring
    -- Apply MVT on `[T, tm]` to get `M ≤ C * M * ε = M / 2`, hence `M = 0`!
    have hI_tm : |I tm - I T| ≤ (P.β * M) * (tm - T) := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := I) (s := Icc T tm)
        (fun τ hτ => (h.hasDerivWithinAt_I τ (hT0.trans hτ.1)).mono fun x hx => hT0.trans hx.1)
        (fun τ hτ => by
          rw [Real.norm_eq_abs]; exact hI'_bound τ ⟨hτ.1, hτ.2.trans htm.2⟩)
        (convex_Icc T tm) ⟨le_rfl, htm.1⟩ ⟨htm.1, le_rfl⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htm.1)] using hmvt
    have hS_tm : |S tm - S T| ≤
        ((P.β + (P.vNat + P.qMax) + P.μ + P.β + 4 * P.qMax) * M) * (tm - T) := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := S) (s := Icc T tm)
        (fun τ hτ => (h.hasDerivWithinAt_S τ (hT0.trans hτ.1)).mono fun x hx => hT0.trans hx.1)
        (fun τ hτ => by
          rw [Real.norm_eq_abs]; exact hS'_bound τ ⟨hτ.1, hτ.2.trans htm.2⟩)
        (convex_Icc T tm) ⟨le_rfl, htm.1⟩ ⟨htm.1, le_rfl⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htm.1)] using hmvt
    have hM_le : M ≤ C * M * ε := by
      have h1 : M ≤ C * M * (tm - T) := by
        have : M = |I tm - I T| + |S tm - S T| := rfl
        linarith [hI_tm, hS_tm]
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [htm.2]) (mul_nonneg hC_pos.le hM_nn))
    have hCε : C * M * ε = M / 2 := by
      rw [hε]; field_simp [hC_pos.ne']
    have hM0 : M = 0 := by linarith [hM_nn, hM_le, hCε]
    intro t ht
    have h0 := hM_bound t ht
    rw [hM0] at h0
    have hIeq : I t = I T := by
      have ha : |I t - I T| = 0 := by linarith [abs_nonneg (I t - I T), abs_nonneg (S t - S T)]
      exact sub_eq_zero.mp (abs_eq_zero.mp ha)
    have hSeq : S t = S T := by
      have ha : |S t - S T| = 0 := by linarith [abs_nonneg (I t - I T), abs_nonneg (S t - S T)]
      exact sub_eq_zero.mp (abs_eq_zero.mp ha)
    exact ⟨hIeq.trans hIT, hSeq.trans hST⟩
  -- Induct over steps of length `ε`!
  have hind : ∀ n : ℕ, ∀ t ∈ Icc t₀ (t₀ + n * ε), I t = I t₀ ∧ S t = Ss := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have hteq : t = t₀ := le_antisymm (by simpa using ht.2) ht.1
      subst hteq; exact ⟨rfl, hS0⟩
    | succ n ih =>
      intro t ht
      rcases le_or_gt t (t₀ + n * ε) with hle | hgt
      · exact ih t ⟨ht.1, hle⟩
      · set T := t₀ + n * ε with hT_def
        have hT_ge : t₀ ≤ T := by linarith [mul_nonneg (Nat.cast_nonneg n) hε_pos.le]
        have hTeq := ih T ⟨hT_ge, le_rfl⟩
        -- Since `I` is constant on `[t₀, T]`, `preisach` at `T` equals `preisach` at `t₀`!
        have hv_eq : preisach P.q P.vNat ν I T = preisach P.q P.vNat ν I t₀ := by
          have hlip := abs_preisach_sub_le_of_sup (P := P) h.initialState ht₀ hT_ge le_rfl
            ((continuousOn_I_of_isSolution h).mono fun x hx => hx.1)
            fun τ hτ => by rw [(ih τ hτ).1, sub_self, abs_zero]
          simp only [mul_zero] at hlip
          exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hlip (abs_nonneg _)))
        have hS'T : -(P.β * I T * S T) - preisach P.q P.vNat ν I T * S T - P.μ * S T + P.μ = 0 := by
          rw [hTeq.1, hTeq.2, hv_eq, ← hS0]; exact hS'0
        have ht_mem : t ∈ Icc T (T + ε) := ⟨hgt.le, by
          have h1 : t₀ + ↑(n + 1) * ε = T + ε := by push_cast; ring
          linarith [ht.2]⟩
        exact hstep T hT_ge hTeq.1 hTeq.2 hS'T t ht_mem
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - t₀) / ε)
  have hle : t ≤ t₀ + n * ε := by
    have := (div_lt_iff₀ hε_pos).mp hn; linarith
  exact hind n t ⟨ht, hle⟩

end RelayAndPreisach

/-! ### Section 2: Crossing sequence, planar branch comparison, and nested-interval dichotomy -/

section CrossingAndComparison

/-- The right-hand side of the $S$-equation along a solution. -/
private noncomputable def rhsS (P : Params) (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(P.β * I t * S t) - preisach P.q P.vNat ν I t * S t - P.μ * S t + P.μ

/-- Continuity of `preisach` along any solution on $[0, \infty)$. -/
private lemma continuousOn_preisach_of_isSolution {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) : ContinuousOn (preisach P.q P.vNat ν I) (Ici 0) := by
  have hIcont := continuousOn_I_of_isSolution h
  have hqM := params_qMax_pos P
  intro T hT
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set δ₀ : ℝ := ε / (16 * P.qMax) with hδ₀
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp (hIcont T hT) δ₀ hδ₀_pos
  refine ⟨r, hr_pos, fun t ht hdist => ?_⟩
  rcases le_or_gt T t with hTt | htT
  · have hsup : ∀ τ ∈ Icc T t, |I τ - I T| ≤ δ₀ := fun τ hτ => by
      have hτ0 : 0 ≤ τ := hT.trans hτ.1
      have hτdist : dist τ T < r := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hTt)] at hdist
        linarith [hτ.2]
      exact (hr hτ0 hτdist).le
    have hlip := abs_preisach_sub_le_of_sup (P := P) h.initialState hT hTt hδ₀_pos.le
      (hIcont.mono fun x hx => hx.1) hsup
    rw [Real.dist_eq]
    calc |preisach P.q P.vNat ν I t - preisach P.q P.vNat ν I T| ≤ 4 * P.qMax * δ₀ := hlip
      _ = ε / 4 := by rw [hδ₀]; field_simp [hqM.ne']; ring
      _ < ε := by linarith
  · have hsup : ∀ τ ∈ Icc t T, |I τ - I t| ≤ 2 * δ₀ := fun τ hτ => by
      have hτ0 : 0 ≤ τ := ht.trans hτ.1
      have hτdist : dist τ T < r := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub]
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htT.le), neg_sub] at hdist
        linarith [hτ.1]
      have h1 := hr hτ0 hτdist
      have h2 := hr ht hdist
      rw [Real.dist_eq] at h1 h2
      calc |I τ - I t| = |(I τ - I T) - (I t - I T)| := by ring_nf
        _ ≤ |I τ - I T| + |I t - I T| := abs_sub _ _
        _ ≤ δ₀ + δ₀ := add_le_add h1.le h2.le
        _ = 2 * δ₀ := by ring
    have hlip := abs_preisach_sub_le_of_sup (P := P) h.initialState ht htT.le (by positivity)
      (hIcont.mono fun x hx => hx.1) hsup
    rw [Real.dist_eq, abs_sub_comm]
    calc |preisach P.q P.vNat ν I T - preisach P.q P.vNat ν I t|
        ≤ 4 * P.qMax * (2 * δ₀) := hlip
      _ = ε / 2 := by rw [hδ₀]; field_simp [hqM.ne']; ring
      _ < ε := half_lt_self hε

private lemma isEndemicEquilibrium_of_S_eq_and_rhsS_eq_zero {P : Params} {ν : ℝ × ℝ → ℝ}
    {I S : ℝ → ℝ} (h : IsSolution P ν I S) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hS0 : S t₀ = P.δ / P.β)
    (hS'0 : rhsS P ν I S t₀ = 0) :
    IsEndemicEquilibrium P (I t₀) (fun α => relay I α (ν α) t₀) := by
  have hβ := P.β_pos
  have hδ := params_δ_pos P
  have hdom := h.mem_domain_of_nonneg ht₀
  refine ⟨⟨aemeasurable_relay h.initialState.1 t₀, fun α hα =>
    relay_isCompatible hα.2.1 ht₀ (h.initialState.2 α hα).1⟩, hdom.1, ?_⟩
  have hsr : stateRate P (fun α => relay I α (ν α) t₀) = preisach P.q P.vNat ν I t₀ := rfl
  rw [hsr]
  unfold rhsS at hS'0
  rw [hS0] at hS'0
  field_simp [hβ.ne', hδ.ne'] at hS'0 ⊢
  linarith

/-- If $f$ has a positive right derivative at $t_0$ with $f(t_0) = c$, then $f(t) > c$ on
$(t_0, t_0 + \varepsilon)$ for some $\varepsilon > 0$. -/
private lemma eventually_gt_of_hasDerivWithinAt_pos {f : ℝ → ℝ} {t₀ c d : ℝ}
    (hf : HasDerivWithinAt f d (Ici t₀) t₀) (hfc : f t₀ = c) (hd : 0 < d) :
    ∃ ε > 0, ∀ t ∈ Ioo t₀ (t₀ + ε), c < f t := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hf
  have hpos : ∀ᶠ t in 𝓝[Ici t₀ \ {t₀}] t₀, 0 < slope f t₀ t :=
    hslope.eventually (Ioi_mem_nhds hd)
  have hdiff : Ici t₀ \ {t₀} = Ioi t₀ := by ext x; simp [lt_iff_le_and_ne]
  rw [hdiff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos
  obtain ⟨ε, hε, hball⟩ := hpos
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hdist : dist t t₀ < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]
  have hs := hball hdist ht.1
  rw [slope_def_field, hfc, div_pos_iff_of_pos_right (sub_pos.mpr ht.1)] at hs
  linarith

private lemma eventually_lt_of_hasDerivWithinAt_neg {f : ℝ → ℝ} {t₀ c d : ℝ}
    (hf : HasDerivWithinAt f d (Ici t₀) t₀) (hfc : f t₀ = c) (hd : d < 0) :
    ∃ ε > 0, ∀ t ∈ Ioo t₀ (t₀ + ε), f t < c := by
  obtain ⟨ε, hε, hgt⟩ := eventually_gt_of_hasDerivWithinAt_pos (f := fun t => -f t)
    (c := -c) hf.neg (by simp [hfc]) (neg_pos.mpr hd)
  exact ⟨ε, hε, fun t ht => by linarith [hgt t ht]⟩

/-- Existence of the next zero of $S - \delta/\beta$ after a transverse zero $t_0$. -/
private lemma exists_next_crossing {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (hnoeq : ∀ t, 0 ≤ t → S t = P.δ / P.β → rhsS P ν I S t ≠ 0)
    (hunb : ∀ T, ∃ t, T ≤ t ∧ S t = P.δ / P.β) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hS0 : S t₀ = P.δ / P.β) :
    ∃ t₁, t₀ < t₁ ∧ S t₁ = P.δ / P.β ∧
      ((0 < rhsS P ν I S t₀ ∧ (∀ t ∈ Ioo t₀ t₁, P.δ / P.β < S t) ∧ rhsS P ν I S t₁ < 0) ∨
       (rhsS P ν I S t₀ < 0 ∧ (∀ t ∈ Ioo t₀ t₁, S t < P.δ / P.β) ∧ 0 < rhsS P ν I S t₁)) := by
  set Ss := P.δ / P.β with hSs
  have hScont := continuousOn_S_of_isSolution h
  have hd0 : HasDerivWithinAt S (rhsS P ν I S t₀) (Ici t₀) t₀ :=
    (h.hasDerivWithinAt_S t₀ ht₀).mono fun t ht => ht₀.trans ht
  have hne0 := hnoeq t₀ ht₀ hS0
  -- Find a small interval `(t₀, t₀ + ε)` with no zeros of `S - Ss`.
  have hsep : ∃ ε > 0, ∀ t ∈ Ioo t₀ (t₀ + ε),
      (0 < rhsS P ν I S t₀ → Ss < S t) ∧ (rhsS P ν I S t₀ < 0 → S t < Ss) := by
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · obtain ⟨ε, hε, hlt⟩ := eventually_lt_of_hasDerivWithinAt_neg hd0 hS0 hneg
      exact ⟨ε, hε, fun t ht => ⟨fun h => (h.not_gt hneg).elim, fun _ => hlt t ht⟩⟩
    · obtain ⟨ε, hε, hgt⟩ := eventually_gt_of_hasDerivWithinAt_pos hd0 hS0 hpos
      exact ⟨ε, hε, fun t ht => ⟨fun _ => hgt t ht, fun h => (h.not_gt hpos).elim⟩⟩
  obtain ⟨ε, hε, hsign_loc⟩ := hsep
  let Z : Set ℝ := {t ∈ Ioi t₀ | S t = Ss}
  have hZne : Z.Nonempty := by
    obtain ⟨t, ht, hSt⟩ := hunb (t₀ + ε)
    exact ⟨t, show t₀ < t by linarith, hSt⟩
  have hZlb : ∀ t ∈ Z, t₀ + ε ≤ t := by
    intro t ht
    by_contra hlt; push Not at hlt
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · exact (hsign_loc t ⟨ht.1, hlt⟩).2 hneg |>.ne ht.2
    · exact (hsign_loc t ⟨ht.1, hlt⟩).1 hpos |>.ne' ht.2
  set t₁ := sInf Z with ht₁_def
  have ht₁_ge : t₀ + ε ≤ t₁ := le_csInf hZne hZlb
  have ht₀_lt : t₀ < t₁ := by linarith
  have ht₁0 : 0 ≤ t₁ := ht₀.trans ht₀_lt.le
  have hZclosed : IsClosed (Z ∩ Ici (t₀ + ε)) := by
    have hEq : Z ∩ Ici (t₀ + ε) = {t ∈ Ici (t₀ + ε) | S t = Ss} := by
      ext t; constructor
      · rintro ⟨⟨_, hSt⟩, hge⟩; exact ⟨hge, hSt⟩
      · rintro ⟨hge, hSt⟩; exact ⟨⟨show t₀ < t by linarith [show t₀ + ε ≤ t from hge], hSt⟩, hge⟩
    rw [hEq]
    exact (hScont.mono fun t ht => by
      change 0 ≤ t; linarith [show t₀ + ε ≤ t from ht]).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_singleton
  have hZ_eq : Z = Z ∩ Ici (t₀ + ε) :=
    Set.left_eq_inter.mpr (show Z ⊆ Ici (t₀ + ε) from hZlb)
  have ht₁_mem : t₁ ∈ Z := by
    rw [ht₁_def, hZ_eq]
    exact hZclosed.csInf_mem (hZ_eq ▸ hZne) ⟨t₀ + ε, fun t ht => ht.2⟩
  have hS1 : S t₁ = Ss := ht₁_mem.2
  have hno_zero : ∀ t ∈ Ioo t₀ t₁, S t ≠ Ss := fun t ht hSt =>
    ht.2.not_ge (csInf_le ⟨t₀ + ε, hZlb⟩ ⟨ht.1, hSt⟩)
  -- Constant sign on `(t₀, t₁)` by IVT!
  have hd1 : HasDerivAt S (rhsS P ν I S t₁) t₁ :=
    (h.hasDerivWithinAt_S t₁ ht₁0).hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt ht₀ ht₀_lt))
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · refine ⟨t₁, ht₀_lt, hS1, Or.inr ⟨hneg, fun t ht => ?_, ?_⟩⟩
    · by_contra hge; push Not at hge
      have hgt : Ss < S t := lt_of_le_of_ne hge (hno_zero t ht).symm
      set tm := t₀ + ε / 2
      have htm_lt : S tm < Ss :=
        (hsign_loc tm ⟨show t₀ < tm by dsimp [tm]; linarith,
          show tm < t₀ + ε by dsimp [tm]; linarith⟩).2 hneg
      have htm_mem : tm ∈ Ioo t₀ t₁ :=
        ⟨show t₀ < tm by dsimp [tm]; linarith, show tm < t₁ by dsimp [tm]; linarith⟩
      rcases le_or_gt tm t with hle | hlt
      · have hcont : ContinuousOn S (Icc tm t) :=
          hScont.mono fun x hx => show 0 ≤ x by linarith [ht₀, hx.1, htm_mem.1]
        obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc hle hcont ⟨htm_lt.le, hgt.le⟩
        exact hno_zero c ⟨lt_of_lt_of_le htm_mem.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hSc
      · have hcont : ContinuousOn S (Icc t tm) :=
          hScont.mono fun x hx => show 0 ≤ x by linarith [ht₀, hx.1, ht.1]
        obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc' hlt.le hcont ⟨htm_lt.le, hgt.le⟩
        exact hno_zero c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 htm_mem.2⟩ hSc
    · have hne1 := hnoeq t₁ ht₁0 hS1
      rcases lt_or_gt_of_ne hne1 with hneg1 | hpos1
      · exfalso
        have hslope := hasDerivAt_iff_tendsto_slope.mp hd1
        have hlt_ev := hslope.eventually (Iio_mem_nhds hneg1)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt_ev
        obtain ⟨r, hr, hball⟩ := hlt_ev
        set t := max ((t₀ + t₁) / 2) (t₁ - r / 2)
        have ht_mem : t ∈ Ioo t₀ t₁ :=
          ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
        have hdist : dist t t₁ < r := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_mem.2), neg_sub]
          linarith [le_max_right ((t₀ + t₁) / 2) (t₁ - r / 2)]
        have hs := hball hdist (ne_of_lt ht_mem.2)
        rw [slope_def_field, hS1, div_neg_iff] at hs
        have hSt_lt : S t < Ss := by
          by_contra hge; push Not at hge
          have hgt : Ss < S t := lt_of_le_of_ne hge (hno_zero t ht_mem).symm
          set tm := t₀ + ε / 2
          have htm_lt : S tm < Ss :=
            (hsign_loc tm ⟨show t₀ < tm by dsimp [tm]; linarith,
              show tm < t₀ + ε by dsimp [tm]; linarith⟩).2 hneg
          rcases le_or_gt tm t with hle | hlt
          · obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc hle
              (hScont.mono fun x hx => show 0 ≤ x by dsimp [tm] at hx; linarith [ht₀, hx.1])
              ⟨htm_lt.le, hgt.le⟩
            exact hno_zero c ⟨show t₀ < c by dsimp [tm] at hc; linarith [hc.1],
              lt_of_le_of_lt hc.2 ht_mem.2⟩ hSc
          · obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc' hlt.le
              (hScont.mono fun x hx => show 0 ≤ x by linarith [ht₀, hx.1, ht_mem.1])
              ⟨htm_lt.le, hgt.le⟩
            exact hno_zero c ⟨lt_of_lt_of_le ht_mem.1 hc.1,
              show c < t₁ by dsimp [tm] at hc; linarith [hc.2]⟩ hSc
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [ht_mem.2]
      · exact hpos1
  · refine ⟨t₁, ht₀_lt, hS1, Or.inl ⟨hpos, fun t ht => ?_, ?_⟩⟩
    · by_contra hle; push Not at hle
      have hlt : S t < Ss := lt_of_le_of_ne hle (hno_zero t ht)
      set tm := t₀ + ε / 2
      have htm_gt : Ss < S tm :=
        (hsign_loc tm ⟨show t₀ < tm by dsimp [tm]; linarith,
          show tm < t₀ + ε by dsimp [tm]; linarith⟩).1 hpos
      have htm_mem : tm ∈ Ioo t₀ t₁ :=
        ⟨show t₀ < tm by dsimp [tm]; linarith, show tm < t₁ by dsimp [tm]; linarith⟩
      rcases le_or_gt tm t with hle' | hlt'
      · obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc' hle'
          (hScont.mono fun x hx => show 0 ≤ x by linarith [ht₀, hx.1, htm_mem.1])
          ⟨hlt.le, htm_gt.le⟩
        exact hno_zero c ⟨lt_of_lt_of_le htm_mem.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hSc
      · obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc hlt'.le
          (hScont.mono fun x hx => show 0 ≤ x by linarith [ht₀, hx.1, ht.1])
          ⟨hlt.le, htm_gt.le⟩
        exact hno_zero c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 htm_mem.2⟩ hSc
    · have hne1 := hnoeq t₁ ht₁0 hS1
      rcases lt_or_gt_of_ne hne1 with hneg1 | hpos1
      · exact hneg1
      · exfalso
        have hslope := hasDerivAt_iff_tendsto_slope.mp hd1
        have hgt_ev := hslope.eventually (Ioi_mem_nhds hpos1)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgt_ev
        obtain ⟨r, hr, hball⟩ := hgt_ev
        set t := max ((t₀ + t₁) / 2) (t₁ - r / 2)
        have ht_mem : t ∈ Ioo t₀ t₁ :=
          ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
        have hdist : dist t t₁ < r := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_mem.2), neg_sub]
          linarith [le_max_right ((t₀ + t₁) / 2) (t₁ - r / 2)]
        have hs := hball hdist (ne_of_lt ht_mem.2)
        rw [slope_def_field, hS1, div_pos_iff] at hs
        have hSt_gt : Ss < S t := by
          by_contra hle; push Not at hle
          have hlt : S t < Ss := lt_of_le_of_ne hle (hno_zero t ht_mem)
          set tm := t₀ + ε / 2
          have htm_gt : Ss < S tm :=
            (hsign_loc tm ⟨show t₀ < tm by dsimp [tm]; linarith,
              show tm < t₀ + ε by dsimp [tm]; linarith⟩).1 hpos
          rcases le_or_gt tm t with hle' | hlt'
          · obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc' hle'
              (hScont.mono fun x hx => show 0 ≤ x by dsimp [tm] at hx; linarith [ht₀, hx.1])
              ⟨hlt.le, htm_gt.le⟩
            exact hno_zero c ⟨show t₀ < c by dsimp [tm] at hc; linarith [hc.1],
              lt_of_le_of_lt hc.2 ht_mem.2⟩ hSc
          · obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc hlt'.le
              (hScont.mono fun x hx => show 0 ≤ x by linarith [ht₀, hx.1, ht_mem.1])
              ⟨hlt.le, htm_gt.le⟩
            exact hno_zero c ⟨lt_of_lt_of_le ht_mem.1 hc.1,
              show c < t₁ by dsimp [tm] at hc; linarith [hc.2]⟩ hSc
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [ht_mem.2]

/-- Crossing sequence $\tau : \mathbb{N} \to \mathbb{R}$ of all transverse zeros of $S -
  \delta/\beta$
starting from a first upward crossing $\tau(0) \ge 0$. -/
private structure CrossingSeq (P : Params) (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ) where
  τ : ℕ → ℝ
  τ0_nonneg : 0 ≤ τ 0
  strictMono : StrictMono τ
  S_eq : ∀ n, S (τ n) = P.δ / P.β
  S_gt : ∀ k, ∀ t ∈ Ioo (τ (2 * k)) (τ (2 * k + 1)), P.δ / P.β < S t
  S_lt : ∀ k, ∀ t ∈ Ioo (τ (2 * k + 1)) (τ (2 * k + 2)), S t < P.δ / P.β
  rhs_pos : ∀ k, 0 < rhsS P ν I S (τ (2 * k))
  rhs_neg : ∀ k, rhsS P ν I S (τ (2 * k + 1)) < 0
  tendsto_atTop : Tendsto τ atTop atTop

private lemma exists_crossingSeq {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (hnoeq : ∀ t, 0 ≤ t → S t = P.δ / P.β → rhsS P ν I S t ≠ 0)
    (hunb : ∀ T, ∃ t, T ≤ t ∧ S t = P.δ / P.β) :
    Nonempty (CrossingSeq P ν I S) := by
  classical
  -- Step 1: pick a starting zero `t_init ≥ 0` with `rhsS > 0`.
  obtain ⟨t_a, ht_a0, hSa⟩ := hunb 0
  have hstart : ∃ t₀, 0 ≤ t₀ ∧ S t₀ = P.δ / P.β ∧ 0 < rhsS P ν I S t₀ := by
    rcases lt_or_gt_of_ne (hnoeq t_a ht_a0 hSa) with hneg | hpos
    · obtain ⟨t₁, hlt, hS1, hdisj⟩ := exists_next_crossing h hnoeq hunb ht_a0 hSa
      rcases hdisj with ⟨hpos', _, _⟩ | ⟨_, _, hpos1⟩
      · exact (hneg.not_gt hpos').elim
      · exact ⟨t₁, ht_a0.trans hlt.le, hS1, hpos1⟩
    · exact ⟨t_a, ht_a0, hSa, hpos⟩
  obtain ⟨t₀, ht₀0, hS0, hrhs0⟩ := hstart
  -- Step 2: recursively define `(τ n, 0 ≤ τ n, S (τ n) = Ss, sign of rhsS (τ n))`.
  let next (x : {t : ℝ // 0 ≤ t ∧ S t = P.δ / P.β}) :
      {t : ℝ // 0 ≤ t ∧ S t = P.δ / P.β} :=
    ⟨Classical.choose (exists_next_crossing h hnoeq hunb x.2.1 x.2.2),
      x.2.1.trans (Classical.choose_spec (exists_next_crossing h hnoeq hunb x.2.1 x.2.2)).1.le,
      (Classical.choose_spec (exists_next_crossing h hnoeq hunb x.2.1 x.2.2)).2.1⟩
  let seq : ℕ → {t : ℝ // 0 ≤ t ∧ S t = P.δ / P.β} :=
    Nat.rec ⟨t₀, ht₀0, hS0⟩ (fun _ x => next x)
  let τ : ℕ → ℝ := fun n => (seq n).1
  have hstep_spec (n : ℕ) : τ n < τ (n + 1) ∧ S (τ (n + 1)) = P.δ / P.β ∧
      ((0 < rhsS P ν I S (τ n) ∧ (∀ t ∈ Ioo (τ n) (τ (n + 1)), P.δ / P.β < S t) ∧
          rhsS P ν I S (τ (n + 1)) < 0) ∨
       (rhsS P ν I S (τ n) < 0 ∧ (∀ t ∈ Ioo (τ n) (τ (n + 1)), S t < P.δ / P.β) ∧
          0 < rhsS P ν I S (τ (n + 1)))) :=
    Classical.choose_spec
      (exists_next_crossing h hnoeq hunb (seq n).2.1 (seq n).2.2)
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun n => (hstep_spec n).1
  have hsigns : ∀ k, 0 < rhsS P ν I S (τ (2 * k)) ∧ rhsS P ν I S (τ (2 * k + 1)) < 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨hrhs0, ?_⟩
      rcases (hstep_spec 0).2.2 with ⟨_, _, hneg⟩ | ⟨hneg0, _, _⟩
      · exact hneg
      · exact (hrhs0.not_gt hneg0).elim
    | succ k ih =>
      have hpos2 : 0 < rhsS P ν I S (τ (2 * (k + 1))) := by
        have hsp := hstep_spec (2 * k + 1)
        have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [hidx] at hsp
        rcases hsp.2.2 with ⟨hpos1, _, _⟩ | ⟨_, _, hpos2⟩
        · exact (ih.2.not_gt hpos1).elim
        · exact hpos2
      refine ⟨hpos2, ?_⟩
      rcases (hstep_spec (2 * (k + 1))).2.2 with ⟨_, _, hneg⟩ | ⟨hneg2, _, _⟩
      · exact hneg
      · exact (hpos2.not_gt hneg2).elim
  have hSgt : ∀ k, ∀ t ∈ Ioo (τ (2 * k)) (τ (2 * k + 1)), P.δ / P.β < S t := by
    intro k
    rcases (hstep_spec (2 * k)).2.2 with ⟨_, hgt, _⟩ | ⟨hneg, _, _⟩
    · exact hgt
    · exact ((hsigns k).1.not_gt hneg).elim
  have hSlt : ∀ k, ∀ t ∈ Ioo (τ (2 * k + 1)) (τ (2 * k + 2)), S t < P.δ / P.β := by
    intro k
    have hsp := hstep_spec (2 * k + 1)
    have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [hidx] at hsp
    rcases hsp.2.2 with ⟨hpos, _, _⟩ | ⟨_, hlt, _⟩
    · exact ((hsigns k).2.not_gt hpos).elim
    · exact hlt
  -- `τ n → ∞`: otherwise `τ n → L`, giving `S L = Ss` and `rhsS L = 0` by Rolle + continuity!
  have htend : Tendsto τ atTop atTop := by
    by_contra hnot
    have hbdd : BddAbove (range τ) := by
      by_contra hunb_τ
      apply hnot
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨_, ⟨n, rfl⟩, hbn⟩ : ∃ x ∈ range τ, b < x := by
        by_contra hall; push Not at hall
        exact hunb_τ ⟨b, fun x hx => hall x hx⟩
      exact ⟨n, fun m hm => hbn.le.trans (hmono.monotone hm)⟩
    set L := ⨆ n, τ n with hL_def
    have hτ_tend : Tendsto τ atTop (𝓝 L) := tendsto_atTop_ciSup hmono.monotone hbdd
    have hL0 : 0 ≤ L := ht₀0.trans (le_ciSup hbdd 0)
    have hSL : S L = P.δ / P.β := by
      have hSt : Tendsto (fun n => S (τ n)) atTop (𝓝 (S L)) :=
        ((continuousOn_S_of_isSolution h L hL0).tendsto).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_tend
            (Eventually.of_forall fun n => (seq n).2.1))
      have hSc : Tendsto (fun n => S (τ n)) atTop (𝓝 (P.δ / P.β)) := by
        have : (fun n => S (τ n)) = fun _ => P.δ / P.β := funext fun n => (seq n).2.2
        rw [this]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hSt hSc
    -- By Rolle's theorem on `[τ n, τ (n+1)]`, find `ξ n ∈ (τ n, τ (n+1))` with `rhsS (ξ n) = 0`.
    have hrolle : ∀ n, ∃ ξ ∈ Ioo (τ n) (τ (n + 1)), rhsS P ν I S ξ = 0 := by
      intro n
      have hcont : ContinuousOn S (Icc (τ n) (τ (n + 1))) :=
        (continuousOn_S_of_isSolution h).mono fun t ht => (seq n).2.1.trans ht.1
      have hSeq : S (τ n) = S (τ (n + 1)) := by rw [(seq n).2.2, (seq (n + 1)).2.2]
      obtain ⟨ξ, hξ, hderiv0⟩ := exists_hasDerivAt_eq_zero (hmono (Nat.lt_succ_self n)) hcont hSeq
        (f' := rhsS P ν I S) fun x hx =>
          (h.hasDerivWithinAt_S x ((seq n).2.1.trans hx.1.le)).hasDerivAt
            (Ici_mem_nhds (lt_of_le_of_lt (seq n).2.1 hx.1))
      exact ⟨ξ, hξ, hderiv0⟩
    choose ξ hξ_mem hξ_zero using hrolle
    have hξ_tend : Tendsto ξ atTop (𝓝 L) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hτ_tend
        (hτ_tend.comp (tendsto_add_atTop_nat 1)) (fun n => (hξ_mem n).1.le)
        (fun n => (hξ_mem n).2.le)
    have hrhs_cont : ContinuousOn (rhsS P ν I S) (Ici 0) := by
      unfold rhsS
      have hIc := continuousOn_I_of_isSolution h
      have hSc := continuousOn_S_of_isSolution h
      have hvc := continuousOn_preisach_of_isSolution h
      exact ((((continuousOn_const.mul hIc).mul hSc).neg.sub (hvc.mul hSc)).sub
        (continuousOn_const.mul hSc)).add continuousOn_const
    have hrhs_tend : Tendsto (fun n => rhsS P ν I S (ξ n)) atTop (𝓝 (rhsS P ν I S L)) :=
      ((hrhs_cont L hL0).tendsto).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hξ_tend
          (Eventually.of_forall fun n => (seq n).2.1.trans (hξ_mem n).1.le))
    have hrhs_zero : Tendsto (fun n => rhsS P ν I S (ξ n)) atTop (𝓝 0) := by
      simp_rw [hξ_zero]; exact tendsto_const_nhds
    exact hnoeq L hL0 hSL (tendsto_nhds_unique hrhs_tend hrhs_zero)
  exact ⟨⟨τ, ht₀0, hmono, fun n => (seq n).2.2, hSgt, hSlt,
    fun k => (hsigns k).1, fun k => (hsigns k).2, htend⟩⟩

/-- Strict monotonicity of $I$ on an ascending half-cycle $[\tau_{2k}, \tau_{2k+1}]$. -/
private lemma strictMonoOn_I_asc {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) (k : ℕ) :
    StrictMonoOn I (Icc (c.τ (2 * k)) (c.τ (2 * k + 1))) := by
  have ht0 : 0 ≤ c.τ (2 * k) := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuousOn_I_of_isSolution h).mono fun t ht => ht0.trans ht.1) fun t ht => ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt I (P.β * I t * S t - P.δ * I t) t :=
    (h.hasDerivWithinAt_I t (ht0.trans ht.1.le)).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt ht0 ht.1))
  rw [hd.deriv]
  have hdom := h.mem_domain_of_nonneg (ht0.trans ht.1.le)
  have hSgt := c.S_gt k t ht
  have hfac : P.β * I t * S t - P.δ * I t = P.β * I t * (S t - P.δ / P.β) := by
    field_simp [P.β_pos.ne']
  rw [hfac]
  exact mul_pos (mul_pos P.β_pos hdom.1) (sub_pos.mpr hSgt)

/-- Strict antitonicity of $I$ on a descending half-cycle $[\tau_{2k+1}, \tau_{2k+2}]$. -/
private lemma strictAntiOn_I_desc {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) (k : ℕ) :
    StrictAntiOn I (Icc (c.τ (2 * k + 1)) (c.τ (2 * k + 2))) := by
  have ht0 : 0 ≤ c.τ (2 * k + 1) := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuousOn_I_of_isSolution h).mono fun t ht => ht0.trans ht.1) fun t ht => ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt I (P.β * I t * S t - P.δ * I t) t :=
    (h.hasDerivWithinAt_I t (ht0.trans ht.1.le)).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt ht0 ht.1))
  rw [hd.deriv]
  have hdom := h.mem_domain_of_nonneg (ht0.trans ht.1.le)
  have hSlt := c.S_lt k t ht
  have hfac : P.β * I t * S t - P.δ * I t = P.β * I t * (S t - P.δ / P.β) := by
    field_simp [P.β_pos.ne']
  rw [hfac]
  exact mul_neg_of_pos_of_neg (mul_pos P.β_pos hdom.1) (sub_neg.mpr hSlt)

/-- Auxiliary function $\phi(s) = s - S^* \log s$ used for planar branch comparison. -/
private noncomputable def phiS (Ss s : ℝ) : ℝ := s - Ss * log s

private lemma phiS_strictMonoOn {Ss : ℝ} (hSs : 0 < Ss) : StrictMonoOn (phiS Ss) (Ici Ss) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici Ss) ?_ fun s hs => ?_
  · exact continuousOn_id.sub (continuousOn_const.mul (continuousOn_log.mono
      fun s hs => ne_of_gt (lt_of_lt_of_le hSs hs)))
  · rw [interior_Ici] at hs
    have hs0 : 0 < s := hSs.trans hs
    have hd : HasDerivAt (phiS Ss) (1 - Ss / s) s := by
      unfold phiS
      have h1 := (hasDerivAt_id s).sub ((hasDerivAt_log hs0.ne').const_mul Ss)
      refine h1.congr_deriv ?_; simp [div_eq_mul_inv]
    rw [hd.deriv, sub_pos, div_lt_one hs0]
    exact hs

private lemma phiS_strictAntiOn {Ss : ℝ} (_hSs : 0 < Ss) :
    StrictAntiOn (phiS Ss) (Ioc 0 Ss) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Ss) ?_ fun s hs => ?_
  · exact continuousOn_id.sub (continuousOn_const.mul (continuousOn_log.mono
      fun s hs => ne_of_gt hs.1))
  · rw [interior_Ioc] at hs
    have hd : HasDerivAt (phiS Ss) (1 - Ss / s) s := by
      unfold phiS
      have h1 := (hasDerivAt_id s).sub ((hasDerivAt_log hs.1.ne').const_mul Ss)
      refine h1.congr_deriv ?_; simp [div_eq_mul_inv]
    rw [hd.deriv, sub_neg, one_lt_div hs.1]
    exact hs.2

/-- Continuity of the inverse of a strictly increasing function on a compact interval. -/
private lemma continuousOn_inv_of_strictMonoOn {f inv : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hmono : StrictMonoOn f (Icc a b))
    (hmem : ∀ x ∈ Icc c d, inv x ∈ Icc a b) (heq : ∀ x ∈ Icc c d, f (inv x) = x) :
    ContinuousOn inv (Icc c d) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set u := max a (inv x - ε / 2)
  set v := min b (inv x + ε / 2)
  have hxmem := hmem x hx
  have hu_mem : u ∈ Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hxmem.2])⟩
  have hv_mem : v ∈ Icc a b := ⟨le_min hab (by linarith [hxmem.1]), min_le_left _ _⟩
  have hδ1_pos : 0 < (if a < inv x then x - f u else 1) := by
    split_ifs with hlt
    · have hu_lt : u < inv x := max_lt hlt (by linarith)
      linarith [hmono hu_mem hxmem hu_lt, heq x hx]
    · exact one_pos
  have hδ2_pos : 0 < (if inv x < b then f v - x else 1) := by
    split_ifs with hlt
    · have hv_gt : inv x < v := lt_min hlt (by linarith)
      linarith [hmono hxmem hv_mem hv_gt, heq x hx]
    · exact one_pos
  set δ := min (if a < inv x then x - f u else 1) (if inv x < b then f v - x else 1)
  refine ⟨δ, lt_min hδ1_pos hδ2_pos, fun y hy hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hymem := hmem y hy
  have hlo : u ≤ inv y := by
    by_cases hlt : a < inv x
    · have h1 : δ ≤ (if a < inv x then x - f u else 1) := min_le_left _ _
      simp only [hlt, ↓reduceIte] at h1
      have hfu : f u < f (inv y) := by rw [heq y hy]; linarith [(abs_lt.mp hdist).1]
      by_contra hgt; push Not at hgt
      exact (hmono hymem hu_mem hgt).not_gt hfu
    · have hax : inv x = a := le_antisymm (not_lt.mp hlt) hxmem.1
      have hu_eq : u = a := max_eq_left (by linarith)
      rw [hu_eq]; exact hymem.1
  have hhi : inv y ≤ v := by
    by_cases hlt : inv x < b
    · have h2 : δ ≤ (if inv x < b then f v - x else 1) := min_le_right _ _
      simp only [hlt, ↓reduceIte] at h2
      have hfv : f (inv y) < f v := by rw [heq y hy]; linarith [(abs_lt.mp hdist).2]
      by_contra hgt; push Not at hgt
      exact (hmono hv_mem hymem hgt).not_gt hfv
    · have hbx : inv x = b := le_antisymm hxmem.2 (not_lt.mp hlt)
      have hv_eq : v = b := min_eq_left (by linarith)
      rw [hv_eq]; exact hymem.2
  rw [abs_lt]
  exact ⟨by linarith [le_max_right a (inv x - ε / 2)], by linarith [min_le_right b (inv x + ε / 2)]⟩

/-- **Ascending branch comparison**: if $m_{k+1} \ge m_k$, then $M_{k+1} \le M_k$, and at every
shared $I$-value $x \in [m_{k+1}, M_{k+1}]$ the new ascending curve lies below the previous one
($S_{k+1}^+(x) \le S_k^+(x)$). -/
private lemma asc_branch_comparison {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) (k : ℕ)
    (hm : I (c.τ (2 * k)) ≤ I (c.τ (2 * k + 2))) :
    I (c.τ (2 * k + 3)) ≤ I (c.τ (2 * k + 1)) ∧
      ∀ s₁ ∈ Icc (c.τ (2 * k)) (c.τ (2 * k + 1)),
        ∀ s₂ ∈ Icc (c.τ (2 * k + 2)) (c.τ (2 * k + 3)),
          I s₁ = I s₂ → S s₂ ≤ S s₁ := by
  set Ss := P.δ / P.β with hSs
  have hSs_pos : 0 < Ss := div_pos (params_δ_pos P) P.β_pos
  set t0 := c.τ (2 * k)
  set t1 := c.τ (2 * k + 1)
  set t2 := c.τ (2 * k + 2)
  set t3 := c.τ (2 * k + 3)
  have ht0_nn : 0 ≤ t0 := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have h01 : t0 < t1 := c.strictMono (by omega)
  have h12 : t1 < t2 := c.strictMono (by omega)
  have h23 : t2 < t3 := c.strictMono (by omega)
  have hmono1 := strictMonoOn_I_asc h c k
  have hanti1 := strictAntiOn_I_desc h c k
  have hmono2 : StrictMonoOn I (Icc t2 t3) := by
    have := strictMonoOn_I_asc h c (k + 1)
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rwa [h3, h2] at this
  have hIcont := continuousOn_I_of_isSolution h
  have hScont := continuousOn_S_of_isSolution h
  -- First prove the curve inequality: for `x ∈ [I t2, min (I t1) (I t3)]`, `S₂(x) ≤ S₁(x)`.
  have hcurve : ∀ s₁ ∈ Icc t0 t1, ∀ s₂ ∈ Icc t2 t3, I s₁ = I s₂ → S s₂ ≤ S s₁ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₁_bad, hs₁_bad, s₂_bad, hs₂_bad, hIbad, hSbad⟩ := hnot
    set x_bad := I s₂_bad
    have hx_lo : I t2 ≤ x_bad := hmono2.monotoneOn ⟨le_rfl, h23.le⟩ hs₂_bad hs₂_bad.1
    have hx_hi1 : x_bad ≤ I t1 := hIbad ▸ hmono1.monotoneOn hs₁_bad ⟨h01.le, le_rfl⟩ hs₁_bad.2
    have hx_hi2 : x_bad ≤ I t3 := hmono2.monotoneOn hs₂_bad ⟨h23.le, le_rfl⟩ hs₂_bad.2
    -- Inverse functions `inv₁, inv₂` of `I` on `[I t2, x_bad]`.
    have hex1 : ∀ x ∈ Icc (I t2) x_bad, ∃ s ∈ Icc t0 t1, I s = x := fun x hx =>
      intermediate_value_Icc h01.le (hIcont.mono fun t ht => ht0_nn.trans ht.1)
        ⟨hm.trans hx.1, hx.2.trans hx_hi1⟩
    have hex2 : ∀ x ∈ Icc (I t2) x_bad, ∃ s ∈ Icc t2 t3, I s = x := fun x hx =>
      intermediate_value_Icc h23.le (hIcont.mono fun t ht => (ht0_nn.trans
        (h01.le.trans h12.le)).trans ht.1)
        ⟨hx.1, hx.2.trans hx_hi2⟩
    let inv₁ : ℝ → ℝ := fun x => if hx : x ∈ Icc (I t2) x_bad then (hex1 x hx).choose else t0
    let inv₂ : ℝ → ℝ := fun x => if hx : x ∈ Icc (I t2) x_bad then (hex2 x hx).choose else t2
    have hinv1_mem {x : ℝ} (hx : x ∈ Icc (I t2) x_bad) : inv₁ x ∈ Icc t0 t1 := by
      simp only [inv₁, dite_eq_left hx]; exact (hex1 x hx).choose_spec.1
    have hinv1_eq {x : ℝ} (hx : x ∈ Icc (I t2) x_bad) : I (inv₁ x) = x := by
      simp only [inv₁, dite_eq_left hx]; exact (hex1 x hx).choose_spec.2
    have hinv2_mem {x : ℝ} (hx : x ∈ Icc (I t2) x_bad) : inv₂ x ∈ Icc t2 t3 := by
      simp only [inv₂, dite_eq_left hx]; exact (hex2 x hx).choose_spec.1
    have hinv2_eq {x : ℝ} (hx : x ∈ Icc (I t2) x_bad) : I (inv₂ x) = x := by
      simp only [inv₂, dite_eq_left hx]; exact (hex2 x hx).choose_spec.2
    have hinv1_cont : ContinuousOn inv₁ (Icc (I t2) x_bad) :=
      continuousOn_inv_of_strictMonoOn h01.le hmono1 (fun _ hx => hinv1_mem hx)
        (fun _ hx => hinv1_eq hx)
    have hinv2_cont : ContinuousOn inv₂ (Icc (I t2) x_bad) :=
      continuousOn_inv_of_strictMonoOn h23.le hmono2 (fun _ hx => hinv2_mem hx)
        (fun _ hx => hinv2_eq hx)
    let S₁ : ℝ → ℝ := fun x => S (inv₁ x)
    let S₂ : ℝ → ℝ := fun x => S (inv₂ x)
    have hS1_cont : ContinuousOn S₁ (Icc (I t2) x_bad) :=
      (hScont.mono fun t ht => ht).comp hinv1_cont fun x hx => ht0_nn.trans (hinv1_mem hx).1
    have hS2_cont : ContinuousOn S₂ (Icc (I t2) x_bad) :=
      (hScont.mono fun t ht => ht).comp hinv2_cont fun x hx =>
        (ht0_nn.trans (h01.le.trans h12.le)).trans (hinv2_mem hx).1
    -- At `I t2`, `S₂ (I t2) = Ss ≤ S₁ (I t2)`; at `x_bad`, `S₁ x_bad < S₂ x_bad`.
    have hS1_ge_Ss : ∀ x ∈ Icc (I t2) x_bad, Ss ≤ S₁ x := fun x hx => by
      have hm := hinv1_mem hx
      rcases hm.1.eq_or_lt with h1 | h1
      · rw [show S₁ x = S t0 from by simp [S₁, ← h1]]; exact (c.S_eq (2 * k)).ge
      · rcases hm.2.eq_or_lt with h2 | h2
        · rw [show S₁ x = S t1 from by simp [S₁, h2]]; exact (c.S_eq (2 * k + 1)).ge
        · exact (c.S_gt k (inv₁ x) ⟨h1, h2⟩).le
    have hS2_at_lo : S₂ (I t2) = Ss := by
      have h2eq : inv₂ (I t2) = t2 :=
        hmono2.injOn (hinv2_mem ⟨le_rfl, hx_lo⟩) ⟨le_rfl, h23.le⟩ (hinv2_eq ⟨le_rfl, hx_lo⟩)
      simp only [S₂, h2eq]; exact c.S_eq (2 * k + 2)
    have hS_at_bad : S₁ x_bad < S₂ x_bad := by
      have h1eq : inv₁ x_bad = s₁_bad :=
        hmono1.injOn (hinv1_mem ⟨hx_lo, le_rfl⟩) hs₁_bad ((hinv1_eq ⟨hx_lo,
          le_rfl⟩).trans hIbad.symm)
      have h2eq : inv₂ x_bad = s₂_bad :=
        hmono2.injOn (hinv2_mem ⟨hx_lo, le_rfl⟩) hs₂_bad (hinv2_eq ⟨hx_lo, le_rfl⟩)
      simpa only [S₁, S₂, h1eq, h2eq] using hSbad
    -- Let `x₀ = sSup {x ∈ [I t2, x_bad] | S₂ x ≤ S₁ x}`.
    let A : Set ℝ := {x ∈ Icc (I t2) x_bad | S₂ x ≤ S₁ x}
    have hAne : A.Nonempty := ⟨I t2, ⟨le_rfl, hx_lo⟩, hS2_at_lo.le.trans (hS1_ge_Ss _ ⟨le_rfl,
      hx_lo⟩)⟩
    have hAclosed : IsClosed A := by
      have hcl := (hS2_cont.sub hS1_cont).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Iic (a := (0 : ℝ)))
      have hEq : A = {x ∈ Icc (I t2) x_bad | S₂ x - S₁ x ≤ 0} := by
        ext x; simp only [A, mem_ofPred_eq, sub_nonpos]
      rwa [hEq]
    set x₀ := sSup A with hx₀_def
    have hx₀_mem : x₀ ∈ A := hAclosed.csSup_mem hAne ⟨x_bad, fun x hx => hx.1.2⟩
    have hx₀_lt : x₀ < x_bad := lt_of_le_of_ne hx₀_mem.1.2 fun heq =>
      hS_at_bad.not_ge (heq ▸ hx₀_mem.2)
    have hgt_on : ∀ x ∈ Ioc x₀ x_bad, S₁ x < S₂ x := fun x hx => by
      by_contra hle; push Not at hle
      exact hx.1.not_ge (le_csSup ⟨x_bad, fun y hy => hy.1.2⟩ ⟨⟨hx₀_mem.1.1.trans hx.1.le, hx.2⟩,
        hle⟩)
    have hS_eq_x0 : S₂ x₀ = S₁ x₀ := by
      refine le_antisymm hx₀_mem.2 ?_
      have htend : Tendsto (fun n : ℕ => x₀ + (x_bad - x₀) / (n + 1)) atTop (𝓝[Ioc x₀ x_bad] x₀) :=
        by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => ?_)
        · have h0 : Tendsto (fun n : ℕ => (x_bad - x₀) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hle1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact ⟨by linarith [div_pos (sub_pos.mpr hx₀_lt) hpos],
            by linarith [div_le_self (sub_nonneg.mpr hx₀_lt.le) hle1]⟩
      have h1 := ((hS1_cont x₀ hx₀_mem.1).mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_left hx₀_mem.1.1))).tendsto.comp htend
      have h2 := ((hS2_cont x₀ hx₀_mem.1).mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_left hx₀_mem.1.1))).tendsto.comp htend
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => (hgt_on _ (by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by linarith [div_pos (sub_pos.mpr hx₀_lt) hpos],
          by linarith [div_le_self (sub_nonneg.mpr hx₀_lt.le) hle1]⟩)).le)
    -- Now differentiate `g(x) = phiS Ss (S₂ x) - phiS Ss (S₁ x)` on `(x₀, x_bad)`!
    let g : ℝ → ℝ := fun x => phiS Ss (S₂ x) - phiS Ss (S₁ x)
    have hg_cont : ContinuousOn g (Icc x₀ x_bad) := by
      have hsub : Icc x₀ x_bad ⊆ Icc (I t2) x_bad := Icc_subset_Icc_left hx₀_mem.1.1
      have hS1p : ∀ x ∈ Icc x₀ x_bad, S₁ x ≠ 0 := fun x hx =>
        ne_of_gt (h.mem_domain_of_nonneg (ht0_nn.trans (hinv1_mem (hsub hx)).1)).2.1
      have hS2p : ∀ x ∈ Icc x₀ x_bad, S₂ x ≠ 0 := fun x hx =>
        ne_of_gt (h.mem_domain_of_nonneg
          ((ht0_nn.trans (h01.le.trans h12.le)).trans (hinv2_mem (hsub hx)).1)).2.1
      exact ((hS2_cont.mono hsub).sub (continuousOn_const.mul
          (continuousOn_log.comp (hS2_cont.mono hsub) hS2p))).sub
        ((hS1_cont.mono hsub).sub (continuousOn_const.mul
          (continuousOn_log.comp (hS1_cont.mono hsub) hS1p)))
    have hg_anti : StrictAntiOn g (Icc x₀ x_bad) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x₀ x_bad) hg_cont fun x hx => ?_
      rw [interior_Icc] at hx
      have hx_mem : x ∈ Icc (I t2) x_bad := ⟨hx₀_mem.1.1.trans hx.1.le, hx.2.le⟩
      have h1_mem := hinv1_mem hx_mem
      have h2_mem := hinv2_mem hx_mem
      have h1_open : inv₁ x ∈ Ioo t0 t1 := by
        refine ⟨lt_of_le_of_ne h1_mem.1 ?_, lt_of_le_of_ne h1_mem.2 ?_⟩
        · intro heq
          have hx0 : x = I t0 := by rw [← hinv1_eq hx_mem, ← heq]
          linarith [hx.1, hx₀_mem.1.1, hm]
        · intro heq
          have hx1 : x = I t1 := by rw [← hinv1_eq hx_mem, heq]
          linarith [hx.2, hx_hi1]
      have h2_open : inv₂ x ∈ Ioo t2 t3 := by
        refine ⟨lt_of_le_of_ne h2_mem.1 ?_, lt_of_le_of_ne h2_mem.2 ?_⟩
        · intro heq
          have hx2 : x = I t2 := by rw [← hinv2_eq hx_mem, ← heq]
          linarith [hx.1, hx₀_mem.1.1]
        · intro heq
          have hx3 : x = I t3 := by rw [← hinv2_eq hx_mem, heq]
          linarith [hx.2, hx_hi2]
      have hS1_gt : Ss < S₁ x := c.S_gt k (inv₁ x) h1_open
      have hS2_gt : Ss < S₂ x := by
        have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
        have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        exact c.S_gt (k + 1) (inv₂ x) (by rwa [h3, h2])
      have hS1_lt_S2 : S₁ x < S₂ x := hgt_on x ⟨hx.1, hx.2.le⟩
      have hdom1 := h.mem_domain_of_nonneg (ht0_nn.trans h1_mem.1)
      have hdom2 := h.mem_domain_of_nonneg ((ht0_nn.trans (h01.le.trans h12.le)).trans h2_mem.1)
      have hx_pos : 0 < x := hinv1_eq hx_mem ▸ hdom1.1
      -- Compute `HasDerivAt` of `phiS Ss ∘ S₁` and `phiS Ss ∘ S₂` at `x`!
      have hd_branch : ∀ (a b : ℝ) (inv : ℝ → ℝ),
          0 ≤ a → a < b → ContinuousOn inv (Icc (I t2) x_bad) →
          (∀ y ∈ Icc (I t2) x_bad, inv y ∈ Icc a b ∧ I (inv y) = y) →
          inv x ∈ Ioo a b → Ss < S (inv x) →
          HasDerivAt (fun y => phiS Ss (S (inv y)))
            (-1 - (preisach P.q P.vNat ν I (inv x) + P.μ) / (P.β * x) +
              P.μ / (P.β * x * S (inv x))) x := by
        intro a b inv ha _ hinv_c hinv_spec hopen hSgt
        have hI' : HasDerivAt I (P.β * x * (S (inv x) - Ss)) (inv x) := by
          have hd := (h.hasDerivWithinAt_I (inv x) (ha.trans hopen.1.le)).hasDerivAt
            (Ici_mem_nhds (lt_of_le_of_lt ha hopen.1))
          refine hd.congr_deriv ?_
          rw [(hinv_spec x hx_mem).2, hSs]; field_simp [P.β_pos.ne']
        have hI'_pos : 0 < P.β * x * (S (inv x) - Ss) :=
          mul_pos (mul_pos P.β_pos hx_pos) (sub_pos.mpr hSgt)
        have hinv_d : HasDerivAt inv (P.β * x * (S (inv x) - Ss))⁻¹ x := by
          have hev : (fun y => I (inv y)) =ᶠ[𝓝 x] id := by
            filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
            exact (hinv_spec y ⟨hx₀_mem.1.1.trans hy.1.le, hy.2.le⟩).2
          exact HasDerivAt.of_local_left_inverse
            ((hinv_c x hx_mem).continuousAt (Icc_mem_nhds (lt_of_le_of_lt hx₀_mem.1.1 hx.1) hx.2))
            hI' hI'_pos.ne' hev
        have hS' : HasDerivAt S (rhsS P ν I S (inv x)) (inv x) :=
          (h.hasDerivWithinAt_S (inv x) (ha.trans hopen.1.le)).hasDerivAt
            (Ici_mem_nhds (lt_of_le_of_lt ha hopen.1))
        have hSinv_d := hS'.comp x hinv_d
        have hSpos : 0 < S (inv x) := hSs_pos.trans hSgt
        have hphi_d : HasDerivAt (phiS Ss) (1 - Ss / S (inv x)) (S (inv x)) := by
          unfold phiS
          have h1 := (hasDerivAt_id (S (inv x))).sub ((hasDerivAt_log hSpos.ne').const_mul Ss)
          refine h1.congr_deriv ?_; simp [div_eq_mul_inv]
        refine (hphi_d.comp x hSinv_d).congr_deriv ?_
        unfold rhsS
        rw [(hinv_spec x hx_mem).2]
        have hsub_ne : S (inv x) - Ss ≠ 0 := (sub_pos.mpr hSgt).ne'
        field_simp [P.β_pos.ne', hx_pos.ne', hSpos.ne', hsub_ne]
        ring
      have hd1 := hd_branch t0 t1 inv₁ ht0_nn h01 hinv1_cont
        (fun y hy => ⟨hinv1_mem hy, hinv1_eq hy⟩) h1_open hS1_gt
      have hd2 := hd_branch t2 t3 inv₂ (ht0_nn.trans (h01.le.trans h12.le)) h23 hinv2_cont
        (fun y hy => ⟨hinv2_mem hy, hinv2_eq hy⟩) h2_open hS2_gt
      have hdg : HasDerivAt g _ x := hd2.sub hd1
      rw [hdg.deriv]
      -- By `relay_asc_ge_of_min_ge`, `preisach (inv₁ x) ≤ preisach (inv₂ x)`!
      have hv_le : preisach P.q P.vNat ν I (inv₁ x) ≤ preisach P.q P.vNat ν I (inv₂ x) := by
        unfold preisach
        refine add_le_add le_rfl (setIntegral_mono_on (integrableOn_q_mul_relay h.initialState)
          (integrableOn_q_mul_relay h.initialState) measurableSet_plane fun α hα => ?_)
        exact mul_le_mul_of_nonneg_left
          (relay_asc_ge_of_min_ge hα.2.1 ht0_nn h01.le h12.le h1_mem h2_mem.1
            hmono1.monotoneOn hanti1.antitoneOn
            (hmono2.monotoneOn.mono (Icc_subset_Icc_right h2_mem.2))
            hm ((hinv2_eq hx_mem).trans (hinv1_eq hx_mem).symm) (h.initialState.2 α hα).1)
          (P.q_pos α hα).le
      have hterm1 : (preisach P.q P.vNat ν I (inv₁ x) + P.μ) / (P.β * x) ≤
          (preisach P.q P.vNat ν I (inv₂ x) + P.μ) / (P.β * x) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos P.β_pos hx_pos).le
      have hterm2 : P.μ / (P.β * x * S₂ x) < P.μ / (P.β * x * S₁ x) :=
        div_lt_div_of_pos_left P.μ_pos (mul_pos (mul_pos P.β_pos hx_pos) (hSs_pos.trans hS1_gt))
          (mul_lt_mul_of_pos_left hS1_lt_S2 (mul_pos P.β_pos hx_pos))
      linarith
    have hg0 : g x₀ = 0 := by simp [g, hS_eq_x0]
    have hg_pos : 0 < g x_bad := by
      have h1 : Ss ≤ S₁ x_bad := hS1_ge_Ss x_bad ⟨hx_lo, le_rfl⟩
      have h2 : Ss ≤ S₂ x_bad := h1.trans hS_at_bad.le
      exact sub_pos.mpr (phiS_strictMonoOn hSs_pos h1 h2 hS_at_bad)
    have hg_lt := hg_anti ⟨le_rfl, hx₀_lt.le⟩ ⟨hx₀_lt.le, le_rfl⟩ hx₀_lt
    linarith
  refine ⟨?_, hcurve⟩
  by_contra hgt; push Not at hgt
  -- If `I t1 < I t3`, there is `s₂ ∈ (t2, t3)` with `I s₂ = I t1`, so `Ss = S t1 < S s₂`,
  -- contradicting `hcurve`!
  have h12_le : I t2 ≤ I t1 :=
    hanti1.antitoneOn ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12.le
  obtain ⟨s₂, hs₂, hIs₂⟩ := intermediate_value_Icc h23.le
    (hIcont.mono fun t ht => (ht0_nn.trans (h01.le.trans h12.le)).trans ht.1) ⟨h12_le, hgt.le⟩
  have hs₂_open : s₂ ∈ Ioo t2 t3 := by
    refine ⟨lt_of_le_of_ne hs₂.1 ?_, lt_of_le_of_ne hs₂.2 ?_⟩
    · intro heq
      have : I t2 = I t1 := heq.symm ▸ hIs₂
      exact (hanti1 ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12).ne this
    · intro heq
      exact hgt.ne (heq ▸ hIs₂).symm
  have hS_gt : Ss < S s₂ := by
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    exact c.S_gt (k + 1) s₂ (by rwa [h3, h2])
  have hle := hcurve t1 ⟨h01.le, le_rfl⟩ s₂ hs₂ hIs₂.symm
  rw [c.S_eq (2 * k + 1)] at hle
  linarith

/-- Continuity of the inverse of a strictly decreasing function on a compact interval. -/
private lemma continuousOn_inv_of_strictAntiOn {f inv : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hanti : StrictAntiOn f (Icc a b))
    (hmem : ∀ x ∈ Icc c d, inv x ∈ Icc a b) (heq : ∀ x ∈ Icc c d, f (inv x) = x) :
    ContinuousOn inv (Icc c d) := by
  have hmono : StrictMonoOn (fun t => -f t) (Icc a b) := fun x hx y hy hxy =>
    neg_lt_neg (hanti hx hy hxy)
  have hcont := continuousOn_inv_of_strictMonoOn (f := fun t => -f t) (inv := fun x => inv (-x))
    (c := -d) (d := -c) hab hmono
    (fun x hx => hmem (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun x hx => by simp [heq (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩])
  have hcomp := hcont.comp (continuousOn_neg (s := Icc c d))
    (fun x hx => ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩)
  simpa only [Function.comp_def, neg_neg] using hcomp

/-- **Descending branch comparison**: if $M_{k+1} \le M_k$, then $m_{k+2} \ge m_{k+1}$, and at
every shared $I$-value $x \in [m_{k+2}, M_{k+1}]$ the new descending curve lies above the previous
one ($S_{k+1}^-(x) \ge S_k^-(x)$). -/
private lemma desc_branch_comparison {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) (k : ℕ)
    (hM : I (c.τ (2 * k + 3)) ≤ I (c.τ (2 * k + 1))) :
    I (c.τ (2 * k + 2)) ≤ I (c.τ (2 * k + 4)) ∧
      ∀ s₁ ∈ Icc (c.τ (2 * k + 1)) (c.τ (2 * k + 2)),
        ∀ s₂ ∈ Icc (c.τ (2 * k + 3)) (c.τ (2 * k + 4)),
          I s₁ = I s₂ → S s₁ ≤ S s₂ := by
  set Ss := P.δ / P.β with hSs
  have hSs_pos : 0 < Ss := div_pos (params_δ_pos P) P.β_pos
  set t1 := c.τ (2 * k + 1)
  set t2 := c.τ (2 * k + 2)
  set t3 := c.τ (2 * k + 3)
  set t4 := c.τ (2 * k + 4)
  have ht1_nn : 0 ≤ t1 := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have h12 : t1 < t2 := c.strictMono (by omega)
  have h23 : t2 < t3 := c.strictMono (by omega)
  have h34 : t3 < t4 := c.strictMono (by omega)
  have hanti1 := strictAntiOn_I_desc h c k
  have hmono2 : StrictMonoOn I (Icc t2 t3) := by
    have := strictMonoOn_I_asc h c (k + 1)
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rwa [h3, h2] at this
  have hanti2 : StrictAntiOn I (Icc t3 t4) := by
    have := strictAntiOn_I_desc h c (k + 1)
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have h4 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    rwa [h4, h3] at this
  have hIcont := continuousOn_I_of_isSolution h
  have hScont := continuousOn_S_of_isSolution h
  have hcurve : ∀ s₁ ∈ Icc t1 t2, ∀ s₂ ∈ Icc t3 t4, I s₁ = I s₂ → S s₁ ≤ S s₂ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₁_bad, hs₁_bad, s₂_bad, hs₂_bad, hIbad, hSbad⟩ := hnot
    set x_bad := I s₂_bad
    have hx_hi : x_bad ≤ I t3 := hanti2.antitoneOn ⟨le_rfl, h34.le⟩ hs₂_bad hs₂_bad.1
    have hx_lo1 : I t2 ≤ x_bad := hIbad ▸ hanti1.antitoneOn hs₁_bad ⟨h12.le, le_rfl⟩ hs₁_bad.2
    have hx_lo2 : I t4 ≤ x_bad := hanti2.antitoneOn hs₂_bad ⟨h34.le, le_rfl⟩ hs₂_bad.2
    have hex1 : ∀ x ∈ Icc x_bad (I t3), ∃ s ∈ Icc t1 t2, I s = x := fun x hx =>
      intermediate_value_Icc' h12.le (hIcont.mono fun t ht => ht1_nn.trans ht.1)
        ⟨hx_lo1.trans hx.1, hx.2.trans hM⟩
    have hex2 : ∀ x ∈ Icc x_bad (I t3), ∃ s ∈ Icc t3 t4, I s = x := fun x hx =>
      intermediate_value_Icc' h34.le
        (hIcont.mono fun t ht => (ht1_nn.trans (h12.le.trans h23.le)).trans ht.1)
        ⟨hx_lo2.trans hx.1, hx.2⟩
    let inv₁ : ℝ → ℝ := fun x => if hx : x ∈ Icc x_bad (I t3) then (hex1 x hx).choose else t1
    let inv₂ : ℝ → ℝ := fun x => if hx : x ∈ Icc x_bad (I t3) then (hex2 x hx).choose else t3
    have hinv1_mem {x : ℝ} (hx : x ∈ Icc x_bad (I t3)) : inv₁ x ∈ Icc t1 t2 := by
      simp only [inv₁, dite_eq_left hx]; exact (hex1 x hx).choose_spec.1
    have hinv1_eq {x : ℝ} (hx : x ∈ Icc x_bad (I t3)) : I (inv₁ x) = x := by
      simp only [inv₁, dite_eq_left hx]; exact (hex1 x hx).choose_spec.2
    have hinv2_mem {x : ℝ} (hx : x ∈ Icc x_bad (I t3)) : inv₂ x ∈ Icc t3 t4 := by
      simp only [inv₂, dite_eq_left hx]; exact (hex2 x hx).choose_spec.1
    have hinv2_eq {x : ℝ} (hx : x ∈ Icc x_bad (I t3)) : I (inv₂ x) = x := by
      simp only [inv₂, dite_eq_left hx]; exact (hex2 x hx).choose_spec.2
    have hinv1_cont : ContinuousOn inv₁ (Icc x_bad (I t3)) :=
      continuousOn_inv_of_strictAntiOn h12.le hanti1 (fun _ hx => hinv1_mem hx)
        (fun _ hx => hinv1_eq hx)
    have hinv2_cont : ContinuousOn inv₂ (Icc x_bad (I t3)) :=
      continuousOn_inv_of_strictAntiOn h34.le hanti2 (fun _ hx => hinv2_mem hx)
        (fun _ hx => hinv2_eq hx)
    let S₁ : ℝ → ℝ := fun x => S (inv₁ x)
    let S₂ : ℝ → ℝ := fun x => S (inv₂ x)
    have hS1_cont : ContinuousOn S₁ (Icc x_bad (I t3)) :=
      (hScont.mono fun t ht => ht).comp hinv1_cont fun x hx => ht1_nn.trans (hinv1_mem hx).1
    have hS2_cont : ContinuousOn S₂ (Icc x_bad (I t3)) :=
      (hScont.mono fun t ht => ht).comp hinv2_cont fun x hx =>
        (ht1_nn.trans (h12.le.trans h23.le)).trans (hinv2_mem hx).1
    have hS1_le_Ss : ∀ x ∈ Icc x_bad (I t3), S₁ x ≤ Ss := fun x hx => by
      have hm := hinv1_mem hx
      rcases hm.1.eq_or_lt with h1 | h1
      · rw [show S₁ x = S t1 from by simp [S₁, ← h1]]; exact (c.S_eq (2 * k + 1)).le
      · rcases hm.2.eq_or_lt with h2 | h2
        · rw [show S₁ x = S t2 from by simp [S₁, h2]]; exact (c.S_eq (2 * k + 2)).le
        · exact (c.S_lt k (inv₁ x) ⟨h1, h2⟩).le
    have hS2_at_hi : S₂ (I t3) = Ss := by
      have h2eq : inv₂ (I t3) = t3 :=
        hanti2.injOn (hinv2_mem ⟨hx_hi, le_rfl⟩) ⟨le_rfl, h34.le⟩ (hinv2_eq ⟨hx_hi, le_rfl⟩)
      simp only [S₂, h2eq]; exact c.S_eq (2 * k + 3)
    have hS_at_bad : S₂ x_bad < S₁ x_bad := by
      have h1eq : inv₁ x_bad = s₁_bad :=
        hanti1.injOn (hinv1_mem ⟨le_rfl, hx_hi⟩) hs₁_bad ((hinv1_eq ⟨le_rfl,
          hx_hi⟩).trans hIbad.symm)
      have h2eq : inv₂ x_bad = s₂_bad :=
        hanti2.injOn (hinv2_mem ⟨le_rfl, hx_hi⟩) hs₂_bad (hinv2_eq ⟨le_rfl, hx_hi⟩)
      simpa only [S₁, S₂, h1eq, h2eq] using hSbad
    -- Let `x₀ = sInf {x ∈ [x_bad, I t3] | S₁ x ≤ S₂ x}`.
    let A : Set ℝ := {x ∈ Icc x_bad (I t3) | S₁ x ≤ S₂ x}
    have hAne : A.Nonempty := ⟨I t3, ⟨hx_hi, le_rfl⟩, (hS1_le_Ss _ ⟨hx_hi,
      le_rfl⟩).trans hS2_at_hi.ge⟩
    have hAclosed : IsClosed A := by
      have hcl := (hS1_cont.sub hS2_cont).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Iic (a := (0 : ℝ)))
      have hEq : A = {x ∈ Icc x_bad (I t3) | S₁ x - S₂ x ≤ 0} := by
        ext x; simp only [A, mem_ofPred_eq, sub_nonpos]
      rwa [hEq]
    set x₀ := sInf A with hx₀_def
    have hx₀_mem : x₀ ∈ A := hAclosed.csInf_mem hAne ⟨x_bad, fun x hx => hx.1.1⟩
    have hx₀_gt : x_bad < x₀ := lt_of_le_of_ne hx₀_mem.1.1 fun heq =>
      hS_at_bad.not_ge (heq ▸ hx₀_mem.2)
    have hlt_on : ∀ x ∈ Ico x_bad x₀, S₂ x < S₁ x := fun x hx => by
      by_contra hle; push Not at hle
      exact hx.2.not_ge (csInf_le ⟨x_bad, fun y hy => hy.1.1⟩ ⟨⟨hx.1, hx.2.le.trans hx₀_mem.1.2⟩,
        hle⟩)
    have hS_eq_x0 : S₁ x₀ = S₂ x₀ := by
      refine le_antisymm hx₀_mem.2 ?_
      have htend : Tendsto (fun n : ℕ => x₀ - (x₀ - x_bad) / (n + 1)) atTop (𝓝[Ico x_bad x₀] x₀) :=
        by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => ?_)
        · have h0 : Tendsto (fun n : ℕ => (x₀ - x_bad) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hle1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact ⟨by linarith [div_le_self (sub_nonneg.mpr hx₀_gt.le) hle1],
            by linarith [div_pos (sub_pos.mpr hx₀_gt) hpos]⟩
      have h1 := ((hS1_cont x₀ hx₀_mem.1).mono (Ico_subset_Icc_self.trans
        (Icc_subset_Icc_right hx₀_mem.1.2))).tendsto.comp htend
      have h2 := ((hS2_cont x₀ hx₀_mem.1).mono (Ico_subset_Icc_self.trans
        (Icc_subset_Icc_right hx₀_mem.1.2))).tendsto.comp htend
      exact le_of_tendsto_of_tendsto h2 h1 (Eventually.of_forall fun n => (hlt_on _ (by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by linarith [div_le_self (sub_nonneg.mpr hx₀_gt.le) hle1],
          by linarith [div_pos (sub_pos.mpr hx₀_gt) hpos]⟩)).le)
    let g : ℝ → ℝ := fun x => phiS Ss (S₂ x) - phiS Ss (S₁ x)
    have hg_cont : ContinuousOn g (Icc x_bad x₀) := by
      have hsub : Icc x_bad x₀ ⊆ Icc x_bad (I t3) := Icc_subset_Icc_right hx₀_mem.1.2
      have hS1p : ∀ x ∈ Icc x_bad x₀, S₁ x ≠ 0 := fun x hx =>
        ne_of_gt (h.mem_domain_of_nonneg (ht1_nn.trans (hinv1_mem (hsub hx)).1)).2.1
      have hS2p : ∀ x ∈ Icc x_bad x₀, S₂ x ≠ 0 := fun x hx =>
        ne_of_gt (h.mem_domain_of_nonneg
          ((ht1_nn.trans (h12.le.trans h23.le)).trans (hinv2_mem (hsub hx)).1)).2.1
      exact ((hS2_cont.mono hsub).sub (continuousOn_const.mul
          (continuousOn_log.comp (hS2_cont.mono hsub) hS2p))).sub
        ((hS1_cont.mono hsub).sub (continuousOn_const.mul
          (continuousOn_log.comp (hS1_cont.mono hsub) hS1p)))
    have hg_mono : StrictMonoOn g (Icc x_bad x₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x_bad x₀) hg_cont fun x hx => ?_
      rw [interior_Icc] at hx
      have hx_mem : x ∈ Icc x_bad (I t3) := ⟨hx.1.le, hx.2.le.trans hx₀_mem.1.2⟩
      have h1_mem := hinv1_mem hx_mem
      have h2_mem := hinv2_mem hx_mem
      have h1_open : inv₁ x ∈ Ioo t1 t2 := by
        refine ⟨lt_of_le_of_ne h1_mem.1 ?_, lt_of_le_of_ne h1_mem.2 ?_⟩
        · intro heq
          have hx1 : x = I t1 := by rw [← hinv1_eq hx_mem, ← heq]
          linarith [hx.2, hx₀_mem.1.2, hM]
        · intro heq
          have hx2 : x = I t2 := by rw [← hinv1_eq hx_mem, heq]
          linarith [hx.1, hx_lo1]
      have h2_open : inv₂ x ∈ Ioo t3 t4 := by
        refine ⟨lt_of_le_of_ne h2_mem.1 ?_, lt_of_le_of_ne h2_mem.2 ?_⟩
        · intro heq
          have hx3 : x = I t3 := by rw [← hinv2_eq hx_mem, ← heq]
          linarith [hx.2, hx₀_mem.1.2]
        · intro heq
          have hx4 : x = I t4 := by rw [← hinv2_eq hx_mem, heq]
          linarith [hx.1, hx_lo2]
      have hS1_lt : S₁ x < Ss := c.S_lt k (inv₁ x) h1_open
      have hS2_lt : S₂ x < Ss := by
        have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        have h4 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
        exact c.S_lt (k + 1) (inv₂ x) (by rwa [h4, h3])
      have hS2_lt_S1 : S₂ x < S₁ x := hlt_on x ⟨hx.1.le, hx.2⟩
      have hdom1 := h.mem_domain_of_nonneg (ht1_nn.trans h1_mem.1)
      have hdom2 := h.mem_domain_of_nonneg ((ht1_nn.trans (h12.le.trans h23.le)).trans h2_mem.1)
      have hx_pos : 0 < x := hinv1_eq hx_mem ▸ hdom1.1
      have hd_branch : ∀ (a b : ℝ) (inv : ℝ → ℝ),
          0 ≤ a → a < b → ContinuousOn inv (Icc x_bad (I t3)) →
          (∀ y ∈ Icc x_bad (I t3), inv y ∈ Icc a b ∧ I (inv y) = y) →
          inv x ∈ Ioo a b → S (inv x) < Ss →
          HasDerivAt (fun y => phiS Ss (S (inv y)))
            (-1 - (preisach P.q P.vNat ν I (inv x) + P.μ) / (P.β * x) +
              P.μ / (P.β * x * S (inv x))) x := by
        intro a b inv ha _ hinv_c hinv_spec hopen hSlt
        have hI' : HasDerivAt I (P.β * x * (S (inv x) - Ss)) (inv x) := by
          have hd := (h.hasDerivWithinAt_I (inv x) (ha.trans hopen.1.le)).hasDerivAt
            (Ici_mem_nhds (lt_of_le_of_lt ha hopen.1))
          refine hd.congr_deriv ?_
          rw [(hinv_spec x hx_mem).2, hSs]; field_simp [P.β_pos.ne']
        have hI'_neg : P.β * x * (S (inv x) - Ss) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos P.β_pos hx_pos) (sub_neg.mpr hSlt)
        have hinv_d : HasDerivAt inv (P.β * x * (S (inv x) - Ss))⁻¹ x := by
          have hev : (fun y => I (inv y)) =ᶠ[𝓝 x] id := by
            filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
            exact (hinv_spec y ⟨hy.1.le, hy.2.le.trans hx₀_mem.1.2⟩).2
          exact HasDerivAt.of_local_left_inverse
            ((hinv_c x hx_mem).continuousAt (Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 hx₀_mem.1.2)))
            hI' hI'_neg.ne hev
        have hS' : HasDerivAt S (rhsS P ν I S (inv x)) (inv x) :=
          (h.hasDerivWithinAt_S (inv x) (ha.trans hopen.1.le)).hasDerivAt
            (Ici_mem_nhds (lt_of_le_of_lt ha hopen.1))
        have hSinv_d := hS'.comp x hinv_d
        have hSpos : 0 < S (inv x) := (h.mem_domain_of_nonneg (ha.trans hopen.1.le)).2.1
        have hphi_d : HasDerivAt (phiS Ss) (1 - Ss / S (inv x)) (S (inv x)) := by
          unfold phiS
          have h1 := (hasDerivAt_id (S (inv x))).sub ((hasDerivAt_log hSpos.ne').const_mul Ss)
          refine h1.congr_deriv ?_; simp [div_eq_mul_inv]
        refine (hphi_d.comp x hSinv_d).congr_deriv ?_
        unfold rhsS
        rw [(hinv_spec x hx_mem).2]
        have hsub_ne : S (inv x) - Ss ≠ 0 := (sub_neg.mpr hSlt).ne
        field_simp [P.β_pos.ne', hx_pos.ne', hSpos.ne', hsub_ne]
        ring
      have hd1 := hd_branch t1 t2 inv₁ ht1_nn h12 hinv1_cont
        (fun y hy => ⟨hinv1_mem hy, hinv1_eq hy⟩) h1_open hS1_lt
      have hd2 := hd_branch t3 t4 inv₂ (ht1_nn.trans (h12.le.trans h23.le)) h34 hinv2_cont
        (fun y hy => ⟨hinv2_mem hy, hinv2_eq hy⟩) h2_open hS2_lt
      have hdg : HasDerivAt g _ x := hd2.sub hd1
      rw [hdg.deriv]
      have hv_le : preisach P.q P.vNat ν I (inv₂ x) ≤ preisach P.q P.vNat ν I (inv₁ x) := by
        unfold preisach
        refine add_le_add le_rfl (setIntegral_mono_on (integrableOn_q_mul_relay h.initialState)
          (integrableOn_q_mul_relay h.initialState) measurableSet_plane fun α hα => ?_)
        exact mul_le_mul_of_nonneg_left
          (relay_desc_le_of_max_le hα.2.1 ht1_nn h12.le h23.le h1_mem h2_mem.1
            hanti1.antitoneOn hmono2.monotoneOn
            (hanti2.antitoneOn.mono (Icc_subset_Icc_right h2_mem.2))
            hM ((hinv2_eq hx_mem).trans (hinv1_eq hx_mem).symm) (h.initialState.2 α hα).1)
          (P.q_pos α hα).le
      have hterm1 : (preisach P.q P.vNat ν I (inv₂ x) + P.μ) / (P.β * x) ≤
          (preisach P.q P.vNat ν I (inv₁ x) + P.μ) / (P.β * x) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos P.β_pos hx_pos).le
      have hterm2 : P.μ / (P.β * x * S₁ x) < P.μ / (P.β * x * S₂ x) :=
        div_lt_div_of_pos_left P.μ_pos (mul_pos (mul_pos P.β_pos hx_pos) hdom2.2.1)
          (mul_lt_mul_of_pos_left hS2_lt_S1 (mul_pos P.β_pos hx_pos))
      linarith
    have hg0 : g x₀ = 0 := by simp [g, hS_eq_x0]
    have hg_pos : 0 < g x_bad := by
      have h1 : S₁ x_bad ≤ Ss := hS1_le_Ss x_bad ⟨le_rfl, hx_hi⟩
      have h2 : 0 < S₂ x_bad :=
        (h.mem_domain_of_nonneg ((ht1_nn.trans (h12.le.trans h23.le)).trans
          (hinv2_mem ⟨le_rfl, hx_hi⟩).1)).2.1
      exact sub_pos.mpr (phiS_strictAntiOn hSs_pos ⟨h2, hS_at_bad.le.trans h1⟩
        ⟨h2.trans hS_at_bad, h1⟩ hS_at_bad)
    have hg_lt := hg_mono ⟨le_rfl, hx₀_gt.le⟩ ⟨hx₀_gt.le, le_rfl⟩ hx₀_gt
    linarith
  refine ⟨?_, hcurve⟩
  by_contra hlt; push Not at hlt
  have h23_le : I t2 ≤ I t3 :=
    hmono2.monotoneOn ⟨le_rfl, h23.le⟩ ⟨h23.le, le_rfl⟩ h23.le
  obtain ⟨s₂, hs₂, hIs₂⟩ := intermediate_value_Icc' h34.le
    (hIcont.mono fun t ht => (ht1_nn.trans (h12.le.trans h23.le)).trans ht.1) ⟨hlt.le, h23_le⟩
  have hs₂_open : s₂ ∈ Ioo t3 t4 := by
    refine ⟨lt_of_le_of_ne hs₂.1 ?_, lt_of_le_of_ne hs₂.2 ?_⟩
    · intro heq
      have : I t3 = I t2 := heq.symm ▸ hIs₂
      exact (hmono2 ⟨le_rfl, h23.le⟩ ⟨h23.le, le_rfl⟩ h23).ne this.symm
    · intro heq
      exact hlt.ne (heq ▸ hIs₂)
  have hS_lt : S s₂ < Ss := by
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have h4 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    exact c.S_lt (k + 1) s₂ (by rwa [h4, h3])
  have hle := hcurve t2 ⟨h12.le, le_rfl⟩ s₂ hs₂ hIs₂.symm
  rw [c.S_eq (2 * k + 2)] at hle
  linarith

/-- **Nested-interval dichotomy**: the consecutive local minima $m_k = I(\tau_{2k})$ and local
maxima $M_k = I(\tau_{2k+1})$ are either eventually contracting ($m_k \uparrow$, $M_k \downarrow$)
or everywhere strictly expanding ($m_k \downarrow$, $M_k \uparrow$). -/
private lemma nested_interval_dichotomy {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) :
    (∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      I (c.τ (2 * k)) ≤ I (c.τ (2 * k + 2)) ∧ I (c.τ (2 * k + 3)) ≤ I (c.τ (2 * k + 1))) ∨
    (∀ k : ℕ, I (c.τ (2 * k + 2)) < I (c.τ (2 * k)) ∧
      I (c.τ (2 * k + 1)) < I (c.τ (2 * k + 3))) := by
  by_cases hcon : ∃ k₀ : ℕ, I (c.τ (2 * k₀)) ≤ I (c.τ (2 * k₀ + 2)) ∨
      I (c.τ (2 * k₀ + 3)) ≤ I (c.τ (2 * k₀ + 1))
  · left
    obtain ⟨k₀, h0⟩ := hcon
    -- From `k₀`, by induction `k₀ + 1` onward has BOTH `m_{k} ≤ m_{k+1}` and `M_{k+1} ≤ M_k`!
    have hind : ∀ j : ℕ,
        I (c.τ (2 * (k₀ + 1 + j))) ≤ I (c.τ (2 * (k₀ + 1 + j) + 2)) ∧
        I (c.τ (2 * (k₀ + 1 + j) + 3)) ≤ I (c.τ (2 * (k₀ + 1 + j) + 1)) := by
      intro j
      induction j with
      | zero =>
        have hM0 : I (c.τ (2 * k₀ + 3)) ≤ I (c.τ (2 * k₀ + 1)) := by
          rcases h0 with hm0 | hM0
          · exact (asc_branch_comparison h c k₀ hm0).1
          · exact hM0
        have hm1 : I (c.τ (2 * k₀ + 2)) ≤ I (c.τ (2 * k₀ + 4)) :=
          (desc_branch_comparison h c k₀ hM0).1
        have hM1 : I (c.τ (2 * (k₀ + 1) + 3)) ≤ I (c.τ (2 * (k₀ + 1) + 1)) := by
          have hm1' : I (c.τ (2 * (k₀ + 1))) ≤ I (c.τ (2 * (k₀ + 1) + 2)) := by
            have h1 : 2 * (k₀ + 1) = 2 * k₀ + 2 := by omega
            have h2 : 2 * (k₀ + 1) + 2 = 2 * k₀ + 4 := by omega
            rwa [h2, h1]
          exact (asc_branch_comparison h c (k₀ + 1) hm1').1
        have h1 : 2 * (k₀ + 1 + 0) = 2 * k₀ + 2 := by omega
        have h2 : 2 * (k₀ + 1 + 0) + 2 = 2 * k₀ + 4 := by omega
        exact ⟨by rwa [h2, h1], by simpa using hM1⟩
      | succ j ih =>
        have hm_next : I (c.τ (2 * (k₀ + 1 + (j + 1)))) ≤
            I (c.τ (2 * (k₀ + 1 + (j + 1)) + 2)) := by
          have := (desc_branch_comparison h c (k₀ + 1 + j) ih.2).1
          have h1 : 2 * (k₀ + 1 + (j + 1)) = 2 * (k₀ + 1 + j) + 2 := by omega
          have h2 : 2 * (k₀ + 1 + (j + 1)) + 2 = 2 * (k₀ + 1 + j) + 4 := by omega
          rwa [h2, h1]
        exact ⟨hm_next, (asc_branch_comparison h c (k₀ + 1 + (j + 1)) hm_next).1⟩
    refine ⟨k₀ + 1, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hind j
  · right
    push Not at hcon
    exact hcon

end CrossingAndComparison

/-! ### Section 3: Convergence to endemic equilibrium or simple periodic orbit (Theorem 1) -/

section Theorem1

/-- Linear relaxation lemma: if $S'(t) = \mu - c(t) S(t)$ on $[T, \infty)$ with $c(t) \to c_1 > 0$,
then $S(t) \to \mu / c_1$. -/
private lemma tendsto_of_linear_relax {f c : ℝ → ℝ} {μ c₁ T : ℝ} (hc₁ : 0 < c₁)
    (hf : ∀ t, T ≤ t → HasDerivAt f (μ - c t * f t) t) (hc : Tendsto c atTop (𝓝 c₁)) :
    Tendsto f atTop (𝓝 (μ / c₁)) := by
  set L := μ / c₁
  rw [Metric.tendsto_nhds]
  intro ε hε
  set lam := c₁ / 2
  have hlam : 0 < lam := by positivity
  set η := min (c₁ / 2) (ε * c₁ / (8 * (|L| + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.mp hc η hη
  set t0 := max T T1
  have hT_le : T ≤ t0 := le_max_left _ _
  have hT1_le : T1 ≤ t0 := le_max_right _ _
  -- Show `|f (t0 + r) - L| ≤ |f t0 - L| * exp (-lam * r) + ε / 4` for all `r ≥ 0`!
  set G := |L| * η
  have hG_nn : 0 ≤ G := mul_nonneg (abs_nonneg _) hη.le
  have hG_bound : G / lam ≤ ε / 4 := by
    have h1 : η ≤ ε * c₁ / (8 * (|L| + 1)) := min_le_right _ _
    have h2 : |L| / (|L| + 1) ≤ 1 := (div_le_one (by linarith [abs_nonneg L])).mpr (by linarith)
    have h3 : G / lam = 2 * |L| * η / c₁ := by dsimp [G, lam]; field_simp [hc₁.ne']
    rw [h3, div_le_iff₀ hc₁]
    have h4 : 2 * |L| * η ≤ 2 * |L| * (ε * c₁ / (8 * (|L| + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : 2 * |L| * (ε * c₁ / (8 * (|L| + 1))) = (ε * c₁ / 4) * (|L| / (|L| + 1)) := by
      field_simp [show |L| + 1 ≠ 0 by linarith [abs_nonneg L]]; ring
    have h6 : (ε * c₁ / 4) * (|L| / (|L| + 1)) ≤ ε * c₁ / 4 :=
      mul_le_of_le_one_right (by positivity) h2
    linarith
  have hbound : ∀ r : ℝ, 0 ≤ r →
      (f (t0 + r) - L) ^ 2 ≤
        ((f t0 - L) ^ 2 + (G / lam) ^ 2) * Real.exp (-lam * r) + (G / lam) ^ 2 := by
    intro r hr
    let w : ℝ → ℝ := fun s => f (t0 + s) - L
    let Φ : ℝ → ℝ := fun s => Real.exp (lam * s) * (w s ^ 2 - (G / lam) ^ 2)
    have hΦ_deriv : ∀ s ∈ Icc (0 : ℝ) r,
        HasDerivAt Φ (Real.exp (lam * s) *
          (lam * (w s ^ 2 - (G / lam) ^ 2) +
            2 * w s * (-c (t0 + s) * w s + (μ - c (t0 + s) * L)))) s := by
      intro s hs
      have hfs := (hf (t0 + s) (by linarith [hs.1, hT_le])).comp_const_add t0 s
      have hw : HasDerivAt w (-c (t0 + s) * w s + (μ - c (t0 + s) * L)) s := by
        refine (hfs.sub_const L).congr_deriv ?_
        simp only [w]; ring
      have hw2 : HasDerivAt (fun x => w x ^ 2 - (G / lam) ^ 2)
          (2 * w s * (-c (t0 + s) * w s + (μ - c (t0 + s) * L))) s := by
        have h1 := hw.pow 2
        refine (h1.sub_const _).congr_deriv ?_; ring
      have hexp : HasDerivAt (fun x => Real.exp (lam * x)) (Real.exp (lam * s) * lam) s := by
        have h1 := ((hasDerivAt_id s).const_mul lam).exp
        simpa [mul_comm] using h1
      refine (hexp.mul hw2).congr_deriv ?_; ring
    have hΦ_anti : AntitoneOn Φ (Icc 0 r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
        (fun s hs => (hΦ_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hΦ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hsm := interior_subset hs
      rw [(hΦ_deriv s hsm).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hc_close : |c (t0 + s) - c₁| < η := by
        simpa [Real.dist_eq] using hT1 (t0 + s) (by linarith [hsm.1, hT1_le])
      have hc_ge : lam ≤ c (t0 + s) := by
        have h1 := (abs_lt.mp hc_close).1
        have h2 : η ≤ c₁ / 2 := min_le_left _ _
        dsimp [lam]; linarith
      have hres : |μ - c (t0 + s) * L| ≤ G := by
        have heq : μ - c (t0 + s) * L = -(c (t0 + s) - c₁) * L := by
          dsimp [L]; field_simp [hc₁.ne']; ring
        rw [heq, abs_mul, abs_neg, mul_comm]
        exact mul_le_mul_of_nonneg_left hc_close.le (abs_nonneg _)
      have h2wG : 2 * w s * (μ - c (t0 + s) * L) ≤ lam * w s ^ 2 + G ^ 2 / lam := by
        have h1 : 2 * w s * (μ - c (t0 + s) * L) ≤ 2 * |w s| * G := by
          have ha : |2 * w s * (μ - c (t0 + s) * L)| ≤ 2 * |w s| * G := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact mul_le_mul_of_nonneg_left hres (by positivity)
          exact (le_abs_self _).trans ha
        have hsq : 0 ≤ (lam * |w s| - G) ^ 2 := sq_nonneg _
        have h2 : 2 * |w s| * G ≤ lam * w s ^ 2 + G ^ 2 / lam := by
          have : (lam * |w s| - G) ^ 2 / lam = lam * w s ^ 2 - 2 * |w s| * G + G ^ 2 / lam := by
            rw [sub_sq, mul_pow, sq_abs]; field_simp [hlam.ne']
          have hnn : 0 ≤ (lam * |w s| - G) ^ 2 / lam := div_nonneg hsq hlam.le
          linarith
        linarith
      have hquad : lam * (G / lam) ^ 2 = G ^ 2 / lam := by field_simp [hlam.ne']
      nlinarith [sq_nonneg (w s), hquad, hc_ge, h2wG]
    have hΦ_le := hΦ_anti ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
    simp only [Φ, mul_zero, Real.exp_zero, one_mul] at hΦ_le
    have h1 : w r ^ 2 - (G / lam) ^ 2 ≤ (w 0 ^ 2 - (G / lam) ^ 2) * Real.exp (-lam * r) := by
      have hmul := mul_le_mul_of_nonneg_right hΦ_le (Real.exp_pos (-lam * r)).le
      have hcancel : Real.exp (lam * r) * (w r ^ 2 - (G / lam) ^ 2) * Real.exp (-lam * r) =
          w r ^ 2 - (G / lam) ^ 2 := by
        rw [mul_right_comm, ← Real.exp_add]; simp
      linarith
    have h2 : (w 0 ^ 2 - (G / lam) ^ 2) * Real.exp (-lam * r) ≤
        (w 0 ^ 2 + (G / lam) ^ 2) * Real.exp (-lam * r) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [sq_nonneg (G / lam)]
    simpa [w] using (show w r ^ 2 ≤ (w 0 ^ 2 + (G / lam) ^ 2) * Real.exp (-lam * r) + (G / lam) ^ 2
      by linarith)
  set A := (f t0 - L) ^ 2 + (G / lam) ^ 2 + 1
  have hA : 0 < A := by positivity
  have hexp_tend : Tendsto (fun r : ℝ => A * Real.exp (-lam * r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => -lam * r) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hlam) tendsto_id
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hexp_tend (ε ^ 2 / 2) (by positivity))
  rw [eventually_atTop]
  refine ⟨t0 + max R 0, fun t ht => ?_⟩
  set r := t - t0
  have hr : 0 ≤ r := by linarith [le_max_right R 0]
  have hrR : R ≤ r := by linarith [le_max_left R 0]
  have h1 := hbound r hr
  rw [show t0 + r = t by ring] at h1
  have h2 : A * Real.exp (-lam * r) < ε ^ 2 / 2 := by
    have := hR r hrR
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hA (Real.exp_pos _))] at this
    exact this
  have h3 : ((f t0 - L) ^ 2 + (G / lam) ^ 2) * Real.exp (-lam * r) ≤ A * Real.exp (-lam * r) :=
    mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (Real.exp_pos _).le
  have h4 : (G / lam) ^ 2 ≤ (ε / 4) ^ 2 := by
    nlinarith [div_nonneg hG_nn hlam.le, hG_bound]
  have hsq : (f t - L) ^ 2 < ε ^ 2 := by nlinarith [h1, h2, h3, h4]
  rw [Real.dist_eq]
  nlinarith [sq_abs (f t - L), abs_nonneg (f t - L)]

/-- If `I t → x*` with `0 < x*`, then for every `α ∈ plane` outside the two measure-zero lines
`α.1 = x*` and `α.2 = x*`, the relay state `relay I α (ν α) t` is eventually constant! -/
private lemma relay_eventually_const_of_tendsto {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ x : ℝ}
    (hα : α.1 < α.2) (hν : ν₀ = 0 ∨ ν₀ = 1) (h1 : α.1 ≠ x) (h2 : α.2 ≠ x)
    (hI : Tendsto I atTop (𝓝 x)) :
    ∃ v : ℝ, (v = 0 ∨ v = 1) ∧ ∀ᶠ t in atTop, relay I α ν₀ t = v := by
  by_cases hlt1 : x < α.1
  · refine ⟨0, Or.inl rfl, ?_⟩
    obtain ⟨T, hT⟩ := (hI.eventually (Iio_mem_nhds hlt1)).exists_forall_of_atTop
    rw [eventually_atTop]
    exact ⟨max T 0, fun t ht => relay_eq_zero_of_le (le_max_right T 0 |>.trans ht)
      (hT t (le_max_left T 0 |>.trans ht)).le⟩
  · by_cases hgt2 : α.2 < x
    · refine ⟨1, Or.inr rfl, ?_⟩
      obtain ⟨T, hT⟩ := (hI.eventually (Ioi_mem_nhds hgt2)).exists_forall_of_atTop
      rw [eventually_atTop]
      exact ⟨max T 0, fun t ht => relay_eq_one_of_le hα (le_max_right T 0 |>.trans ht)
        (hT t (le_max_left T 0 |>.trans ht)).le⟩
    · have hmid : α.1 < x ∧ x < α.2 := ⟨lt_of_le_of_ne (not_lt.mp hlt1) h1,
        lt_of_le_of_ne (not_lt.mp hgt2) h2.symm⟩
      obtain ⟨T, hT⟩ := (hI.eventually (Ioo_mem_nhds hmid.1 hmid.2)).exists_forall_of_atTop
      set T0 := max T 0
      have hT0 : 0 ≤ T0 := le_max_right T 0
      have hstay : ∀ t, T0 ≤ t → α.1 < I t ∧ I t < α.2 := fun t ht =>
        hT t ((le_max_left T 0).trans ht)
      -- Show `relay I α ν₀ t = relay I α ν₀ T0` for all `t ≥ T0`!
      have hconst : ∀ t, T0 ≤ t → relay I α ν₀ t = relay I α ν₀ T0 := by
        intro t ht
        have hoff_iff : (∃ s ∈ Icc (0 : ℝ) t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2) ↔
            (∃ s ∈ Icc (0 : ℝ) T0, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s T0, I τ < α.2) := by
          constructor
          · rintro ⟨s, hs, hs1, hs2⟩
            have hsT0 : s ≤ T0 := by
              by_contra hgt; push Not at hgt
              linarith [(hstay s hgt.le).1]
            exact ⟨s, ⟨hs.1, hsT0⟩, hs1, fun τ hτ => hs2 τ ⟨hτ.1, hτ.2.trans ht⟩⟩
          · rintro ⟨s, hs, hs1, hs2⟩
            refine ⟨s, ⟨hs.1, hs.2.trans ht⟩, hs1, fun τ hτ => ?_⟩
            rcases le_or_gt τ T0 with hle | hgt
            · exact hs2 τ ⟨hτ.1, hle⟩
            · exact (hstay τ hgt.le).2
        have hon_iff : (∃ s ∈ Icc (0 : ℝ) t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ) ↔
            (∃ s ∈ Icc (0 : ℝ) T0, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s T0, α.1 < I τ) := by
          constructor
          · rintro ⟨s, hs, hs1, hs2⟩
            have hsT0 : s ≤ T0 := by
              by_contra hgt; push Not at hgt
              linarith [(hstay s hgt.le).2]
            exact ⟨s, ⟨hs.1, hsT0⟩, hs1, fun τ hτ => hs2 τ ⟨hτ.1, hτ.2.trans ht⟩⟩
          · rintro ⟨s, hs, hs1, hs2⟩
            refine ⟨s, ⟨hs.1, hs.2.trans ht⟩, hs1, fun τ hτ => ?_⟩
            rcases le_or_gt τ T0 with hle | hgt
            · exact hs2 τ ⟨hτ.1, hle⟩
            · exact (hstay τ hgt.le).1
        unfold relay
        by_cases c1 : ∃ s ∈ Icc (0 : ℝ) T0, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s T0, I τ < α.2
        · rw [ite_eq_left (hoff_iff.mpr c1), ite_eq_left c1]
        · rw [ite_eq_right (mt hoff_iff.mp c1), ite_eq_right c1]
          by_cases c2 : ∃ s ∈ Icc (0 : ℝ) T0, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s T0, α.1 < I τ
          · rw [ite_eq_left (hon_iff.mpr c2), ite_eq_left c2]
          · rw [ite_eq_right (mt hon_iff.mp c2), ite_eq_right c2]
      exact ⟨relay I α ν₀ T0, relay_eq_zero_or_eq_one hν, eventually_atTop.mpr ⟨T0, hconst⟩⟩

/-- Case 3A: if the local minima and maxima converge to the same positive limit $x_* > 0$,
then the solution converges to an endemic equilibrium $(x_*, \nu_e)$. -/
private lemma tendsto_endemic_of_tendsto_I {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {x : ℝ} (hx : 0 < x)
    (hI : Tendsto I atTop (𝓝 x)) :
    ∃ νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
      Tendsto S atTop (𝓝 (P.δ / P.β)) := by
  classical
  -- Define `νe α` as the pointwise limit of `relay I α (ν α) t` (compatible with `x` everywhere!).
  let νe : ℝ × ℝ → ℝ := fun α =>
    if hα : α ∈ plane ∧ α.1 ≠ x ∧ α.2 ≠ x then
      Classical.choose (relay_eventually_const_of_tendsto (I := I) (ν₀ := ν α)
        hα.1.2.1 (h.initialState.2 α hα.1).1 hα.2.1 hα.2.2 hI)
    else if x ≤ α.1 then 0 else 1
  -- Measure zero of the two lines `{α | α.1 = x}` and `{α | α.2 = x}`.
  have hae_lines : ∀ᵐ α ∂(volume.restrict plane), α ∈ plane ∧ α.1 ≠ x ∧ α.2 ≠ x := by
    have h1 : volume {α : ℝ × ℝ | α.1 = x} = 0 := by
      have heq : {α : ℝ × ℝ | α.1 = x} = {x} ×ˢ (univ : Set ℝ) := by ext α; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have h2 : volume {α : ℝ × ℝ | α.2 = x} = 0 := by
      have heq : {α : ℝ × ℝ | α.2 = x} = (univ : Set ℝ) ×ˢ {x} := by ext α; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have h1' : ∀ᵐ α ∂(volume.restrict plane), α.1 ≠ x := by
      rw [ae_restrict_iff' measurableSet_plane]
      have : volume {α : ℝ × ℝ | ¬ α.1 ≠ x} = 0 := by simpa using h1
      filter_upwards [ae_iff.mpr this] with α hα _ using hα
    have h2' : ∀ᵐ α ∂(volume.restrict plane), α.2 ≠ x := by
      rw [ae_restrict_iff' measurableSet_plane]
      have : volume {α : ℝ × ℝ | ¬ α.2 ≠ x} = 0 := by simpa using h2
      filter_upwards [ae_iff.mpr this] with α hα _ using hα
    filter_upwards [ae_restrict_mem measurableSet_plane, h1', h2'] with α hα h1a h2a
    exact ⟨hα, h1a, h2a⟩
  have hrel_tend : ∀ᵐ α ∂(volume.restrict plane),
      Tendsto (fun t => relay I α (ν α) t) atTop (𝓝 (νe α)) := by
    filter_upwards [hae_lines] with α hα
    have hspec := Classical.choose_spec (relay_eventually_const_of_tendsto (I := I) (ν₀ := ν α)
      hα.1.2.1 (h.initialState.2 α hα.1).1 hα.2.1 hα.2.2 hI)
    have heq : νe α = Classical.choose (relay_eventually_const_of_tendsto (I := I) (ν₀ := ν α)
      hα.1.2.1 (h.initialState.2 α hα.1).1 hα.2.1 hα.2.2 hI) := by simp only [νe, dite_eq_left hα]
    rw [heq]
    exact tendsto_const_nhds.congr' (hspec.2.mono fun _ ht => ht.symm)
  have hνe_meas : AEMeasurable νe (volume.restrict plane) := by
    refine aemeasurable_of_tendsto_metrizable_ae (f := fun n : ℕ => fun α => relay I α (ν α) n)
      atTop (fun n => aemeasurable_relay h.initialState.1 n) ?_
    filter_upwards [hrel_tend] with α hα
    exact hα.comp tendsto_natCast_atTop_atTop
  have hνe_compat : ∀ α ∈ plane, IsCompatible x α (νe α) := by
    intro α hα
    by_cases hne : α.1 ≠ x ∧ α.2 ≠ x
    · have hcond : α ∈ plane ∧ α.1 ≠ x ∧ α.2 ≠ x := ⟨hα, hne.1, hne.2⟩
      have hspec := Classical.choose_spec (relay_eventually_const_of_tendsto (I := I) (ν₀ := ν α)
        hα.2.1 (h.initialState.2 α hα).1 hne.1 hne.2 hI)
      have heq : νe α = Classical.choose (relay_eventually_const_of_tendsto (I := I) (ν₀ := ν α)
        hα.2.1 (h.initialState.2 α hα).1 hne.1 hne.2 hI) := by simp only [νe, dite_eq_left hcond]
      rw [heq]
      refine ⟨hspec.1, fun hle => ?_, fun hle => ?_⟩
      · have hlt : x < α.1 := lt_of_le_of_ne hle hne.1.symm
        obtain ⟨T, hT⟩ := (hI.eventually (Iio_mem_nhds hlt)).exists_forall_of_atTop
        obtain ⟨T', hT'⟩ := eventually_atTop.mp hspec.2
        set t := max (max T T') 0
        have h0 := relay_eq_zero_of_le (ν₀ := ν α) (le_max_right _ _)
          (hT t ((le_max_left T T').trans (le_max_left _ _))).le
        have hv := hT' t ((le_max_right T T').trans (le_max_left _ _))
        linarith
      · have hgt : α.2 < x := lt_of_le_of_ne hle hne.2
        obtain ⟨T, hT⟩ := (hI.eventually (Ioi_mem_nhds hgt)).exists_forall_of_atTop
        obtain ⟨T', hT'⟩ := eventually_atTop.mp hspec.2
        set t := max (max T T') 0
        have h1 := relay_eq_one_of_le (ν₀ := ν α) hα.2.1 (le_max_right _ _)
          (hT t ((le_max_left T T').trans (le_max_left _ _))).le
        have hv := hT' t ((le_max_right T T').trans (le_max_left _ _))
        linarith
    · simp only [νe, dite_eq_right (show ¬ (α ∈ plane ∧ α.1 ≠ x ∧ α.2 ≠ x) from fun h => hne h.2)]
      split_ifs with h1
      · refine ⟨Or.inl rfl, fun _ => rfl, fun h2 => ?_⟩
        linarith [hα.2.1]
      · refine ⟨Or.inr rfl, fun h2 => (h1 h2).elim, fun _ => rfl⟩
  -- Dominated convergence: `preisach P.q P.vNat ν I t → stateRate P νe`.
  have hv_tend : Tendsto (preisach P.q P.vNat ν I) atTop (𝓝 (stateRate P νe)) := by
    unfold preisach stateRate
    refine tendsto_const_nhds.add ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun α => P.q α)
      (Eventually.of_forall fun t =>
        (P.measurable_q.aestronglyMeasurable.mul
          (aemeasurable_relay h.initialState.1 t).aestronglyMeasurable))
      (Eventually.of_forall fun t => by
        filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.q_pos α hα)]
        rcases relay_eq_zero_or_eq_one (h.initialState.2 α hα).1 (I := I) (t := t) with h0 | h1
        · rw [h0, abs_zero, mul_zero]; exact (P.q_pos α hα).le
        · rw [h1, abs_one, mul_one])
      (integrableOn_q_plane P) ?_
    filter_upwards [hrel_tend] with α hα
    exact tendsto_const_nhds.mul hα
  -- Apply `tendsto_of_linear_relax` to `S` on `[1, ∞)`!
  set c_fun : ℝ → ℝ := fun t => P.β * I t + preisach P.q P.vNat ν I t + P.μ
  set c_lim : ℝ := P.β * x + stateRate P νe + P.μ
  have hsr_nn : 0 ≤ stateRate P νe := by
    unfold stateRate
    have hnn : 0 ≤ ∫ α in plane, P.q α * νe α :=
      setIntegral_nonneg measurableSet_plane fun α hα =>
        mul_nonneg (P.q_pos α hα).le (by rcases (hνe_compat α hα).1 with h0 | h1 <;> linarith)
    linarith [P.vNat_nonneg]
  have hclim_pos : 0 < c_lim := by linarith [mul_pos P.β_pos hx, hsr_nn, P.μ_pos]
  have hc_tend : Tendsto c_fun atTop (𝓝 c_lim) :=
    ((tendsto_const_nhds.mul hI).add hv_tend).add tendsto_const_nhds
  have hS_tend : Tendsto S atTop (𝓝 (P.μ / c_lim)) := by
    refine tendsto_of_linear_relax hclim_pos (T := 1) (fun t ht => ?_) hc_tend
    have hd := (h.hasDerivWithinAt_S t (by linarith)).hasDerivAt (Ici_mem_nhds (by linarith))
    refine hd.congr_deriv ?_
    dsimp [c_fun]; ring
  -- Since `S (c.τ n) = P.δ / P.β` and `c.τ n → ∞`, `P.μ / c_lim = P.δ / P.β`!
  have hlim_eq : P.μ / c_lim = P.δ / P.β := by
    have h1 := hS_tend.comp c.tendsto_atTop
    have h2 : Tendsto (fun n => S (c.τ n)) atTop (𝓝 (P.δ / P.β)) := by
      have : (fun n => S (c.τ n)) = fun _ => P.δ / P.β := funext c.S_eq
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  rw [hlim_eq] at hS_tend
  refine ⟨νe, ⟨⟨hνe_meas, hνe_compat⟩, hx, ?_⟩, hI, hS_tend⟩
  have hβ := P.β_pos; have hδ := params_δ_pos P
  have hmul : P.μ * P.β = P.δ * c_lim := by
    have h1 := (div_eq_div_iff hclim_pos.ne' hβ.ne').mp hlim_eq
    linarith
  dsimp [c_lim] at hmul
  field_simp [hβ.ne', hδ.ne']
  linarith

/-- Uniform positive lower bound on the local minima $m_k = I(\tau_{2k})$ when $R_0 > 1$:
since $S$ rebounds above $\delta/\beta$ whenever $I$ is sufficiently small, $m_k$ cannot
converge to $0$. -/
private lemma exists_pos_le_min_of_R0_gt_one {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (hR : 1 < P.R0) (h : IsSolution P ν I S) (c : CrossingSeq P ν I S)
    (hM_ge : ∀ k, I (c.τ 1) ≤ I (c.τ (2 * k + 1))) :
    ∃ m₀ > 0, ∀ k, m₀ ≤ I (c.τ (2 * k)) := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos; have hqM := params_qMax_pos P
  set Ss := P.δ / P.β with hSs
  have hSs_pos : 0 < Ss := div_pos hδ hβ
  have hR' : P.δ * (P.μ + P.vNat) < P.β * P.μ := by
    have hpos : 0 < P.δ * (P.μ + P.vNat) := mul_pos hδ (by linarith [P.vNat_nonneg])
    have := hR; unfold Params.R0 at this; rwa [one_lt_div hpos] at this
  set gap : ℝ := P.μ - (P.μ + P.vNat) * Ss
  have hgap_pos : 0 < gap := by
    dsimp [gap, Ss]
    rw [sub_pos, mul_div_assoc', div_lt_iff₀ hβ]
    linarith
  have hM0_pos : 0 < I (c.τ 1) :=
    (h.mem_domain_of_nonneg (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _)))).1
  set η : ℝ := min (I (c.τ 1) / 2) (gap / (2 * (P.β + P.qMax) * Ss))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  set m_bound : ℝ := η * Real.exp (-(P.δ * (2 * Ss / gap)))
  have hm_bound_pos : 0 < m_bound := mul_pos hη_pos (Real.exp_pos _)
  refine ⟨min (I (c.τ 0)) m_bound, lt_min (h.mem_domain_of_nonneg c.τ0_nonneg).1 hm_bound_pos, ?_⟩
  intro k
  cases k with
  | zero => exact min_le_left _ _
  | succ k =>
    refine (min_le_right _ _).trans ?_
    set t1 := c.τ (2 * k + 1)
    set t2 := c.τ (2 * (k + 1))
    have ht2_eq : t2 = c.τ (2 * k + 2) := rfl
    have ht1_nn : 0 ≤ t1 := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
    have h12 : t1 < t2 := c.strictMono (by omega)
    by_cases hge : η ≤ I t2
    · have hexp1 : Real.exp (-(P.δ * (2 * Ss / gap))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc m_bound = η * Real.exp (-(P.δ * (2 * Ss / gap))) := rfl
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left hexp1 hη_pos.le
        _ = η := mul_one _
        _ ≤ I t2 := hge
    · push Not at hge
      have hIt1 : η ≤ I t1 := by
        have h1 : η ≤ I (c.τ 1) / 2 := min_le_left _ _
        linarith [hM_ge k, hM0_pos]
      have hIcont := continuousOn_I_of_isSolution h
      obtain ⟨tη, htη, hItη⟩ := intermediate_value_Icc' h12.le
        (hIcont.mono fun t ht => ht1_nn.trans ht.1) ⟨hge.le, hIt1⟩
      have hanti : StrictAntiOn I (Icc t1 t2) := ht2_eq ▸ strictAntiOn_I_desc h c k
      -- On `[tη, t2]`, `I t ≤ η` and `S t ≤ Ss`, so `S' t ≥ gap / 2`!
      have hS'_ge : ∀ t ∈ Icc tη t2, gap / 2 ≤ rhsS P ν I S t := by
        intro t ht
        have ht_nn : 0 ≤ t := ht1_nn.trans (htη.1.trans ht.1)
        have hdom := h.mem_domain_of_nonneg ht_nn
        have hIt_le : I t ≤ η := hItη ▸ hanti.antitoneOn htη ⟨htη.1.trans ht.1, ht.2⟩ ht.1
        have hSt_le : S t ≤ Ss := by
          rcases ht.2.eq_or_lt with rfl | hlt2
          · exact (c.S_eq (2 * (k + 1))).le
          · rcases (htη.1.trans ht.1).eq_or_lt with h1 | hgt1
            · rw [← h1]; exact (c.S_eq (2 * k + 1)).le
            · exact (c.S_lt k t ⟨hgt1, ht2_eq ▸ hlt2⟩).le
        have hv_le : preisach P.q P.vNat ν I t ≤ P.vNat + P.qMax * I t :=
          preisach_le (vNat := P.vNat) (M := P.qMax)
            (fun α hα => ⟨(P.q_pos α hα).le, P.q_le α hα⟩)
            (fun α hα => (h.initialState.2 α hα).1) ht_nn hdom.1.le
        have hη_le : (P.β + P.qMax) * η * Ss ≤ gap / 2 := by
          have h1 : η ≤ gap / (2 * (P.β + P.qMax) * Ss) := min_le_right _ _
          have hpos : 0 < (P.β + P.qMax) * Ss := by positivity
          have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
          have heq : gap / (2 * (P.β + P.qMax) * Ss) * ((P.β + P.qMax) * Ss) = gap / 2 := by
            have hne1 : P.β + P.qMax ≠ 0 := (add_pos hβ hqM).ne'
            field_simp [hne1, hSs_pos.ne']
          nlinarith [h2, heq]
        unfold rhsS
        have h1 : (P.β * I t + preisach P.q P.vNat ν I t + P.μ) * S t ≤
            ((P.β + P.qMax) * η + P.vNat + P.μ) * Ss := by
          have ha : P.β * I t + preisach P.q P.vNat ν I t + P.μ ≤
              (P.β + P.qMax) * η + P.vNat + P.μ := by
            nlinarith [hv_le, hIt_le, hβ, hqM]
          have hnn : 0 ≤ (P.β + P.qMax) * η + P.vNat + P.μ := by
            linarith [mul_pos (add_pos hβ hqM) hη_pos, P.vNat_nonneg, hμ]
          exact mul_le_mul ha hSt_le hdom.2.1.le hnn
        dsimp [gap] at hη_le ⊢
        nlinarith [h1, hη_le]
      -- Hence `t2 - tη ≤ 2 * Ss / gap`!
      have hdt_le : t2 - tη ≤ 2 * Ss / gap := by
        have hmvt : (gap / 2) * (t2 - tη) ≤ S t2 - S tη := by
          have hmono : MonotoneOn (fun t => S t - (gap / 2) * t) (Icc tη t2) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc tη t2)
              (((continuousOn_S_of_isSolution h).mono
                (show Icc tη t2 ⊆ Ici 0 from fun t ht => ht1_nn.trans (htη.1.trans ht.1))).sub
                (continuousOn_const.mul continuousOn_id))
              (fun t ht => ?_) (fun t ht => ?_)
            · have htm := interior_subset ht
              have h1 := (h.hasDerivWithinAt_S t (ht1_nn.trans (htη.1.trans htm.1))).hasDerivAt
                (Ici_mem_nhds (by linarith [ht1_nn, htη.1, (interior_Icc (a := tη) (b :=
                  t2) ▸ ht).1]))
              exact (h1.fun_sub ((hasDerivAt_id' t).const_mul (gap /
                2))).differentiableAt.differentiableWithinAt
            · have htm := interior_subset ht
              have h1 := (h.hasDerivWithinAt_S t (ht1_nn.trans (htη.1.trans htm.1))).hasDerivAt
                (Ici_mem_nhds (by linarith [ht1_nn, htη.1, (interior_Icc (a := tη) (b :=
                  t2) ▸ ht).1]))
              have hd := h1.fun_sub ((hasDerivAt_id' t).const_mul (gap / 2))
              rw [hd.deriv]; simp only [mul_one, sub_nonneg]; exact hS'_ge t htm
          have hle := hmono ⟨le_rfl, htη.2⟩ ⟨htη.2, le_rfl⟩ htη.2
          dsimp only at hle; linarith
        have hSη_pos : 0 < S tη := (h.mem_domain_of_nonneg (ht1_nn.trans htη.1)).2.1
        have hSt2 : S t2 = Ss := c.S_eq (2 * (k + 1))
        rw [le_div_iff₀ hgap_pos]
        linarith
      -- Finally, `d/dt (log (I t) + P.δ * t) = P.β * S t ≥ 0`, so `I t2 ≥ η * exp (-P.δ * (t2 -
      -- tη))`!
      have hlog_mono : MonotoneOn (fun t => Real.log (I t) + P.δ * t) (Icc tη t2) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc tη t2)
          ((continuousOn_log.comp
            ((continuousOn_I_of_isSolution h).mono
              (show Icc tη t2 ⊆ Ici 0 from fun t ht => ht1_nn.trans (htη.1.trans ht.1)))
            fun t ht => (h.mem_domain_of_nonneg (ht1_nn.trans (htη.1.trans ht.1))).1.ne').add
            (continuousOn_const.mul continuousOn_id))
          (fun t ht => ?_) (fun t ht => ?_)
        · have htm := interior_subset ht
          have ht_nn := ht1_nn.trans (htη.1.trans htm.1)
          have h1 := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt
            (Ici_mem_nhds (by linarith [ht1_nn, htη.1, (interior_Icc (a := tη) (b := t2) ▸ ht).1]))
          exact ((h1.log (h.mem_domain_of_nonneg ht_nn).1.ne').fun_add
            ((hasDerivAt_id' t).const_mul P.δ)).differentiableAt.differentiableWithinAt
        · have htm := interior_subset ht
          have ht_nn := ht1_nn.trans (htη.1.trans htm.1)
          have hdom := h.mem_domain_of_nonneg ht_nn
          have h1 := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt
            (Ici_mem_nhds (by linarith [ht1_nn, htη.1, (interior_Icc (a := tη) (b := t2) ▸ ht).1]))
          have hd := (h1.log hdom.1.ne').fun_add ((hasDerivAt_id' t).const_mul P.δ)
          rw [hd.deriv]
          have heq : (P.β * I t * S t - P.δ * I t) / I t + P.δ * 1 = P.β * S t := by
            field_simp [hdom.1.ne']; ring
          rw [heq]
          exact mul_nonneg hβ.le hdom.2.1.le
      have hlog_le := hlog_mono ⟨le_rfl, htη.2⟩ ⟨htη.2, le_rfl⟩ htη.2
      dsimp only at hlog_le
      rw [hItη] at hlog_le
      have hI2_pos : 0 < I t2 := (h.mem_domain_of_nonneg (ht1_nn.trans h12.le)).1
      have hlog_ge : Real.log m_bound ≤ Real.log (I t2) := by
        rw [show m_bound = η * Real.exp (-(P.δ * (2 * Ss / gap))) from rfl,
          Real.log_mul hη_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        nlinarith [hlog_le, hdt_le, hδ]
      exact (Real.log_le_log_iff hm_bound_pos hI2_pos).mp hlog_ge

/-- Ascending branch vaccination rate from an initial state $\nu_0$. -/
private noncomputable def ascBranch (P : Params) (ν₀ : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  P.vNat + ∫ α in plane, P.q α * (if α.2 ≤ x then 1 else ν₀ α)

/-- Descending branch vaccination rate from an initial state $\nu_0$. -/
private noncomputable def descBranch (P : Params) (ν₀ : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  P.vNat + ∫ α in plane, P.q α * (if x ≤ α.1 then 0 else ν₀ α)

private lemma integrableOn_q_mul_ite_asc (P : Params) {ν₀ : ℝ × ℝ → ℝ}
    (hν₀ : AEMeasurable ν₀ (volume.restrict plane)) (h01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1)
    (x : ℝ) :
    IntegrableOn (fun α => P.q α * (if α.2 ≤ x then 1 else ν₀ α)) plane volume := by
  have hm : AEMeasurable (fun α : ℝ × ℝ => if α.2 ≤ x then (1 : ℝ) else ν₀ α)
      (volume.restrict plane) := by
    obtain ⟨g, hg_m, hg_ae⟩ := hν₀
    refine ⟨Set.piecewise {α : ℝ × ℝ | α.2 ≤ x} (fun _ => (1 : ℝ)) g,
      measurable_const.piecewise (measurableSet_le measurable_snd measurable_const) hg_m, ?_⟩
    filter_upwards [hg_ae] with α hα
    simp only [Set.piecewise, mem_ofPred_eq, hα]
  refine (integrableOn_q_plane P).mono'
    (P.measurable_q.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.q_pos α hα)]
  split_ifs
  · simp
  · rcases h01 α hα with h0 | h1
    · rw [h0, abs_zero, mul_zero]; exact (P.q_pos α hα).le
    · rw [h1, abs_one, mul_one]

private lemma integrableOn_q_mul_ite_desc (P : Params) {ν₀ : ℝ × ℝ → ℝ}
    (hν₀ : AEMeasurable ν₀ (volume.restrict plane)) (h01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1)
    (x : ℝ) :
    IntegrableOn (fun α => P.q α * (if x ≤ α.1 then 0 else ν₀ α)) plane volume := by
  have hm : AEMeasurable (fun α : ℝ × ℝ => if x ≤ α.1 then (0 : ℝ) else ν₀ α)
      (volume.restrict plane) := by
    obtain ⟨g, hg_m, hg_ae⟩ := hν₀
    refine ⟨Set.piecewise {α : ℝ × ℝ | x ≤ α.1} (fun _ => (0 : ℝ)) g,
      measurable_const.piecewise (measurableSet_le measurable_const measurable_fst) hg_m, ?_⟩
    filter_upwards [hg_ae] with α hα
    simp only [Set.piecewise, mem_ofPred_eq, hα]
  refine (integrableOn_q_plane P).mono'
    (P.measurable_q.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.q_pos α hα)]
  split_ifs
  · simp [(P.q_pos α hα).le]
  · rcases h01 α hα with h0 | h1
    · rw [h0, abs_zero, mul_zero]; exact (P.q_pos α hα).le
    · rw [h1, abs_one, mul_one]

/-- Monotonicity and $q_{\max}$-Lipschitzness of `ascBranch`. -/
private lemma ascBranch_mono_and_lip (P : Params) {ν₀ : ℝ × ℝ → ℝ}
    (hν₀ : AEMeasurable ν₀ (volume.restrict plane)) (h01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1)
    {x y : ℝ} (hxy : x ≤ y) :
    ascBranch P ν₀ x ≤ ascBranch P ν₀ y ∧
      ascBranch P ν₀ y - ascBranch P ν₀ x ≤ P.qMax * (y - x) := by
  have hint_x := integrableOn_q_mul_ite_asc P hν₀ h01 x
  have hint_y := integrableOn_q_mul_ite_asc P hν₀ h01 y
  constructor
  · unfold ascBranch
    refine add_le_add le_rfl (setIntegral_mono_on hint_x hint_y measurableSet_plane fun α hα => ?_)
    apply mul_le_mul_of_nonneg_left _ (P.q_pos α hα).le
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact (h2 (h1.trans hxy)).elim
    · rcases h01 α hα with h0 | h1' <;> linarith
    · exact le_rfl
  · unfold ascBranch
    rw [add_sub_add_left_eq_sub, ← integral_sub hint_y hint_x]
    let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc x y
    have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hfin : volume plane < ⊤ := lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top
    have hind : IntegrableOn (S.indicator (fun _ => P.qMax)) plane volume :=
      (integrableOn_const hfin.ne (C := P.qMax)).indicator hSm
    have hle : ∫ α in plane,
        (P.q α * (if α.2 ≤ y then 1 else ν₀ α) - P.q α * (if α.2 ≤ x then 1 else ν₀ α)) ≤
        ∫ α in plane, S.indicator (fun _ => P.qMax) α := by
      refine setIntegral_mono_on (hint_y.sub hint_x) hind measurableSet_plane fun α hα => ?_
      by_cases hαS : α ∈ S
      · rw [Set.indicator_of_mem hαS]
        have hd : (if α.2 ≤ y then 1 else ν₀ α) - (if α.2 ≤ x then 1 else ν₀ α) ≤ 1 := by
          split_ifs <;> rcases h01 α hα with h0 | h1 <;> linarith
        nlinarith [P.q_pos α hα, P.q_le α hα, hd]
      · rw [Set.indicator_of_notMem hαS]
        have hnot2 : ¬ (x ≤ α.2 ∧ α.2 ≤ y) := fun h2 =>
          hαS ⟨⟨hα.1, hα.2.1.le.trans hα.2.2⟩, h2⟩
        split_ifs with hy hx hx
        · linarith
        · exfalso; exact hnot2 ⟨(not_le.mp hx).le, hy⟩
        · exact (hy (hx.trans hxy)).elim
        · linarith
    have hvol : (volume (plane ∩ S)).toReal ≤ y - x := by
      have h1 : volume (plane ∩ S) ≤ volume S := measure_mono inter_subset_right
      have hS_vol : volume S = ENNReal.ofReal (y - x) := by
        simp only [S, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        norm_num
      rw [hS_vol] at h1
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at h2
    calc ∫ α in plane,
          (P.q α * (if α.2 ≤ y then 1 else ν₀ α) - P.q α * (if α.2 ≤ x then 1 else ν₀ α))
        ≤ ∫ α in plane, S.indicator (fun _ => P.qMax) α := hle
      _ = (volume (plane ∩ S)).toReal * P.qMax := by
          rw [setIntegral_indicator hSm, setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ (y - x) * P.qMax := mul_le_mul_of_nonneg_right hvol (params_qMax_pos P).le
      _ = P.qMax * (y - x) := mul_comm _ _

/-- Monotonicity and $q_{\max}$-Lipschitzness of `descBranch`. -/
private lemma descBranch_mono_and_lip (P : Params) {ν₀ : ℝ × ℝ → ℝ}
    (hν₀ : AEMeasurable ν₀ (volume.restrict plane)) (h01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1)
    {x y : ℝ} (hxy : x ≤ y) :
    descBranch P ν₀ x ≤ descBranch P ν₀ y ∧
      descBranch P ν₀ y - descBranch P ν₀ x ≤ P.qMax * (y - x) := by
  have hint_x := integrableOn_q_mul_ite_desc P hν₀ h01 x
  have hint_y := integrableOn_q_mul_ite_desc P hν₀ h01 y
  constructor
  · unfold descBranch
    refine add_le_add le_rfl (setIntegral_mono_on hint_x hint_y measurableSet_plane fun α hα => ?_)
    apply mul_le_mul_of_nonneg_left _ (P.q_pos α hα).le
    split_ifs with h1 h2 h2
    · exact le_rfl
    · rcases h01 α hα with h0 | h1' <;> linarith
    · exact (h1 (hxy.trans h2)).elim
    · exact le_rfl
  · unfold descBranch
    rw [add_sub_add_left_eq_sub, ← integral_sub hint_y hint_x]
    let S : Set (ℝ × ℝ) := Icc x y ×ˢ Icc (0 : ℝ) 1
    have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hfin : volume plane < ⊤ := lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top
    have hind : IntegrableOn (S.indicator (fun _ => P.qMax)) plane volume :=
      (integrableOn_const hfin.ne (C := P.qMax)).indicator hSm
    have hle : ∫ α in plane,
        (P.q α * (if y ≤ α.1 then 0 else ν₀ α) - P.q α * (if x ≤ α.1 then 0 else ν₀ α)) ≤
        ∫ α in plane, S.indicator (fun _ => P.qMax) α := by
      refine setIntegral_mono_on (hint_y.sub hint_x) hind measurableSet_plane fun α hα => ?_
      by_cases hαS : α ∈ S
      · rw [Set.indicator_of_mem hαS]
        have hd : (if y ≤ α.1 then 0 else ν₀ α) - (if x ≤ α.1 then 0 else ν₀ α) ≤ 1 := by
          split_ifs <;> rcases h01 α hα with h0 | h1 <;> linarith
        nlinarith [P.q_pos α hα, P.q_le α hα, hd]
      · rw [Set.indicator_of_notMem hαS]
        have hnot1 : ¬ (x ≤ α.1 ∧ α.1 ≤ y) := fun h1 =>
          hαS ⟨h1, ⟨hα.1.trans hα.2.1.le, hα.2.2⟩⟩
        split_ifs with hy hx hx
        · linarith
        · exact (hx (hxy.trans hy)).elim
        · exfalso; exact hnot1 ⟨hx, (not_le.mp hy).le⟩
        · linarith
    have hvol : (volume (plane ∩ S)).toReal ≤ y - x := by
      have h1 : volume (plane ∩ S) ≤ volume S := measure_mono inter_subset_right
      have hS_vol : volume S = ENNReal.ofReal (y - x) := by
        simp only [S, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        norm_num
      rw [hS_vol] at h1
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at h2
    calc ∫ α in plane,
          (P.q α * (if y ≤ α.1 then 0 else ν₀ α) - P.q α * (if x ≤ α.1 then 0 else ν₀ α))
        ≤ ∫ α in plane, S.indicator (fun _ => P.qMax) α := hle
      _ = (volume (plane ∩ S)).toReal * P.qMax := by
          rw [setIntegral_indicator hSm, setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ (y - x) * P.qMax := mul_le_mul_of_nonneg_right hvol (params_qMax_pos P).le
      _ = P.qMax * (y - x) := mul_comm _ _

private lemma ascBranch_continuous (P : Params) {ν₀ : ℝ × ℝ → ℝ}
    (hν₀ : AEMeasurable ν₀ (volume.restrict plane)) (h01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1) :
    Continuous (ascBranch P ν₀) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hqM := params_qMax_pos P
  refine ⟨ε / (P.qMax + 1), by positivity, fun y hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_or_gt x y with hxy | hyx
  · have h := ascBranch_mono_and_lip P hν₀ h01 hxy
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    have h1 : y - x < ε / (P.qMax + 1) := by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    calc ascBranch P ν₀ y - ascBranch P ν₀ x ≤ P.qMax * (y - x) := h.2
      _ ≤ P.qMax * (ε / (P.qMax + 1)) := mul_le_mul_of_nonneg_left h1.le (params_qMax_pos P).le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀
          (by linarith [params_qMax_pos P])]; nlinarith [params_qMax_pos P]
  · have h := ascBranch_mono_and_lip P hν₀ h01 hyx.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.1)]
    have h1 : x - y < ε / (P.qMax + 1) := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx.le)] at hdist
    calc ascBranch P ν₀ x - ascBranch P ν₀ y ≤ P.qMax * (x - y) := h.2
      _ ≤ P.qMax * (ε / (P.qMax + 1)) := mul_le_mul_of_nonneg_left h1.le (params_qMax_pos P).le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀
          (by linarith [params_qMax_pos P])]; nlinarith [params_qMax_pos P]

private lemma descBranch_continuous (P : Params) {ν₀ : ℝ × ℝ → ℝ}
    (hν₀ : AEMeasurable ν₀ (volume.restrict plane)) (h01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1) :
    Continuous (descBranch P ν₀) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hqM := params_qMax_pos P
  refine ⟨ε / (P.qMax + 1), by positivity, fun y hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_or_gt x y with hxy | hyx
  · have h := descBranch_mono_and_lip P hν₀ h01 hxy
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    have h1 : y - x < ε / (P.qMax + 1) := by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    calc descBranch P ν₀ y - descBranch P ν₀ x ≤ P.qMax * (y - x) := h.2
      _ ≤ P.qMax * (ε / (P.qMax + 1)) := mul_le_mul_of_nonneg_left h1.le (params_qMax_pos P).le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀
          (by linarith [params_qMax_pos P])]; nlinarith [params_qMax_pos P]
  · have h := descBranch_mono_and_lip P hν₀ h01 hyx.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.1)]
    have h1 : x - y < ε / (P.qMax + 1) := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx.le)] at hdist
    calc descBranch P ν₀ x - descBranch P ν₀ y ≤ P.qMax * (x - y) := h.2
      _ ≤ P.qMax * (ε / (P.qMax + 1)) := mul_le_mul_of_nonneg_left h1.le (params_qMax_pos P).le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀
          (by linarith [params_qMax_pos P])]; nlinarith [params_qMax_pos P]


/-- Quadratic lower bound for $y - x \log(y/x) - x$ when $0 < x \le y \le 1$. -/
private lemma log_sub_div_ge_sq_right {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    (y - x) ^ 2 / 2 ≤ y - x * Real.log (y / x) - x := by
  have hy : 0 < y := hx.trans_le hxy
  have hlog : y - x * Real.log (y / x) - x = ∫ u in x..y, (u - x) / u := by
    have hc : ContinuousOn (fun u => (u - x) / u) (uIcc x y) :=
      (continuousOn_id.sub continuousOn_const).div continuousOn_id fun u hu =>
        ne_of_gt (hx.trans_le (uIcc_of_le hxy ▸ hu).1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => u - x * Real.log u) (f' := fun u => (u - x) / u)
      (fun u hu => by
        have hu0 : 0 < u := hx.trans_le (uIcc_of_le hxy ▸ hu).1
        have h1 := (hasDerivAt_id u).sub ((hasDerivAt_log hu0.ne').const_mul x)
        refine h1.congr_deriv ?_; field_simp [hu0.ne'])
      hc.intervalIntegrable
    rw [hftc, Real.log_div hy.ne' hx.ne']; ring
  have hlow : (y - x) ^ 2 / (2 * y) ≤ ∫ u in x..y, (u - x) / u := by
    have h1 : ∫ u in x..y, (u - x) / y = (y - x) ^ 2 / (2 * y) := by
      have hc : ContinuousOn (fun u => (u - x) / y) (uIcc x y) :=
        (continuousOn_id.sub continuousOn_const).div_const _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => (u - x) ^ 2 / (2 * y)) (f' := fun u => (u - x) / y)
        (fun u _ => by
          have h1 := (((hasDerivAt_id' u).sub_const x).pow 2).div_const (2 * y)
          refine h1.congr_deriv ?_; push_cast; field_simp [hy.ne'])
        hc.intervalIntegrable
      rw [hftc]; ring
    rw [← h1]
    refine intervalIntegral.integral_mono_on hxy
      ((continuousOn_id.sub continuousOn_const).div_const _).intervalIntegrable
      ((continuousOn_id.sub continuousOn_const).div continuousOn_id fun u hu =>
        ne_of_gt (hx.trans_le (uIcc_of_le hxy ▸ hu).1)).intervalIntegrable fun u hu =>
      div_le_div_of_nonneg_left (sub_nonneg.mpr hu.1) (hx.trans_le hu.1) hu.2
  have h2 : (y - x) ^ 2 / 2 ≤ (y - x) ^ 2 / (2 * y) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  linarith

/-- Quadratic lower bound for $y - x \log(y/x) - x$ when $0 < y \le x \le 1$. -/
private lemma log_sub_div_ge_sq_left {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    (x - y) ^ 2 / 2 ≤ y - x * Real.log (y / x) - x := by
  have hx : 0 < x := hy.trans_le hyx
  have hlog : y - x * Real.log (y / x) - x = ∫ u in y..x, (x - u) / u := by
    have hc : ContinuousOn (fun u => (x - u) / u) (uIcc y x) :=
      (continuousOn_const.sub continuousOn_id).div continuousOn_id fun u hu =>
        ne_of_gt (hy.trans_le (uIcc_of_le hyx ▸ hu).1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => x * Real.log u - u) (f' := fun u => (x - u) / u)
      (fun u hu => by
        have hu0 : 0 < u := hy.trans_le (uIcc_of_le hyx ▸ hu).1
        have h1 := ((hasDerivAt_log hu0.ne').const_mul x).sub (hasDerivAt_id u)
        refine h1.congr_deriv ?_; field_simp [hu0.ne'])
      hc.intervalIntegrable
    rw [hftc, Real.log_div hy.ne' hx.ne']; ring
  have hlow : (x - y) ^ 2 / (2 * x) ≤ ∫ u in y..x, (x - u) / u := by
    have h1 : ∫ u in y..x, (x - u) / x = (x - y) ^ 2 / (2 * x) := by
      have hc : ContinuousOn (fun u => (x - u) / x) (uIcc y x) :=
        (continuousOn_const.sub continuousOn_id).div_const _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => -((x - u) ^ 2 / (2 * x))) (f' := fun u => (x - u) / x)
        (fun u _ => by
          have h1 := (((hasDerivAt_const u x).sub (hasDerivAt_id' u)).pow 2).div_const
            (2 * x) |>.neg
          refine h1.congr_deriv ?_; dsimp only [Pi.sub_apply]; push_cast; field_simp [hx.ne']; ring)
        hc.intervalIntegrable
      rw [hftc]; ring
    rw [← h1]
    refine intervalIntegral.integral_mono_on hyx
      ((continuousOn_const.sub continuousOn_id).div_const _).intervalIntegrable
      ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun u hu =>
        ne_of_gt (hy.trans_le (uIcc_of_le hyx ▸ hu).1)).intervalIntegrable fun u hu =>
      div_le_div_of_nonneg_left (sub_nonneg.mpr hu.2) (hy.trans_le hu.1) hu.2
  have h2 : (x - y) ^ 2 / 2 ≤ (x - y) ^ 2 / (2 * x) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  linarith

/-- Quadratic upper bound for the $I$-part of the Lyapunov function. -/
private lemma lyapunov_I_part_le {β qMax m₀ x y : ℝ} {v : ℝ → ℝ}
    (hβ : 0 < β) (hqM : 0 < qMax) (hm₀ : 0 < m₀) (hx : m₀ ≤ x) (hy : m₀ ≤ y)
    (hv_cont : Continuous v) (hv_lip : ∀ a b, a ≤ b → v a ≤ v b ∧ v b - v a ≤ qMax * (b - a)) :
    (y - x * Real.log (y / x) - x) + 1 / β * ∫ u in x..y, (v u - v x) / u ≤
      ((β + qMax) / (2 * β * m₀)) * (y - x) ^ 2 := by
  have hx0 : 0 < x := hm₀.trans_le hx
  have hy0 : 0 < y := hm₀.trans_le hy
  rcases le_or_gt y x with hle | hgt
  · have hlog : y - x * Real.log (y / x) - x = ∫ u in y..x, (x - u) / u := by
      have hc : ContinuousOn (fun u => (x - u) / u) (uIcc y x) :=
        (continuousOn_const.sub continuousOn_id).div continuousOn_id fun u hu =>
          ne_of_gt (hy0.trans_le (uIcc_of_le hle ▸ hu).1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => x * Real.log u - u) (f' := fun u => (x - u) / u)
        (fun u hu => by
          have hu0 : 0 < u := hy0.trans_le (uIcc_of_le hle ▸ hu).1
          have h1 := ((hasDerivAt_log hu0.ne').const_mul x).sub (hasDerivAt_id u)
          refine h1.congr_deriv ?_; field_simp [hu0.ne'])
        hc.intervalIntegrable
      rw [hftc, Real.log_div hy0.ne' hx0.ne']; ring
    have hvint : 1 / β * ∫ u in x..y, (v u - v x) / u = ∫ u in y..x, (v x - v u) / (β * u) := by
      rw [intervalIntegral.integral_symm, mul_neg, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => by field_simp [hβ.ne']; ring
    have hc1 : ContinuousOn (fun u => (x - u) / u) (uIcc y x) :=
      (continuousOn_const.sub continuousOn_id).div continuousOn_id fun u hu =>
        ne_of_gt (hy0.trans_le (uIcc_of_le hle ▸ hu).1)
    have hc2 : ContinuousOn (fun u => (v x - v u) / (β * u)) (uIcc y x) :=
      (continuousOn_const.sub hv_cont.continuousOn).div
        (continuousOn_const.mul continuousOn_id) fun u hu =>
        ne_of_gt (mul_pos hβ (hy0.trans_le (uIcc_of_le hle ▸ hu).1))
    rw [hlog, hvint, ← intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
    have hquad : ∫ u in y..x, ((β + qMax) / (β * m₀)) * (x - u) =
        ((β + qMax) / (2 * β * m₀)) * (y - x) ^ 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x)
        (f := fun u => -(((β + qMax) / (2 * β * m₀)) * (x - u) ^ 2))
        (f' := fun u => ((β + qMax) / (β * m₀)) * (x - u))
        (fun u _ => by
          have h1 := (((hasDerivAt_const u x).sub (hasDerivAt_id' u)).pow 2).const_mul
            ((β + qMax) / (2 * β * m₀)) |>.neg
          refine h1.congr_deriv ?_; dsimp only [Pi.sub_apply]; push_cast; ring)
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable
      rw [hftc]; ring
    rw [← hquad]
    refine intervalIntegral.integral_mono_on hle (hc1.add hc2).intervalIntegrable
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable
      fun u hu => ?_
    have hu_ge : m₀ ≤ u := hy.trans hu.1
    have hu_pos : 0 < u := hm₀.trans_le hu_ge
    have h1 : (x - u) / u ≤ (x - u) / m₀ :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hu.2) hm₀ hu_ge
    have h2 : (v x - v u) / (β * u) ≤ (qMax * (x - u)) / (β * m₀) := by
      calc (v x - v u) / (β * u) ≤ (qMax * (x - u)) / (β * u) :=
            div_le_div_of_nonneg_right (hv_lip u x hu.2).2 (mul_pos hβ hu_pos).le
        _ ≤ (qMax * (x - u)) / (β * m₀) :=
            div_le_div_of_nonneg_left (mul_nonneg hqM.le (sub_nonneg.mpr hu.2))
              (mul_pos hβ hm₀) (mul_le_mul_of_nonneg_left hu_ge hβ.le)
    have heq : (x - u) / m₀ + qMax * (x - u) / (β * m₀) =
        (β + qMax) / (β * m₀) * (x - u) := by field_simp [hβ.ne', hm₀.ne']
    linarith
  · have hlog : y - x * Real.log (y / x) - x = ∫ u in x..y, (u - x) / u := by
      have hc : ContinuousOn (fun u => (u - x) / u) (uIcc x y) :=
        (continuousOn_id.sub continuousOn_const).div continuousOn_id fun u hu =>
          ne_of_gt (hx0.trans_le (uIcc_of_le hgt.le ▸ hu).1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => u - x * Real.log u) (f' := fun u => (u - x) / u)
        (fun u hu => by
          have hu0 : 0 < u := hx0.trans_le (uIcc_of_le hgt.le ▸ hu).1
          have h1 := (hasDerivAt_id u).sub ((hasDerivAt_log hu0.ne').const_mul x)
          refine h1.congr_deriv ?_; field_simp [hu0.ne'])
        hc.intervalIntegrable
      rw [hftc, Real.log_div hy0.ne' hx0.ne']; ring
    have hvint : 1 / β * ∫ u in x..y, (v u - v x) / u = ∫ u in x..y, (v u - v x) / (β * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => by field_simp [hβ.ne']
    have hc1 : ContinuousOn (fun u => (u - x) / u) (uIcc x y) :=
      (continuousOn_id.sub continuousOn_const).div continuousOn_id fun u hu =>
        ne_of_gt (hx0.trans_le (uIcc_of_le hgt.le ▸ hu).1)
    have hc2 : ContinuousOn (fun u => (v u - v x) / (β * u)) (uIcc x y) :=
      (hv_cont.continuousOn.sub continuousOn_const).div
        (continuousOn_const.mul continuousOn_id) fun u hu =>
        ne_of_gt (mul_pos hβ (hx0.trans_le (uIcc_of_le hgt.le ▸ hu).1))
    rw [hlog, hvint, ← intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
    have hquad : ∫ u in x..y, ((β + qMax) / (β * m₀)) * (u - x) =
        ((β + qMax) / (2 * β * m₀)) * (y - x) ^ 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := y)
        (f := fun u => ((β + qMax) / (2 * β * m₀)) * (u - x) ^ 2)
        (f' := fun u => ((β + qMax) / (β * m₀)) * (u - x))
        (fun u _ => by
          have h1 := (((hasDerivAt_id' u).sub_const x).pow 2).const_mul ((β + qMax) / (2 * β * m₀))
          refine h1.congr_deriv ?_; push_cast; ring)
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable
      rw [hftc]; ring
    rw [← hquad]
    refine intervalIntegral.integral_mono_on hgt.le (hc1.add hc2).intervalIntegrable
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable
      fun u hu => ?_
    have hu_ge : m₀ ≤ u := hx.trans hu.1
    have hu_pos : 0 < u := hm₀.trans_le hu_ge
    have h1 : (u - x) / u ≤ (u - x) / m₀ :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hu.1) hm₀ hu_ge
    have h2 : (v u - v x) / (β * u) ≤ (qMax * (u - x)) / (β * m₀) := by
      calc (v u - v x) / (β * u) ≤ (qMax * (u - x)) / (β * u) :=
            div_le_div_of_nonneg_right (hv_lip x u hu.1).2 (mul_pos hβ hu_pos).le
        _ ≤ (qMax * (u - x)) / (β * m₀) :=
            div_le_div_of_nonneg_left (mul_nonneg hqM.le (sub_nonneg.mpr hu.1))
              (mul_pos hβ hm₀) (mul_le_mul_of_nonneg_left hu_ge hβ.le)
    have heq : (u - x) / m₀ + qMax * (u - x) / (β * m₀) =
        (β + qMax) / (β * m₀) * (u - x) := by field_simp [hβ.ne', hm₀.ne']
    linarith

/-- Lower bound on $|s - S^*|$ from a lower bound on $s - S^* \log(s / S^*) - S^*$. -/
private lemma lyapunov_S_part_sep {Ss s d₀ : ℝ} (hSs : 0 < Ss) (hs : 0 < s)
    (hphi : d₀ ^ 2 / 4 ≤ s - Ss * Real.log (s / Ss) - Ss) :
    min (Ss / 2) (Real.sqrt (Ss * (d₀ ^ 2 / 4))) ≤ |s - Ss| := by
  rcases le_or_gt Ss s with hge | hlt
  · have hlog : s - Ss * Real.log (s / Ss) - Ss = ∫ u in Ss..s, (u - Ss) / u := by
      have hc : ContinuousOn (fun u => (u - Ss) / u) (uIcc Ss s) :=
        (continuousOn_id.sub continuousOn_const).div continuousOn_id fun u hu =>
          ne_of_gt (hSs.trans_le (uIcc_of_le hge ▸ hu).1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => u - Ss * Real.log u) (f' := fun u => (u - Ss) / u)
        (fun u hu => by
          have hu0 : 0 < u := hSs.trans_le (uIcc_of_le hge ▸ hu).1
          have h1 := (hasDerivAt_id u).sub ((hasDerivAt_log hu0.ne').const_mul Ss)
          refine h1.congr_deriv ?_; field_simp [hu0.ne'])
        hc.intervalIntegrable
      rw [hftc, Real.log_div hs.ne' hSs.ne']; ring
    have hub : ∫ u in Ss..s, (u - Ss) / u ≤ (s - Ss) ^ 2 / (2 * Ss) := by
      have h1 : ∫ u in Ss..s, (u - Ss) / Ss = (s - Ss) ^ 2 / (2 * Ss) := by
        have hc : ContinuousOn (fun u => (u - Ss) / Ss) (uIcc Ss s) :=
          (continuousOn_id.sub continuousOn_const).div_const _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => (u - Ss) ^ 2 / (2 * Ss)) (f' := fun u => (u - Ss) / Ss)
          (fun u _ => by
            have h1 := (((hasDerivAt_id' u).sub_const Ss).pow 2).div_const (2 * Ss)
            refine h1.congr_deriv ?_; push_cast; field_simp [hSs.ne'])
          hc.intervalIntegrable
        rw [hftc]; ring
      rw [← h1]
      refine intervalIntegral.integral_mono_on hge
        ((continuousOn_id.sub continuousOn_const).div continuousOn_id fun u hu =>
          ne_of_gt (hSs.trans_le (uIcc_of_le hge ▸ hu).1)).intervalIntegrable
        ((continuousOn_id.sub continuousOn_const).div_const _).intervalIntegrable fun u hu =>
        div_le_div_of_nonneg_left (sub_nonneg.mpr hu.1) hSs hu.1
    have hsq : Ss * (d₀ ^ 2 / 4) ≤ (s - Ss) ^ 2 := by
      have h1 : d₀ ^ 2 / 4 ≤ (s - Ss) ^ 2 / (2 * Ss) := by linarith
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [hSs, sq_nonneg d₀]
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    calc min (Ss / 2) (Real.sqrt (Ss * (d₀ ^ 2 / 4)))
        ≤ Real.sqrt (Ss * (d₀ ^ 2 / 4)) := min_le_right _ _
      _ ≤ Real.sqrt ((s - Ss) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = s - Ss := Real.sqrt_sq (sub_nonneg.mpr hge)
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rcases le_or_gt s (Ss / 2) with hhalf | hhalf
    · exact (min_le_left _ _).trans (by linarith)
    · have hlog : s - Ss * Real.log (s / Ss) - Ss = ∫ u in s..Ss, (Ss - u) / u := by
        have hc : ContinuousOn (fun u => (Ss - u) / u) (uIcc s Ss) :=
          (continuousOn_const.sub continuousOn_id).div continuousOn_id fun u hu =>
            ne_of_gt (hs.trans_le (uIcc_of_le hlt.le ▸ hu).1)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => Ss * Real.log u - u) (f' := fun u => (Ss - u) / u)
          (fun u hu => by
            have hu0 : 0 < u := hs.trans_le (uIcc_of_le hlt.le ▸ hu).1
            have h1 := ((hasDerivAt_log hu0.ne').const_mul Ss).sub (hasDerivAt_id u)
            refine h1.congr_deriv ?_; field_simp [hu0.ne'])
          hc.intervalIntegrable
        rw [hftc, Real.log_div hs.ne' hSs.ne']; ring
      have hub : ∫ u in s..Ss, (Ss - u) / u ≤ (Ss - s) ^ 2 / Ss := by
        have h1 : ∫ u in s..Ss, (Ss - u) / (Ss / 2) = (Ss - s) ^ 2 / Ss := by
          have hc : ContinuousOn (fun u => (Ss - u) / (Ss / 2)) (uIcc s Ss) :=
            (continuousOn_const.sub continuousOn_id).div_const _
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u => -((Ss - u) ^ 2 / Ss)) (f' := fun u => (Ss - u) / (Ss / 2))
            (fun u _ => by
              have h1 := (((hasDerivAt_const u Ss).sub (hasDerivAt_id' u)).pow 2).div_const
                Ss |>.neg
              refine h1.congr_deriv ?_; dsimp only [Pi.sub_apply]; push_cast; field_simp [hSs.ne'];
                ring)
            hc.intervalIntegrable
          rw [hftc]; ring
        rw [← h1]
        refine intervalIntegral.integral_mono_on hlt.le
          ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun u hu =>
            ne_of_gt (hs.trans_le (uIcc_of_le hlt.le ▸ hu).1)).intervalIntegrable
          ((continuousOn_const.sub continuousOn_id).div_const _).intervalIntegrable fun u hu =>
          div_le_div_of_nonneg_left (sub_nonneg.mpr hu.2) (by positivity) (hhalf.le.trans hu.1)
      have hsq : Ss * (d₀ ^ 2 / 4) ≤ (Ss - s) ^ 2 := by
        have h1 : d₀ ^ 2 / 4 ≤ (Ss - s) ^ 2 / Ss := by linarith
        rwa [le_div_iff₀ hSs, mul_comm] at h1
      calc min (Ss / 2) (Real.sqrt (Ss * (d₀ ^ 2 / 4)))
          ≤ Real.sqrt (Ss * (d₀ ^ 2 / 4)) := min_le_right _ _
        _ ≤ Real.sqrt ((Ss - s) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Ss - s := Real.sqrt_sq (sub_nonneg.mpr hlt.le)

/-- Antitonicity of the branch Lyapunov function on an interval where `preisach = v ∘ I`. -/
private lemma lyapunov_antitoneOn_branch {P : Params} {ν : ℝ × ℝ → ℝ} {I S v : ℝ → ℝ}
    {a b x : ℝ} (h : IsSolution P ν I S) (ha : 0 ≤ a) (hx : 0 < x) (hv_cont : Continuous v)
    (hv_eq : ∀ t ∈ Icc a b, preisach P.q P.vNat ν I t = v (I t))
    (heq_x : P.μ * (1 - P.δ / P.β) - P.β * (P.δ / P.β) * x = (P.δ / P.β) * v x) :
    AntitoneOn (fun t => lyapunov P.β x (P.δ / P.β) v (I t) (S t)) (Icc a b) := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos
  have hSs_pos : 0 < P.δ / P.β := div_pos hδ hβ
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · intro t ht
    have hIc := (continuousOn_I_of_isSolution h).mono (show Icc a b ⊆ Ici 0 from
      fun u hu => ha.trans hu.1)
    have hSc := (continuousOn_S_of_isSolution h).mono (show Icc a b ⊆ Ici 0 from
      fun u hu => ha.trans hu.1)
    have hlogI : ContinuousOn (fun τ => x * Real.log (I τ / x)) (Icc a b) :=
      continuousOn_const.mul (continuousOn_log.comp (hIc.div_const x) fun τ hτ =>
        (div_pos (h.mem_domain_of_nonneg (ha.trans hτ.1)).1 hx).ne')
    have hlogS : ContinuousOn (fun τ => (P.δ / P.β) * Real.log (S τ / (P.δ / P.β))) (Icc a b) :=
      continuousOn_const.mul (continuousOn_log.comp (hSc.div_const (P.δ / P.β)) fun τ hτ =>
        (div_pos (h.mem_domain_of_nonneg (ha.trans hτ.1)).2.1 hSs_pos).ne')
    have hint_c : ContinuousOn (fun u => ∫ s in x..u, (v s - v x) / s) (Ioi 0) := by
      intro u hu
      have hg : ContinuousOn (fun s => (v s - v x) / s) (Ioi 0) :=
        (hv_cont.continuousOn.sub continuousOn_const).div continuousOn_id fun s hs => ne_of_gt hs
      have hsub : uIcc x u ⊆ Ioi 0 := fun s hs => lt_of_lt_of_le (lt_min hx hu) hs.1
      exact (intervalIntegral.integral_hasDerivAt_right (hg.mono hsub).intervalIntegrable
        (hg.stronglyMeasurableAtFilter isOpen_Ioi _ hu)
        (hg.continuousAt (Ioi_mem_nhds hu))).continuousAt.continuousWithinAt
    have hcomp : ContinuousOn (fun τ => 1 / P.β * ∫ s in x..I τ, (v s - v x) / s) (Icc a b) :=
      continuousOn_const.mul (hint_c.comp hIc fun τ hτ =>
        (h.mem_domain_of_nonneg (ha.trans hτ.1)).1)
    exact ((((hSc.sub hlogS).add hIc).sub hlogI).add hcomp) t ht
  · intro t ht
    have htm := interior_subset ht; have ht_nn := ha.trans htm.1
    have hdom := h.mem_domain_of_nonneg ht_nn
    have htopen : 0 < t := lt_of_le_of_lt ha (interior_Icc (a := a) (b := b) ▸ ht).1
    have hId := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
    have hSd := (h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
    rw [hv_eq t htm] at hSd
    exact (hasDerivAt_lyapunov hβ hδ hx hv_cont.continuousOn heq_x
      hdom.1 hdom.2.1 hId hSd).differentiableAt.differentiableWithinAt
  · intro t ht
    have htm := interior_subset ht; have ht_nn := ha.trans htm.1
    have hdom := h.mem_domain_of_nonneg ht_nn
    have htopen : 0 < t := lt_of_le_of_lt ha (interior_Icc (a := a) (b := b) ▸ ht).1
    have hId := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
    have hSd := (h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
    rw [hv_eq t htm] at hSd
    rw [(hasDerivAt_lyapunov hβ hδ hx hv_cont.continuousOn heq_x
      hdom.1 hdom.2.1 hId hSd).deriv]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hμ.le (sq_nonneg _))
      (mul_pos hSs_pos hdom.2.1).le)

/-- Uniform upper bound `preisach P.q P.vNat ν I t ≤ P.vNat + P.qMax`. -/
private lemma preisach_le_vNat_add_qMax {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (t : ℝ) : preisach P.q P.vNat ν I t ≤ P.vNat + P.qMax := by
  have hqM := params_qMax_pos P
  have hint_qr := integrableOn_q_mul_relay (P := P) (t := t) h.initialState
  have hvol : ∫ α in plane, P.q α * relay I α (ν α) t ≤ P.qMax := by
    calc ∫ α in plane, P.q α * relay I α (ν α) t
        ≤ ∫ α in plane, P.qMax := by
          refine setIntegral_mono_on hint_qr
            (integrableOn_const (lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top).ne
              (C := P.qMax)) measurableSet_plane fun α hα => ?_
          have h01 := relay_eq_zero_or_eq_one (I := I) (α := α) (t := t) (h.initialState.2 α hα).1
          have hle1 : relay I α (ν α) t ≤ 1 := by rcases h01 with h0 | h1 <;> linarith
          calc P.q α * relay I α (ν α) t ≤ P.q α * 1 :=
                mul_le_mul_of_nonneg_left hle1 (P.q_pos α hα).le
            _ = P.q α := mul_one _
            _ ≤ P.qMax := P.q_le α hα
      _ = (volume plane).toReal * P.qMax := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ 1 * P.qMax := mul_le_mul_of_nonneg_right
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top volume_plane_le_one) hqM.le
      _ = P.qMax := one_mul _
  unfold preisach; linarith

/-- Ascending equilibrium separation on half-cycle `k`. -/
private lemma half_period_asc_sep {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {m₀ amp : ℝ} (hm₀ : 0 < m₀)
    (hmin : ∀ k, m₀ ≤ I (c.τ (2 * k)))
    (hamp_asc : ∀ k, amp ≤ I (c.τ (2 * k + 1)) - I (c.τ (2 * k))) (k : ℕ) :
    ∃ xk ∈ Ioo (I (c.τ (2 * k))) (I (c.τ (2 * k + 1))),
      P.μ * (1 - P.δ / P.β) - P.β * (P.δ / P.β) * xk =
        (P.δ / P.β) * ascBranch P (fun α => relay I α (ν α) (c.τ (2 * k))) xk ∧
      amp / (1 + Real.sqrt ((P.β + P.qMax) / (P.β * m₀))) ≤ xk - I (c.τ (2 * k)) := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hqM := params_qMax_pos P
  set Ss := P.δ / P.β
  set ratio := Real.sqrt ((P.β + P.qMax) / (P.β * m₀))
  have hratio_pos : 0 < ratio := Real.sqrt_pos.mpr (by positivity)
  set t0 := c.τ (2 * k); set t1 := c.τ (2 * k + 1)
  have ht0_nn : 0 ≤ t0 := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have h01 : t0 < t1 := c.strictMono (by omega)
  set ν₀ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t0
  have hν₀_m : AEMeasurable ν₀ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t0
  have hν₀_01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  set v := ascBranch P ν₀
  have hv_cont : Continuous v := ascBranch_continuous P hν₀_m hν₀_01
  have hmono := strictMonoOn_I_asc h c k
  have hv_eq : ∀ t ∈ Icc t0 t1, preisach P.q P.vNat ν I t = v (I t) := by
    intro t ht; unfold preisach v ascBranch; congr 1
    refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
    rw [relay_of_monotoneOn hα.2.1 ht0_nn ht.1 (hmono.monotoneOn.mono (Icc_subset_Icc_right ht.2))]
  let f : ℝ → ℝ := fun x => P.β * Ss * x + Ss * v x - P.μ * (1 - Ss)
  have hf_cont : Continuous f :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul hv_cont)).sub continuous_const
  have hf_lo : f (I t0) < 0 := by
    have h1 := c.rhs_pos k; unfold rhsS at h1
    rw [c.S_eq (2 * k), hv_eq t0 ⟨le_rfl, h01.le⟩] at h1; dsimp [f]; linarith
  have hf_hi : 0 < f (I t1) := by
    have h1 := c.rhs_neg k; unfold rhsS at h1
    rw [c.S_eq (2 * k + 1), hv_eq t1 ⟨h01.le, le_rfl⟩] at h1; dsimp [f]; linarith
  have hI01 : I t0 ≤ I t1 := (hmono ⟨le_rfl, h01.le⟩ ⟨h01.le, le_rfl⟩ h01).le
  obtain ⟨xk, hxk, hfxk⟩ := intermediate_value_Icc hI01 hf_cont.continuousOn ⟨hf_lo.le, hf_hi.le⟩
  have hxk_open : xk ∈ Ioo (I t0) (I t1) :=
    ⟨lt_of_le_of_ne hxk.1 (fun he => by rw [← he] at hfxk; linarith),
     lt_of_le_of_ne hxk.2 (fun he => by rw [he] at hfxk; linarith)⟩
  have hxk_pos : 0 < xk := lt_of_lt_of_le (h.mem_domain_of_nonneg ht0_nn).1 hxk.1
  have heq_xk : P.μ * (1 - Ss) - P.β * Ss * xk = Ss * v xk := by dsimp [f] at hfxk; linarith
  have hV_le := lyapunov_antitoneOn_branch h ht0_nn hxk_pos hv_cont hv_eq heq_xk
    ⟨le_rfl, h01.le⟩ ⟨h01.le, le_rfl⟩ h01.le
  dsimp only [lyapunov] at hV_le
  rw [c.S_eq (2 * k), c.S_eq (2 * k + 1)] at hV_le
  have hS_cancel : (I t1 - xk * Real.log (I t1 / xk) - xk) +
      1 / P.β * ∫ u in xk..I t1, (v u - v xk) / u ≤
      (I t0 - xk * Real.log (I t0 / xk) - xk) +
        1 / P.β * ∫ u in xk..I t0, (v u - v xk) / u := by
    have hV' := hV_le
    linarith [hV']
  have hI1_le : I t1 ≤ 1 := by
    have hd := h.mem_domain_of_nonneg (ht0_nn.trans h01.le); linarith [hd.2.1, hd.2.2]
  have hint_nn : 0 ≤ ∫ u in xk..I t1, (v u - v xk) / u :=
    intervalIntegral.integral_nonneg hxk.2 fun u hu =>
      div_nonneg (sub_nonneg.mpr (ascBranch_mono_and_lip P hν₀_m hν₀_01 hu.1).1)
        (hxk_pos.le.trans hu.1)
  have hPhi_hi : (I t1 - xk) ^ 2 / 2 ≤
      (I t1 - xk * Real.log (I t1 / xk) - xk) + 1 / P.β * ∫ u in xk..I t1, (v u - v xk) / u := by
    have h1 := log_sub_div_ge_sq_right hxk_pos hxk.2 hI1_le
    have h2 : 0 ≤ 1 / P.β * ∫ u in xk..I t1, (v u - v xk) / u := mul_nonneg (by positivity) hint_nn
    linarith [h1, h2]
  have hPhi_lo := lyapunov_I_part_le hβ hqM hm₀ ((hmin k).trans hxk.1) (hmin k) hv_cont
    (fun a b hab => ascBranch_mono_and_lip P hν₀_m hν₀_01 hab)
  have hsq_le : (I t1 - xk) ^ 2 ≤ ratio ^ 2 * (xk - I t0) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have h1 : (I t1 - xk) ^ 2 / 2 ≤ ((P.β + P.qMax) / (2 * P.β * m₀)) * (I t0 - xk) ^ 2 := by
      linarith [hS_cancel, hPhi_hi, hPhi_lo]
    have h2 : (I t0 - xk) ^ 2 = (xk - I t0) ^ 2 := by ring
    have h3 : ((P.β + P.qMax) / (2 * P.β * m₀)) * (xk - I t0) ^ 2 =
        ((P.β + P.qMax) / (P.β * m₀) * (xk - I t0) ^ 2) / 2 := by ring
    linarith
  have hlin : I t1 - xk ≤ ratio * (xk - I t0) := by
    have h1 : (I t1 - xk) ^ 2 ≤ (ratio * (xk - I t0)) ^ 2 := by rw [mul_pow]; exact hsq_le
    nlinarith [sub_nonneg.mpr hxk.2, mul_nonneg hratio_pos.le (sub_nonneg.mpr hxk.1)]
  refine ⟨xk, hxk_open, heq_xk, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith [hamp_asc k]

/-- Descending equilibrium separation on half-cycle `k`. -/
private lemma half_period_desc_sep {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {m₀ amp : ℝ} (hm₀ : 0 < m₀)
    (hmin : ∀ k, m₀ ≤ I (c.τ (2 * k)))
    (hamp_desc : ∀ k, amp ≤ I (c.τ (2 * k + 1)) - I (c.τ (2 * k + 2))) (k : ℕ) :
    ∃ yk ∈ Ioo (I (c.τ (2 * k + 2))) (I (c.τ (2 * k + 1))),
      P.μ * (1 - P.δ / P.β) - P.β * (P.δ / P.β) * yk =
        (P.δ / P.β) * descBranch P (fun α => relay I α (ν α) (c.τ (2 * k + 1))) yk ∧
      amp / (1 + Real.sqrt ((P.β + P.qMax) / (P.β * m₀))) ≤ I (c.τ (2 * k + 1)) - yk := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hqM := params_qMax_pos P
  set Ss := P.δ / P.β
  set ratio := Real.sqrt ((P.β + P.qMax) / (P.β * m₀))
  have hratio_pos : 0 < ratio := Real.sqrt_pos.mpr (by positivity)
  set t1 := c.τ (2 * k + 1); set t2 := c.τ (2 * k + 2)
  have ht1_nn : 0 ≤ t1 := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have h12 : t1 < t2 := c.strictMono (by omega)
  set ν₁ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t1
  have hν₁_m : AEMeasurable ν₁ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t1
  have hν₁_01 : ∀ α ∈ plane, ν₁ α = 0 ∨ ν₁ α = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  set v := descBranch P ν₁
  have hv_cont : Continuous v := descBranch_continuous P hν₁_m hν₁_01
  have hanti := strictAntiOn_I_desc h c k
  have hv_eq : ∀ t ∈ Icc t1 t2, preisach P.q P.vNat ν I t = v (I t) := by
    intro t ht; unfold preisach v descBranch; congr 1
    refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
    rw [relay_of_antitoneOn hα.2.1 ht1_nn ht.1 (hanti.antitoneOn.mono (Icc_subset_Icc_right ht.2))]
  let f : ℝ → ℝ := fun x => P.β * Ss * x + Ss * v x - P.μ * (1 - Ss)
  have hf_cont : Continuous f :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul hv_cont)).sub continuous_const
  have hf_lo : f (I t2) < 0 := by
    have h1 := c.rhs_pos (k + 1)
    have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k2] at h1; unfold rhsS at h1
    rw [c.S_eq (2 * k + 2), hv_eq t2 ⟨h12.le, le_rfl⟩] at h1; dsimp [f]; linarith
  have hf_hi : 0 < f (I t1) := by
    have h1 := c.rhs_neg k; unfold rhsS at h1
    rw [c.S_eq (2 * k + 1), hv_eq t1 ⟨le_rfl, h12.le⟩] at h1; dsimp [f]; linarith
  have hI21 : I t2 ≤ I t1 := (hanti ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12).le
  obtain ⟨yk, hyk, hfyk⟩ := intermediate_value_Icc hI21 hf_cont.continuousOn ⟨hf_lo.le, hf_hi.le⟩
  have hyk_open : yk ∈ Ioo (I t2) (I t1) :=
    ⟨lt_of_le_of_ne hyk.1 (fun he => by rw [← he] at hfyk; linarith),
     lt_of_le_of_ne hyk.2 (fun he => by rw [he] at hfyk; linarith)⟩
  have hI2_ge : m₀ ≤ I t2 := by
    have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
    simpa [t2, h2k2] using hmin (k + 1)
  have hI2p : 0 < I t2 := hm₀.trans_le hI2_ge
  have hyk_pos : 0 < yk := hI2p.trans_le hyk.1
  have hyk_le1 : yk ≤ 1 := by
    have hd := h.mem_domain_of_nonneg ht1_nn; linarith [hd.2.1, hd.2.2, hyk.2]
  have heq_yk : P.μ * (1 - Ss) - P.β * Ss * yk = Ss * v yk := by dsimp [f] at hfyk; linarith
  have hV_le := lyapunov_antitoneOn_branch h ht1_nn hyk_pos hv_cont hv_eq heq_yk
    ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12.le
  dsimp only [lyapunov] at hV_le
  rw [c.S_eq (2 * k + 1), c.S_eq (2 * k + 2)] at hV_le
  have hS_cancel : (I t2 - yk * Real.log (I t2 / yk) - yk) +
      1 / P.β * ∫ u in yk..I t2, (v u - v yk) / u ≤
      (I t1 - yk * Real.log (I t1 / yk) - yk) +
        1 / P.β * ∫ u in yk..I t1, (v u - v yk) / u := by
    have hV' := hV_le
    linarith [hV']
  have hint_nn : 0 ≤ ∫ u in yk..I t2, (v u - v yk) / u := by
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    have heq : (fun u => -((v u - v yk) / u)) = fun u => (v yk - v u) / u := by ext u; ring
    rw [heq]
    exact intervalIntegral.integral_nonneg hyk.1 fun u hu =>
      div_nonneg (sub_nonneg.mpr (descBranch_mono_and_lip P hν₁_m hν₁_01 hu.2).1)
        (hI2p.le.trans hu.1)
  have hPhi_lo : (yk - I t2) ^ 2 / 2 ≤
      (I t2 - yk * Real.log (I t2 / yk) - yk) + 1 / P.β * ∫ u in yk..I t2, (v u - v yk) / u := by
    have h1 := log_sub_div_ge_sq_left hI2p hyk.1 hyk_le1
    have h2 : 0 ≤ 1 / P.β * ∫ u in yk..I t2, (v u - v yk) / u := mul_nonneg (by positivity) hint_nn
    linarith [h1, h2]
  have hPhi_hi := lyapunov_I_part_le hβ hqM hm₀ (hI2_ge.trans hyk.1)
    ((hI2_ge.trans hyk.1).trans hyk.2) hv_cont
    (fun a b hab => descBranch_mono_and_lip P hν₁_m hν₁_01 hab)
  have hsq_le : (yk - I t2) ^ 2 ≤ ratio ^ 2 * (I t1 - yk) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have h1 : (yk - I t2) ^ 2 / 2 ≤ ((P.β + P.qMax) / (2 * P.β * m₀)) * (I t1 - yk) ^ 2 := by
      linarith [hS_cancel, hPhi_hi, hPhi_lo]
    have h2 : ((P.β + P.qMax) / (2 * P.β * m₀)) * (I t1 - yk) ^ 2 =
        ((P.β + P.qMax) / (P.β * m₀) * (I t1 - yk) ^ 2) / 2 := by ring
    linarith
  have hlin : yk - I t2 ≤ ratio * (I t1 - yk) := by
    have h1 : (yk - I t2) ^ 2 ≤ (ratio * (I t1 - yk)) ^ 2 := by rw [mul_pow]; exact hsq_le
    nlinarith [sub_nonneg.mpr hyk.1, mul_nonneg hratio_pos.le (sub_nonneg.mpr hyk.2)]
  refine ⟨yk, hyk_open, heq_yk, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith [hamp_desc k]

/-- Zone 2 bound on an ascending half-cycle (`I ∈ [xk - r, xk + r]`). -/
private lemma half_period_asc_z2 {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {m₀ d₀ xk r tL tR : ℝ}
    (hm₀ : 0 < m₀) (hd₀ : 0 < d₀) (_hr_pos : 0 < r) (k : ℕ)
    (hmin : m₀ ≤ I (c.τ (2 * k)))
    (hxk_lo : d₀ ≤ xk - I (c.τ (2 * k))) (hxk_hi : d₀ ≤ I (c.τ (2 * k + 1)) - xk)
    (heq_xk : P.μ * (1 - P.δ / P.β) - P.β * (P.δ / P.β) * xk =
      (P.δ / P.β) * ascBranch P (fun α => relay I α (ν α) (c.τ (2 * k))) xk)
    (hr_sq : ((P.β + P.qMax) / (2 * P.β * m₀)) * r ^ 2 ≤ d₀ ^ 2 / 4)
    (htL : tL ∈ Icc (c.τ (2 * k)) (c.τ (2 * k + 1)))
    (htR : tR ∈ Icc (c.τ (2 * k)) (c.τ (2 * k + 1)))
    (htLR : tL ≤ tR) (hItL : I tL = xk - r) (hItR : I tR = xk + r) :
    let Ss := P.δ / P.β
    let cS := min (Ss / 2) (Real.sqrt (Ss * (d₀ ^ 2 / 4)))
    tR - tL ≤ 2 * r / (P.β * m₀ * cS) := by
  intro Ss cS
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hqM := params_qMax_pos P
  have hSs_pos : 0 < Ss := div_pos hδ hβ
  have hcS_pos : 0 < cS := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  set t0 := c.τ (2 * k); set t1 := c.τ (2 * k + 1)
  change d₀ ≤ xk - I t0 at hxk_lo; change d₀ ≤ I t1 - xk at hxk_hi; change m₀ ≤ I t0 at hmin
  have ht0_nn : 0 ≤ t0 := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have h01 : t0 < t1 := c.strictMono (by omega)
  set ν₀ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t0
  have hν₀_m : AEMeasurable ν₀ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t0
  have hν₀_01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  set v := ascBranch P ν₀
  have hv_cont : Continuous v := ascBranch_continuous P hν₀_m hν₀_01
  have hmono := strictMonoOn_I_asc h c k
  have hv_eq : ∀ t ∈ Icc t0 t1, preisach P.q P.vNat ν I t = v (I t) := by
    intro t ht; unfold preisach v ascBranch; congr 1
    refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
    rw [relay_of_monotoneOn hα.2.1 ht0_nn ht.1 (hmono.monotoneOn.mono (Icc_subset_Icc_right ht.2))]
  have hIc : ContinuousOn I (Icc t0 t1) :=
    (continuousOn_I_of_isSolution h).mono fun x hx => ht0_nn.trans hx.1
  have hxk_pos : 0 < xk := by linarith [hm₀, hmin, hxk_lo, hd₀]
  have hV_anti := lyapunov_antitoneOn_branch h ht0_nn hxk_pos hv_cont hv_eq heq_xk
  have hVt1 : d₀ ^ 2 / 2 ≤ lyapunov P.β xk Ss v (I t1) (S t1) - (Ss + xk) := by
    dsimp only [lyapunov]
    rw [c.S_eq (2 * k + 1), div_self hSs_pos.ne', Real.log_one, mul_zero, sub_zero]
    have hI1_le : I t1 ≤ 1 := by
      have hd := h.mem_domain_of_nonneg (ht0_nn.trans h01.le); linarith [hd.2.1, hd.2.2]
    have hint_nn : 0 ≤ ∫ u in xk..I t1, (v u - v xk) / u :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu =>
        div_nonneg (sub_nonneg.mpr (ascBranch_mono_and_lip P hν₀_m hν₀_01 hu.1).1)
          (hxk_pos.le.trans hu.1)
    have h1 := log_sub_div_ge_sq_right hxk_pos (by linarith) hI1_le
    have h2 : d₀ ^ 2 / 2 ≤ (I t1 - xk) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hd₀.le hxk_hi 2) (by norm_num)
    have h3 : 0 ≤ 1 / P.β * ∫ u in xk..I t1, (v u - v xk) / u := mul_nonneg (by positivity) hint_nn
    linarith [h1, h2, h3]
  set G : ℝ → ℝ := fun t => I t - P.β * m₀ * cS * t
  have hG_mono : MonotoneOn G (Icc tL tR) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc tL tR) ?_ ?_ ?_
    · exact (hIc.mono (Icc_subset_Icc htL.1 htR.2)).sub (continuousOn_const.mul continuousOn_id)
    · intro t ht
      have htm := interior_subset ht; have ht_nn := ht0_nn.trans (htL.1.trans htm.1)
      have htopen : 0 < t := lt_of_le_of_lt (ht0_nn.trans htL.1)
        (interior_Icc (a := tL) (b := tR) ▸ ht).1
      exact ((h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen) |>.sub
        ((hasDerivAt_id t).const_mul (P.β * m₀ * cS))).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm := interior_subset ht
      have ht01 : t ∈ Icc t0 t1 := ⟨htL.1.trans htm.1, htm.2.trans htR.2⟩
      have ht_nn := ht0_nn.trans ht01.1
      have htopen : 0 < t := lt_of_le_of_lt (ht0_nn.trans htL.1)
        (interior_Icc (a := tL) (b := tR) ▸ ht).1
      have hId := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
      have hGd : HasDerivAt G ((P.β * I t * S t - P.δ * I t) - P.β * m₀ * cS) t := by
        refine (hId.sub ((hasDerivAt_id t).const_mul (P.β * m₀ * cS))).congr_deriv ?_; ring
      rw [hGd.deriv]
      have hIt_ge : m₀ ≤ I t := hmin.trans (hmono.monotoneOn ⟨le_rfl, h01.le⟩ ht01 ht01.1)
      have hIt_lo : xk - r ≤ I t := by
        have h1 := hmono.monotoneOn htL ht01 htm.1; linarith [hItL]
      have hIt_hi : I t ≤ xk + r := by
        have h1 := hmono.monotoneOn ht01 htR htm.2; linarith [hItR]
      have hPhiI_ub : (I t - xk * Real.log (I t / xk) - xk) +
          1 / P.β * ∫ u in xk..I t, (v u - v xk) / u ≤ d₀ ^ 2 / 4 := by
        have h1 := lyapunov_I_part_le (x := xk) (y := I t) hβ hqM hm₀ (by linarith) hIt_ge hv_cont
          (fun a b hab => ascBranch_mono_and_lip P hν₀_m hν₀_01 hab)
        have hsq : (I t - xk) ^ 2 ≤ r ^ 2 := by nlinarith [hIt_lo, hIt_hi]
        calc (I t - xk * Real.log (I t / xk) - xk) +
              1 / P.β * ∫ u in xk..I t, (v u - v xk) / u
            ≤ ((P.β + P.qMax) / (2 * P.β * m₀)) * (I t - xk) ^ 2 := h1
          _ ≤ ((P.β + P.qMax) / (2 * P.β * m₀)) * r ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ ≤ d₀ ^ 2 / 4 := hr_sq
      have hVt_ge := hV_anti ht01 ⟨h01.le, le_rfl⟩ ht01.2
      have hVt_lb : d₀ ^ 2 / 2 ≤ lyapunov P.β xk Ss v (I t) (S t) - (Ss + xk) := by
        change lyapunov P.β xk Ss v (I t1) (S t1) ≤ lyapunov P.β xk Ss v (I t) (S t) at hVt_ge
        linarith [hVt1, hVt_ge]
      have hPhiS_lb : d₀ ^ 2 / 4 ≤ S t - Ss * Real.log (S t / Ss) - Ss := by
        dsimp only [lyapunov] at hVt_lb; linarith [hVt_lb, hPhiI_ub]
      have hS_abs := lyapunov_S_part_sep hSs_pos (h.mem_domain_of_nonneg ht_nn).2.1 hPhiS_lb
      have hSt_gt : Ss < S t := c.S_gt k t ⟨lt_of_le_of_lt htL.1
        (interior_Icc (a := tL) (b := tR) ▸ ht).1,
        lt_of_lt_of_le (interior_Icc (a := tL) (b := tR) ▸ ht).2 htR.2⟩
      rw [abs_of_pos (sub_pos.mpr hSt_gt)] at hS_abs
      have heq1 : P.β * I t * S t - P.δ * I t = P.β * I t * (S t - Ss) := by
        dsimp only [Ss]; field_simp [hβ.ne']
      rw [heq1]
      have h1 : P.β * m₀ * cS ≤ P.β * I t * (S t - Ss) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hIt_ge hβ.le) hS_abs hcS_pos.le
          (mul_pos hβ (hm₀.trans_le hIt_ge)).le
      linarith [h1]
  have hGle := hG_mono ⟨le_rfl, htLR⟩ ⟨htLR, le_rfl⟩ htLR
  dsimp only [G] at hGle; rw [hItL, hItR] at hGle
  rw [le_div_iff₀ (by positivity)]; linarith

/-- Ascending half-period upper bound from two-sided equilibrium separation. -/
private lemma half_period_asc_ub {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {m₀ d₀ xk : ℝ}
    (hm₀ : 0 < m₀) (hd₀ : 0 < d₀) (k : ℕ) (hmin : m₀ ≤ I (c.τ (2 * k)))
    (hxk_lo : d₀ ≤ xk - I (c.τ (2 * k))) (hxk_hi : d₀ ≤ I (c.τ (2 * k + 1)) - xk)
    (heq_xk : P.μ * (1 - P.δ / P.β) - P.β * (P.δ / P.β) * xk =
      (P.δ / P.β) * ascBranch P (fun α => relay I α (ν α) (c.τ (2 * k))) xk) :
    let Ss := P.δ / P.β
    let M_rhs := P.μ + P.β + P.vNat + P.qMax
    let r := min (d₀ / 2) (Real.sqrt (d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀)))))
    let cS := min (Ss / 2) (Real.sqrt (Ss * (d₀ ^ 2 / 4)))
    c.τ (2 * k + 1) - c.τ (2 * k) ≤
      (1 + M_rhs / (P.β * m₀)) / (Ss * P.β * r) +
        2 * r / (P.β * m₀ * cS) + 1 / (Ss * P.β * r) := by
  intro Ss M_rhs r cS
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos; have hqM := params_qMax_pos P
  have hvN := P.vNat_nonneg
  have hSs_pos : 0 < Ss := div_pos hδ hβ
  have hM_rhs_pos : 0 < M_rhs := by positivity
  have hr_pos : 0 < r := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hr_le_half : r ≤ d₀ / 2 := min_le_left _ _
  have hcS_pos : 0 < cS := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hr_sq : ((P.β + P.qMax) / (2 * P.β * m₀)) * r ^ 2 ≤ d₀ ^ 2 / 4 := by
    have hK_pos : 0 < (P.β + P.qMax) / (2 * P.β * m₀) := by positivity
    have h2 : r ^ 2 ≤ d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀))) := by
      calc r ^ 2 ≤ (Real.sqrt (d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀))))) ^ 2 :=
            pow_le_pow_left₀ hr_pos.le (min_le_right _ _) 2
        _ = d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀))) := Real.sq_sqrt (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hK_pos.le
    have heq : (P.β + P.qMax) / (2 * P.β * m₀) *
        (d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀)))) = d₀ ^ 2 / 4 := by
      field_simp [hK_pos.ne']
    linarith
  set t0 := c.τ (2 * k); set t1 := c.τ (2 * k + 1)
  change d₀ ≤ xk - I t0 at hxk_lo
  change d₀ ≤ I t1 - xk at hxk_hi
  change m₀ ≤ I t0 at hmin
  have ht0_nn : 0 ≤ t0 := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have h01 : t0 < t1 := c.strictMono (by omega)
  set ν₀ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t0
  have hν₀_m : AEMeasurable ν₀ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t0
  have hν₀_01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  set v := ascBranch P ν₀
  change P.μ * (1 - Ss) - P.β * Ss * xk = Ss * v xk at heq_xk
  have hv_cont : Continuous v := ascBranch_continuous P hν₀_m hν₀_01
  have hmono := strictMonoOn_I_asc h c k
  have hv_eq : ∀ t ∈ Icc t0 t1, preisach P.q P.vNat ν I t = v (I t) := by
    intro t ht; unfold preisach v ascBranch; congr 1
    refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
    rw [relay_of_monotoneOn hα.2.1 ht0_nn ht.1 (hmono.monotoneOn.mono (Icc_subset_Icc_right ht.2))]
  have hIc : ContinuousOn I (Icc t0 t1) :=
    (continuousOn_I_of_isSolution h).mono fun x hx => ht0_nn.trans hx.1
  have hSc : ContinuousOn S (Icc t0 t1) :=
    (continuousOn_S_of_isSolution h).mono fun x hx => ht0_nn.trans hx.1
  obtain ⟨tL, htL, hItL⟩ := intermediate_value_Icc h01.le hIc
    (show xk - r ∈ Icc (I t0) (I t1) from ⟨by linarith [hxk_lo, hr_le_half], by linarith [hxk_hi,
      hr_pos]⟩)
  obtain ⟨tR, htR, hItR⟩ := intermediate_value_Icc h01.le hIc
    (show xk + r ∈ Icc (I t0) (I t1) from ⟨by linarith [hxk_lo, hr_pos], by linarith [hxk_hi,
      hr_le_half]⟩)
  have htLR : tL ≤ tR := by
    by_contra hlt; push Not at hlt; have := hmono htR htL hlt; linarith
  -- Zone 1 (`[t0, tL]`): `d/dt (S + (M_rhs / (β * m₀)) * I) ≥ Ss * β * r`.
  have hz1 : tL - t0 ≤ (1 + M_rhs / (P.β * m₀)) / (Ss * P.β * r) := by
    set K := M_rhs / (P.β * m₀)
    set F : ℝ → ℝ := fun t => S t + K * I t - Ss * P.β * r * t
    have hF_mono : MonotoneOn F (Icc t0 tL) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t0 tL) ?_ ?_ ?_
      · exact ((hSc.mono (Icc_subset_Icc_right htL.2)).add
          (continuousOn_const.mul (hIc.mono (Icc_subset_Icc_right htL.2)))).sub
          (continuousOn_const.mul continuousOn_id)
      · intro t ht
        have htm := interior_subset ht; have ht_nn := ht0_nn.trans htm.1
        have htopen : 0 < t := lt_of_le_of_lt ht0_nn (interior_Icc (a := t0) (b := tL) ▸ ht).1
        have hId := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        have hSd := (h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        exact ((hSd.add (hId.const_mul K)).sub
          ((hasDerivAt_id t).const_mul (Ss * P.β * r))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm := interior_subset ht; have ht01 : t ∈ Icc t0 t1 := ⟨htm.1, htm.2.trans htL.2⟩
        have ht_nn := ht0_nn.trans htm.1
        have htopen : 0 < t := lt_of_le_of_lt ht0_nn (interior_Icc (a := t0) (b := tL) ▸ ht).1
        have hId := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        have hSd := (h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        have hFd : HasDerivAt F ((P.μ * (1 - S t) - P.β * I t * S t -
            preisach P.q P.vNat ν I t * S t) +
            K * (P.β * I t * S t - P.δ * I t) - Ss * P.β * r) t := by
          refine ((hSd.add (hId.const_mul K)).sub
            ((hasDerivAt_id t).const_mul (Ss * P.β * r))).congr_deriv ?_; ring
        rw [hFd.deriv, hv_eq t ht01]
        have hIt_le : I t ≤ xk - r := by
          have h1 := hmono.monotoneOn ht01 htL htm.2; linarith [hItL]
        have hIt_ge : m₀ ≤ I t := hmin.trans (hmono.monotoneOn ⟨le_rfl, h01.le⟩ ht01 htm.1)
        have hSt_ge : Ss ≤ S t := (c.S_gt k t ⟨(interior_Icc (a := t0) (b := tL) ▸ ht).1,
          lt_of_lt_of_le (interior_Icc (a := t0) (b := tL) ▸ ht).2 htL.2⟩).le
        have hv_le : v (I t) ≤ v xk := (ascBranch_mono_and_lip P hν₀_m hν₀_01 (by linarith)).1
        have hcoeff : P.μ + P.β * I t + v (I t) ≤ M_rhs := by
          have hI1 : I t ≤ 1 := by
            have hd := h.mem_domain_of_nonneg ht_nn; linarith [hd.2.1, hd.2.2]
          have hv1 : v (I t) ≤ P.vNat + P.qMax := by
            rw [← hv_eq t ht01]; exact preisach_le_vNat_add_qMax h t
          nlinarith [hβ, hI1, hv1]
        have hI'_lb : M_rhs * (S t - Ss) ≤ K * (P.β * I t * S t - P.δ * I t) := by
          have heq1 : P.β * I t * S t - P.δ * I t = P.β * I t * (S t - Ss) := by
            dsimp only [Ss]; field_simp [hβ.ne']
          rw [heq1]
          have h1 : P.β * m₀ * (S t - Ss) ≤ P.β * I t * (S t - Ss) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIt_ge hβ.le)
              (sub_nonneg.mpr hSt_ge)
          have h2 : K * (P.β * m₀ * (S t - Ss)) = M_rhs * (S t - Ss) := by
            dsimp only [K]; field_simp [hβ.ne', hm₀.ne']
          nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ K by positivity)]
        have hS'_lb : Ss * P.β * r - M_rhs * (S t - Ss) ≤
            P.μ * (1 - S t) - P.β * I t * S t - v (I t) * S t := by
          have heq2 : P.μ * (1 - S t) - P.β * I t * S t - v (I t) * S t =
              (P.μ * (1 - Ss) - P.β * Ss * I t - Ss * v (I t)) -
                (P.μ + P.β * I t + v (I t)) * (S t - Ss) := by ring
          rw [heq2]
          have hA : Ss * P.β * r ≤ P.β * Ss * (xk - I t) := by
            have h1 : Ss * P.β * r = P.β * Ss * r := by ring
            rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith [hIt_le]) (mul_pos hβ hSs_pos).le
          have hB : Ss * v (I t) ≤ Ss * v xk := mul_le_mul_of_nonneg_left hv_le hSs_pos.le
          have hC : (P.μ + P.β * I t + v (I t)) * (S t - Ss) ≤ M_rhs * (S t - Ss) :=
            mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hSt_ge)
          linarith [heq_xk, hA, hB, hC]
        linarith
    have hFle := hF_mono ⟨le_rfl, htL.1⟩ ⟨htL.1, le_rfl⟩ htL.1
    dsimp only [F] at hFle
    have hdom0 := h.mem_domain_of_nonneg ht0_nn
    have hdomL := h.mem_domain_of_nonneg (ht0_nn.trans htL.1)
    have hSdiff : S tL - S t0 ≤ 1 := by linarith [hdom0.2.1, hdomL.1, hdomL.2.2]
    have hIdiff : I tL - I t0 ≤ 1 := by linarith [hdom0.1, hdomL.2.1, hdomL.2.2]
    have hK_nn : 0 ≤ K := by positivity
    have hLHS : Ss * P.β * r * (tL - t0) ≤ (S tL - S t0) + K * (I tL - I t0) := by linarith [hFle]
    have hRHS : (S tL - S t0) + K * (I tL - I t0) ≤ 1 + K := by nlinarith [hSdiff, hIdiff, hK_nn]
    rw [le_div_iff₀ (by positivity)]
    have : (1 + M_rhs / (P.β * m₀)) = 1 + K := rfl
    linarith
  -- Zone 2 (`[tL, tR]`): Lyapunov gives `S t - Ss ≥ cS`, so `I' ≥ β * m₀ * cS`.
  have hz2 : tR - tL ≤ 2 * r / (P.β * m₀ * cS) :=
    half_period_asc_z2 h c hm₀ hd₀ hr_pos k hmin hxk_lo hxk_hi heq_xk hr_sq htL htR htLR hItL hItR
  -- Zone 3 (`[tR, t1]`): `S'(t) ≤ - Ss * β * r`.
  have hz3 : t1 - tR ≤ 1 / (Ss * P.β * r) := by
    set H : ℝ → ℝ := fun t => S t + Ss * P.β * r * t
    have hH_anti : AntitoneOn H (Icc tR t1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc tR t1) ?_ ?_ ?_
      · exact (hSc.mono (Icc_subset_Icc_left htR.1)).add (continuousOn_const.mul continuousOn_id)
      · intro t ht
        have htm := interior_subset ht; have ht_nn := ht0_nn.trans (htR.1.trans htm.1)
        have htopen : 0 < t := lt_of_le_of_lt (ht0_nn.trans htR.1)
          (interior_Icc (a := tR) (b := t1) ▸ ht).1
        exact ((h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen) |>.add
          ((hasDerivAt_id t).const_mul (Ss * P.β * r))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm := interior_subset ht; have ht01 : t ∈ Icc t0 t1 := ⟨htR.1.trans htm.1, htm.2⟩
        have ht_nn := ht0_nn.trans ht01.1
        have htopen : 0 < t := lt_of_le_of_lt (ht0_nn.trans htR.1)
          (interior_Icc (a := tR) (b := t1) ▸ ht).1
        have hSd := (h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        have hHd : HasDerivAt H ((P.μ * (1 - S t) - P.β * I t * S t -
            preisach P.q P.vNat ν I t * S t) + Ss * P.β * r) t := by
          refine (hSd.add ((hasDerivAt_id t).const_mul (Ss * P.β * r))).congr_deriv ?_; ring
        rw [hHd.deriv, hv_eq t ht01]
        have hIt_ge : xk + r ≤ I t := by
          have h1 := hmono.monotoneOn htR ht01 htm.1; linarith [hItR]
        have hSt_ge : Ss ≤ S t := (c.S_gt k t ⟨lt_of_le_of_lt htR.1
          (interior_Icc (a := tR) (b := t1) ▸ ht).1,
          (interior_Icc (a := tR) (b := t1) ▸ ht).2⟩).le
        have hv_ge : v xk ≤ v (I t) := (ascBranch_mono_and_lip P hν₀_m hν₀_01 (by linarith)).1
        have hv_nn : 0 ≤ v (I t) := by
          rw [← hv_eq t ht01]; unfold preisach
          have h1 : 0 ≤ ∫ α in plane, P.q α * relay I α (ν α) t :=
            setIntegral_nonneg measurableSet_plane fun α hα =>
              mul_nonneg (P.q_pos α hα).le (by
                rcases relay_eq_zero_or_eq_one (h.initialState.2 α hα).1 with h0 | h1 <;> linarith)
          linarith [P.vNat_nonneg]
        have heq2 : P.μ * (1 - S t) - P.β * I t * S t - v (I t) * S t =
            (P.μ * (1 - Ss) - P.β * Ss * I t - Ss * v (I t)) -
              (P.μ + P.β * I t + v (I t)) * (S t - Ss) := by ring
        rw [heq2]; have hdom := h.mem_domain_of_nonneg ht_nn
        have hA : Ss * P.β * r ≤ P.β * Ss * (I t - xk) := by
          have h1 : Ss * P.β * r = P.β * Ss * r := by ring
          rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith [hIt_ge]) (mul_pos hβ hSs_pos).le
        have hB : Ss * v xk ≤ Ss * v (I t) := mul_le_mul_of_nonneg_left hv_ge hSs_pos.le
        have hC : 0 ≤ (P.μ + P.β * I t + v (I t)) * (S t - Ss) :=
          mul_nonneg (by nlinarith [hμ, hβ, hdom.1, hv_nn]) (sub_nonneg.mpr hSt_ge)
        linarith [heq_xk, hA, hB, hC]
    have hHle := hH_anti ⟨le_rfl, htR.2⟩ ⟨htR.2, le_rfl⟩ htR.2
    dsimp only [H] at hHle
    have hdomR := h.mem_domain_of_nonneg (ht0_nn.trans htR.1)
    have hdom1 := h.mem_domain_of_nonneg (ht0_nn.trans h01.le)
    have hS_diff : S tR - S t1 ≤ 1 := by linarith only [hdom1.2.1, hdomR.1, hdomR.2.2]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hHle, hS_diff]
  linarith only [hz1, hz2, hz3]

/-- Zone 2 bound on a descending half-cycle (`I ∈ [yk - r, yk + r]`). -/
private lemma half_period_desc_z2 {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {m₀ d₀ yk r tR tL : ℝ}
    (hm₀ : 0 < m₀) (hd₀ : 0 < d₀) (_hr_pos : 0 < r) (k : ℕ)
    (hmin : m₀ ≤ I (c.τ (2 * k + 2)))
    (hyk_lo : d₀ ≤ yk - I (c.τ (2 * k + 2))) (hyk_hi : d₀ ≤ I (c.τ (2 * k + 1)) - yk)
    (heq_yk : P.μ * (1 - P.δ / P.β) - P.β * (P.δ / P.β) * yk =
      (P.δ / P.β) * descBranch P (fun α => relay I α (ν α) (c.τ (2 * k + 1))) yk)
    (hr_sq : ((P.β + P.qMax) / (2 * P.β * m₀)) * r ^ 2 ≤ d₀ ^ 2 / 4)
    (htR : tR ∈ Icc (c.τ (2 * k + 1)) (c.τ (2 * k + 2)))
    (htL : tL ∈ Icc (c.τ (2 * k + 1)) (c.τ (2 * k + 2)))
    (htRL : tR ≤ tL) (hItR : I tR = yk + r) (hItL : I tL = yk - r) :
    let Ss := P.δ / P.β
    let cS := min (Ss / 2) (Real.sqrt (Ss * (d₀ ^ 2 / 4)))
    tL - tR ≤ 2 * r / (P.β * m₀ * cS) := by
  intro Ss cS
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hqM := params_qMax_pos P
  have hSs_pos : 0 < Ss := div_pos hδ hβ
  have hcS_pos : 0 < cS := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  set t1 := c.τ (2 * k + 1); set t2 := c.τ (2 * k + 2)
  change d₀ ≤ yk - I t2 at hyk_lo; change d₀ ≤ I t1 - yk at hyk_hi; change m₀ ≤ I t2 at hmin
  have ht1_nn : 0 ≤ t1 := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have h12 : t1 < t2 := c.strictMono (by omega)
  set ν₁ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t1
  have hν₁_m : AEMeasurable ν₁ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t1
  have hν₁_01 : ∀ α ∈ plane, ν₁ α = 0 ∨ ν₁ α = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  set v := descBranch P ν₁
  have hv_cont : Continuous v := descBranch_continuous P hν₁_m hν₁_01
  have hanti := strictAntiOn_I_desc h c k
  have hv_eq : ∀ t ∈ Icc t1 t2, preisach P.q P.vNat ν I t = v (I t) := by
    intro t ht; unfold preisach v descBranch; congr 1
    refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
    rw [relay_of_antitoneOn hα.2.1 ht1_nn ht.1 (hanti.antitoneOn.mono (Icc_subset_Icc_right ht.2))]
  have hIc : ContinuousOn I (Icc t1 t2) :=
    (continuousOn_I_of_isSolution h).mono fun x hx => ht1_nn.trans hx.1
  have hyk_pos : 0 < yk := by linarith [hm₀, hmin, hyk_lo, hd₀]
  have hV_anti := lyapunov_antitoneOn_branch h ht1_nn hyk_pos hv_cont hv_eq heq_yk
  have hVt2 : d₀ ^ 2 / 2 ≤ lyapunov P.β yk Ss v (I t2) (S t2) - (Ss + yk) := by
    dsimp only [lyapunov]
    rw [c.S_eq (2 * k + 2), div_self hSs_pos.ne', Real.log_one, mul_zero, sub_zero]
    have hyk_le1 : yk ≤ 1 := by
      have hd := h.mem_domain_of_nonneg ht1_nn; linarith [hd.2.1, hd.2.2, hyk_hi, hd₀]
    have hI2p : 0 < I t2 := hm₀.trans_le hmin
    have hint_nn : 0 ≤ ∫ u in yk..I t2, (v u - v yk) / u := by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      have heq : (fun u => -((v u - v yk) / u)) = fun u => (v yk - v u) / u := by ext u; ring
      rw [heq]
      exact intervalIntegral.integral_nonneg (by linarith) fun u hu =>
        div_nonneg (sub_nonneg.mpr (descBranch_mono_and_lip P hν₁_m hν₁_01 hu.2).1)
          (hI2p.le.trans hu.1)
    have h1 := log_sub_div_ge_sq_left hI2p (by linarith) hyk_le1
    have h2 : d₀ ^ 2 / 2 ≤ (yk - I t2) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hd₀.le hyk_lo 2) (by norm_num)
    have h3 : 0 ≤ 1 / P.β * ∫ u in yk..I t2, (v u - v yk) / u := mul_nonneg (by positivity) hint_nn
    linarith [h1, h2, h3]
  set G : ℝ → ℝ := fun t => -I t - P.β * m₀ * cS * t
  have hG_mono : MonotoneOn G (Icc tR tL) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc tR tL) ?_ ?_ ?_
    · exact ((hIc.mono (Icc_subset_Icc htR.1 htL.2)).neg).sub
        (continuousOn_const.mul continuousOn_id)
    · intro t ht
      have htm := interior_subset ht; have ht_nn := ht1_nn.trans (htR.1.trans htm.1)
      have htopen : 0 < t := lt_of_le_of_lt (ht1_nn.trans htR.1)
        (interior_Icc (a := tR) (b := tL) ▸ ht).1
      exact (((h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen)).neg.sub
        ((hasDerivAt_id t).const_mul (P.β * m₀ * cS))).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm := interior_subset ht
      have ht12 : t ∈ Icc t1 t2 := ⟨htR.1.trans htm.1, htm.2.trans htL.2⟩
      have ht_nn := ht1_nn.trans ht12.1
      have htopen : 0 < t := lt_of_le_of_lt (ht1_nn.trans htR.1)
        (interior_Icc (a := tR) (b := tL) ▸ ht).1
      have hId := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
      have hGd : HasDerivAt G (-(P.β * I t * S t - P.δ * I t) - P.β * m₀ * cS) t := by
        refine (hId.neg.sub ((hasDerivAt_id t).const_mul (P.β * m₀ * cS))).congr_deriv ?_; ring
      rw [hGd.deriv]
      have hIt_ge : m₀ ≤ I t := hmin.trans (hanti.antitoneOn ht12 ⟨h12.le, le_rfl⟩ ht12.2)
      have hIt_lo : yk - r ≤ I t := by
        have h1 := hanti.antitoneOn ht12 htL htm.2; linarith [hItL]
      have hIt_hi : I t ≤ yk + r := by
        have h1 := hanti.antitoneOn htR ht12 htm.1; linarith [hItR]
      have hPhiI_ub : (I t - yk * Real.log (I t / yk) - yk) +
          1 / P.β * ∫ u in yk..I t, (v u - v yk) / u ≤ d₀ ^ 2 / 4 := by
        have h1 := lyapunov_I_part_le (x := yk) (y := I t) hβ hqM hm₀ (by linarith) hIt_ge hv_cont
          (fun a b hab => descBranch_mono_and_lip P hν₁_m hν₁_01 hab)
        have hsq : (I t - yk) ^ 2 ≤ r ^ 2 := by nlinarith [hIt_lo, hIt_hi]
        calc (I t - yk * Real.log (I t / yk) - yk) +
              1 / P.β * ∫ u in yk..I t, (v u - v yk) / u
            ≤ ((P.β + P.qMax) / (2 * P.β * m₀)) * (I t - yk) ^ 2 := h1
          _ ≤ ((P.β + P.qMax) / (2 * P.β * m₀)) * r ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ ≤ d₀ ^ 2 / 4 := hr_sq
      have hVt_ge := hV_anti ht12 ⟨h12.le, le_rfl⟩ ht12.2
      have hVt_lb : d₀ ^ 2 / 2 ≤ lyapunov P.β yk Ss v (I t) (S t) - (Ss + yk) := by
        change lyapunov P.β yk Ss v (I t2) (S t2) ≤ lyapunov P.β yk Ss v (I t) (S t) at hVt_ge
        linarith [hVt2, hVt_ge]
      have hPhiS_lb : d₀ ^ 2 / 4 ≤ S t - Ss * Real.log (S t / Ss) - Ss := by
        dsimp only [lyapunov] at hVt_lb; linarith [hVt_lb, hPhiI_ub]
      have hS_abs := lyapunov_S_part_sep hSs_pos (h.mem_domain_of_nonneg ht_nn).2.1 hPhiS_lb
      have hSt_lt : S t < Ss := c.S_lt k t ⟨lt_of_le_of_lt htR.1
        (interior_Icc (a := tR) (b := tL) ▸ ht).1,
        lt_of_lt_of_le (interior_Icc (a := tR) (b := tL) ▸ ht).2 htL.2⟩
      rw [abs_of_neg (sub_neg.mpr hSt_lt), neg_sub] at hS_abs
      have heq1 : -(P.β * I t * S t - P.δ * I t) = P.β * I t * (Ss - S t) := by
        dsimp only [Ss]; field_simp [hβ.ne']; ring
      rw [heq1]
      have h1 : P.β * m₀ * cS ≤ P.β * I t * (Ss - S t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hIt_ge hβ.le) hS_abs hcS_pos.le
          (mul_pos hβ (hm₀.trans_le hIt_ge)).le
      linarith [h1]
  have hGle := hG_mono ⟨le_rfl, htRL⟩ ⟨htRL, le_rfl⟩ htRL
  dsimp only [G] at hGle; rw [hItL, hItR] at hGle
  rw [le_div_iff₀ (by positivity)]; linarith

/-- Descending half-period upper bound from two-sided equilibrium separation. -/
private lemma half_period_desc_ub {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {m₀ d₀ yk : ℝ}
    (hm₀ : 0 < m₀) (hd₀ : 0 < d₀) (k : ℕ) (hmin : m₀ ≤ I (c.τ (2 * k + 2)))
    (hyk_lo : d₀ ≤ yk - I (c.τ (2 * k + 2))) (hyk_hi : d₀ ≤ I (c.τ (2 * k + 1)) - yk)
    (heq_yk : P.μ * (1 - P.δ / P.β) - P.β * (P.δ / P.β) * yk =
      (P.δ / P.β) * descBranch P (fun α => relay I α (ν α) (c.τ (2 * k + 1))) yk) :
    let Ss := P.δ / P.β
    let M_rhs := P.μ + P.β + P.vNat + P.qMax
    let r := min (d₀ / 2) (Real.sqrt (d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀)))))
    let cS := min (Ss / 2) (Real.sqrt (Ss * (d₀ ^ 2 / 4)))
    c.τ (2 * k + 2) - c.τ (2 * k + 1) ≤
      (1 + M_rhs / (P.β * m₀)) / (Ss * P.β * r) +
        2 * r / (P.β * m₀ * cS) + 1 / (Ss * P.β * r) := by
  intro Ss M_rhs r cS
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos; have hqM := params_qMax_pos P
  have hvN := P.vNat_nonneg
  have hSs_pos : 0 < Ss := div_pos hδ hβ
  have hM_rhs_pos : 0 < M_rhs := by positivity
  have hr_pos : 0 < r := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hr_le_half : r ≤ d₀ / 2 := min_le_left _ _
  have hcS_pos : 0 < cS := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hr_sq : ((P.β + P.qMax) / (2 * P.β * m₀)) * r ^ 2 ≤ d₀ ^ 2 / 4 := by
    have hK_pos : 0 < (P.β + P.qMax) / (2 * P.β * m₀) := by positivity
    have h2 : r ^ 2 ≤ d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀))) := by
      calc r ^ 2 ≤ (Real.sqrt (d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀))))) ^ 2 :=
            pow_le_pow_left₀ hr_pos.le (min_le_right _ _) 2
        _ = d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀))) := Real.sq_sqrt (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hK_pos.le
    have heq : (P.β + P.qMax) / (2 * P.β * m₀) *
        (d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀)))) = d₀ ^ 2 / 4 := by
      field_simp [hK_pos.ne']
    linarith
  set t1 := c.τ (2 * k + 1); set t2 := c.τ (2 * k + 2)
  change d₀ ≤ yk - I t2 at hyk_lo
  change d₀ ≤ I t1 - yk at hyk_hi
  change m₀ ≤ I t2 at hmin
  have ht1_nn : 0 ≤ t1 := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have h12 : t1 < t2 := c.strictMono (by omega)
  set ν₁ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t1
  have hν₁_m : AEMeasurable ν₁ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t1
  have hν₁_01 : ∀ α ∈ plane, ν₁ α = 0 ∨ ν₁ α = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  set v := descBranch P ν₁
  change P.μ * (1 - Ss) - P.β * Ss * yk = Ss * v yk at heq_yk
  have hv_cont : Continuous v := descBranch_continuous P hν₁_m hν₁_01
  have hanti := strictAntiOn_I_desc h c k
  have hv_eq : ∀ t ∈ Icc t1 t2, preisach P.q P.vNat ν I t = v (I t) := by
    intro t ht; unfold preisach v descBranch; congr 1
    refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
    rw [relay_of_antitoneOn hα.2.1 ht1_nn ht.1 (hanti.antitoneOn.mono (Icc_subset_Icc_right ht.2))]
  have hIc : ContinuousOn I (Icc t1 t2) :=
    (continuousOn_I_of_isSolution h).mono fun x hx => ht1_nn.trans hx.1
  have hSc : ContinuousOn S (Icc t1 t2) :=
    (continuousOn_S_of_isSolution h).mono fun x hx => ht1_nn.trans hx.1
  obtain ⟨tR, htR, hItR⟩ := intermediate_value_Icc' h12.le hIc
    (show yk + r ∈ Icc (I t2) (I t1) from ⟨by linarith [hyk_lo, hr_pos], by linarith [hyk_hi,
      hr_le_half]⟩)
  obtain ⟨tL, htL, hItL⟩ := intermediate_value_Icc' h12.le hIc
    (show yk - r ∈ Icc (I t2) (I t1) from ⟨by linarith [hyk_lo, hr_le_half], by linarith [hyk_hi,
      hr_pos]⟩)
  have htRL : tR ≤ tL := by
    by_contra hlt; push Not at hlt; have := hanti htL htR hlt; linarith
  -- Zone 1 (`[t1, tR]`): `d/dt (-S - (M_rhs / (β * m₀)) * I) ≥ Ss * β * r`.
  have hz1 : tR - t1 ≤ (1 + M_rhs / (P.β * m₀)) / (Ss * P.β * r) := by
    set K := M_rhs / (P.β * m₀)
    set F : ℝ → ℝ := fun t => -S t - K * I t - Ss * P.β * r * t
    have hF_mono : MonotoneOn F (Icc t1 tR) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t1 tR) ?_ ?_ ?_
      · exact (((hSc.mono (Icc_subset_Icc_right htR.2)).neg).sub
          (continuousOn_const.mul (hIc.mono (Icc_subset_Icc_right htR.2)))).sub
          (continuousOn_const.mul continuousOn_id)
      · intro t ht
        have htm := interior_subset ht; have ht_nn := ht1_nn.trans htm.1
        have htopen : 0 < t := lt_of_le_of_lt ht1_nn (interior_Icc (a := t1) (b := tR) ▸ ht).1
        have hId := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        have hSd := (h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        exact (((hSd.neg).sub (hId.const_mul K)).sub
          ((hasDerivAt_id t).const_mul (Ss * P.β * r))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm := interior_subset ht; have ht12 : t ∈ Icc t1 t2 := ⟨htm.1, htm.2.trans htR.2⟩
        have ht_nn := ht1_nn.trans htm.1
        have htopen : 0 < t := lt_of_le_of_lt ht1_nn (interior_Icc (a := t1) (b := tR) ▸ ht).1
        have hId := (h.hasDerivWithinAt_I t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        have hSd := (h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        have hFd : HasDerivAt F (-(P.μ * (1 - S t) - P.β * I t * S t -
            preisach P.q P.vNat ν I t * S t) -
            K * (P.β * I t * S t - P.δ * I t) - Ss * P.β * r) t := by
          refine (((hSd.neg).sub (hId.const_mul K)).sub
            ((hasDerivAt_id t).const_mul (Ss * P.β * r))).congr_deriv ?_; ring
        rw [hFd.deriv, hv_eq t ht12]
        have hIt_ge_yr : yk + r ≤ I t := by
          have h1 := hanti.antitoneOn ht12 htR htm.2; linarith [hItR]
        have hIt_ge : m₀ ≤ I t := hmin.trans (hanti.antitoneOn ht12 ⟨h12.le, le_rfl⟩ ht12.2)
        have hSt_le : S t ≤ Ss := (c.S_lt k t ⟨(interior_Icc (a := t1) (b := tR) ▸ ht).1,
          lt_of_lt_of_le (interior_Icc (a := t1) (b := tR) ▸ ht).2 htR.2⟩).le
        have hv_ge : v yk ≤ v (I t) := (descBranch_mono_and_lip P hν₁_m hν₁_01 (by linarith)).1
        have hcoeff : P.μ + P.β * I t + v (I t) ≤ M_rhs := by
          have hI1 : I t ≤ 1 := by
            have hd := h.mem_domain_of_nonneg ht_nn; linarith [hd.2.1, hd.2.2]
          have hv1 : v (I t) ≤ P.vNat + P.qMax := by
            rw [← hv_eq t ht12]; exact preisach_le_vNat_add_qMax h t
          nlinarith [hβ, hI1, hv1]
        have hI'_lb : M_rhs * (Ss - S t) ≤ -K * (P.β * I t * S t - P.δ * I t) := by
          have heq1 : -(P.β * I t * S t - P.δ * I t) = P.β * I t * (Ss - S t) := by
            dsimp only [Ss]; field_simp [hβ.ne']; ring
          have h1 : P.β * m₀ * (Ss - S t) ≤ P.β * I t * (Ss - S t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIt_ge hβ.le)
              (sub_nonneg.mpr hSt_le)
          have h2 : K * (P.β * m₀ * (Ss - S t)) = M_rhs * (Ss - S t) := by
            dsimp only [K]; field_simp [hβ.ne', hm₀.ne']
          have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K by positivity)
          have h4 : K * -(P.β * I t * S t - P.δ * I t) = -K * (P.β * I t * S t - P.δ * I t) := by
            ring
          have h5 : K * (P.β * I t * (Ss - S t)) = -K * (P.β * I t * S t - P.δ * I t) := by
            rw [← heq1, h4]
          linarith [h2, h3, h5]
        have hS'_lb : Ss * P.β * r - M_rhs * (Ss - S t) ≤
            -(P.μ * (1 - S t) - P.β * I t * S t - v (I t) * S t) := by
          have heq2 : P.μ * (1 - S t) - P.β * I t * S t - v (I t) * S t =
              (P.μ * (1 - Ss) - P.β * Ss * I t - Ss * v (I t)) +
                (P.μ + P.β * I t + v (I t)) * (Ss - S t) := by ring
          rw [heq2]
          have hA : Ss * P.β * r ≤ P.β * Ss * (I t - yk) := by
            have h1 : Ss * P.β * r = P.β * Ss * r := by ring
            rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith [hIt_ge_yr])
              (mul_pos hβ hSs_pos).le
          have hB : Ss * v yk ≤ Ss * v (I t) := mul_le_mul_of_nonneg_left hv_ge hSs_pos.le
          have hC : (P.μ + P.β * I t + v (I t)) * (Ss - S t) ≤ M_rhs * (Ss - S t) :=
            mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hSt_le)
          linarith [heq_yk, hA, hB, hC]
        linarith
    have hFle := hF_mono ⟨le_rfl, htR.1⟩ ⟨htR.1, le_rfl⟩ htR.1
    dsimp only [F] at hFle
    have hdom1 := h.mem_domain_of_nonneg ht1_nn
    have hdomR := h.mem_domain_of_nonneg (ht1_nn.trans htR.1)
    have hSdiff : S t1 - S tR ≤ 1 := by linarith [hdomR.2.1, hdom1.1, hdom1.2.2]
    have hIdiff : I t1 - I tR ≤ 1 := by linarith [hdomR.1, hdom1.2.1, hdom1.2.2]
    have hK_nn : 0 ≤ K := by positivity
    have hLHS : Ss * P.β * r * (tR - t1) ≤ (S t1 - S tR) + K * (I t1 - I tR) := by linarith [hFle]
    have hRHS : (S t1 - S tR) + K * (I t1 - I tR) ≤ 1 + K := by nlinarith [hSdiff, hIdiff, hK_nn]
    rw [le_div_iff₀ (by positivity)]
    have : (1 + M_rhs / (P.β * m₀)) = 1 + K := rfl
    linarith
  -- Zone 2 (`[tR, tL]`): Lyapunov gives `Ss - S t ≥ cS`, so `-I' ≥ β * m₀ * cS`.
  have hz2 : tL - tR ≤ 2 * r / (P.β * m₀ * cS) :=
    half_period_desc_z2 h c hm₀ hd₀ hr_pos k hmin hyk_lo hyk_hi heq_yk hr_sq htR htL htRL hItR hItL
  -- Zone 3 (`[tL, t2]`): `S'(t) ≥ Ss * β * r`.
  have hz3 : t2 - tL ≤ 1 / (Ss * P.β * r) := by
    set H : ℝ → ℝ := fun t => S t - Ss * P.β * r * t
    have hH_mono : MonotoneOn H (Icc tL t2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc tL t2) ?_ ?_ ?_
      · exact (hSc.mono (Icc_subset_Icc_left htL.1)).sub (continuousOn_const.mul continuousOn_id)
      · intro t ht
        have htm := interior_subset ht; have ht_nn := ht1_nn.trans (htL.1.trans htm.1)
        have htopen : 0 < t := lt_of_le_of_lt (ht1_nn.trans htL.1)
          (interior_Icc (a := tL) (b := t2) ▸ ht).1
        exact ((h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen) |>.sub
          ((hasDerivAt_id t).const_mul (Ss * P.β * r))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm := interior_subset ht; have ht12 : t ∈ Icc t1 t2 := ⟨htL.1.trans htm.1, htm.2⟩
        have ht_nn := ht1_nn.trans ht12.1
        have htopen : 0 < t := lt_of_le_of_lt (ht1_nn.trans htL.1)
          (interior_Icc (a := tL) (b := t2) ▸ ht).1
        have hSd := (h.hasDerivWithinAt_S t ht_nn).hasDerivAt (Ici_mem_nhds htopen)
        have hHd : HasDerivAt H ((P.μ * (1 - S t) - P.β * I t * S t -
            preisach P.q P.vNat ν I t * S t) - Ss * P.β * r) t := by
          refine (hSd.sub ((hasDerivAt_id t).const_mul (Ss * P.β * r))).congr_deriv ?_; ring
        rw [hHd.deriv, hv_eq t ht12]
        have hIt_le : I t ≤ yk - r := by
          have h1 := hanti.antitoneOn htL ht12 htm.1; linarith [hItL]
        have hSt_le : S t ≤ Ss := (c.S_lt k t ⟨lt_of_le_of_lt htL.1
          (interior_Icc (a := tL) (b := t2) ▸ ht).1,
          (interior_Icc (a := tL) (b := t2) ▸ ht).2⟩).le
        have hv_le : v (I t) ≤ v yk := (descBranch_mono_and_lip P hν₁_m hν₁_01 (by linarith)).1
        have hv_nn : 0 ≤ v (I t) := by
          rw [← hv_eq t ht12]; unfold preisach
          have h1 : 0 ≤ ∫ α in plane, P.q α * relay I α (ν α) t :=
            setIntegral_nonneg measurableSet_plane fun α hα =>
              mul_nonneg (P.q_pos α hα).le (by
                rcases relay_eq_zero_or_eq_one (h.initialState.2 α hα).1 with h0 | h1 <;> linarith)
          linarith [P.vNat_nonneg]
        have heq2 : P.μ * (1 - S t) - P.β * I t * S t - v (I t) * S t =
            (P.μ * (1 - Ss) - P.β * Ss * I t - Ss * v (I t)) +
              (P.μ + P.β * I t + v (I t)) * (Ss - S t) := by ring
        rw [heq2]; have hdom := h.mem_domain_of_nonneg ht_nn
        have hA : Ss * P.β * r ≤ P.β * Ss * (yk - I t) := by
          have h1 : Ss * P.β * r = P.β * Ss * r := by ring
          rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith [hIt_le]) (mul_pos hβ hSs_pos).le
        have hB : Ss * v (I t) ≤ Ss * v yk := mul_le_mul_of_nonneg_left hv_le hSs_pos.le
        have hC : 0 ≤ (P.μ + P.β * I t + v (I t)) * (Ss - S t) :=
          mul_nonneg (by nlinarith [hμ, hβ, hdom.1, hv_nn]) (sub_nonneg.mpr hSt_le)
        linarith [heq_yk, hA, hB, hC]
    have hHle := hH_mono ⟨le_rfl, htL.2⟩ ⟨htL.2, le_rfl⟩ htL.2
    dsimp only [H] at hHle
    have hdomL := h.mem_domain_of_nonneg (ht1_nn.trans htL.1)
    have hdom2 := h.mem_domain_of_nonneg (ht1_nn.trans h12.le)
    have hS_diff : S t2 - S tL ≤ 1 := by linarith only [hdomL.2.1, hdom2.1, hdom2.2]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hHle, hS_diff]
  linarith only [hz1, hz2, hz3]

/-- Uniform lower and upper bounds on half-periods when the oscillation amplitude $M_k - m_k$
and minima $m_k$ are bounded away from $0$. -/
private lemma half_period_bounds {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {m₀ amp : ℝ} (hm₀ : 0 < m₀) (hamp : 0 < amp)
    (hmin : ∀ k, m₀ ≤ I (c.τ (2 * k)))
    (hamp_asc : ∀ k, amp ≤ I (c.τ (2 * k + 1)) - I (c.τ (2 * k)))
    (hamp_desc : ∀ k, amp ≤ I (c.τ (2 * k + 1)) - I (c.τ (2 * k + 2))) :
    ∃ cT > 0, ∃ CT > 0, ∀ k : ℕ,
      cT ≤ c.τ (2 * k + 1) - c.τ (2 * k) ∧ c.τ (2 * k + 1) - c.τ (2 * k) ≤ CT ∧
      cT ≤ c.τ (2 * k + 2) - c.τ (2 * k + 1) ∧ c.τ (2 * k + 2) - c.τ (2 * k + 1) ≤ CT := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos; have hqM := params_qMax_pos P
  set Ss := P.δ / P.β
  have hSs_pos : 0 < Ss := div_pos hδ hβ
  set cT := amp / (P.β + P.δ)
  have hcT_pos : 0 < cT := by positivity
  set ratio := Real.sqrt ((P.β + P.qMax) / (P.β * m₀))
  have hratio_pos : 0 < ratio := Real.sqrt_pos.mpr (by positivity)
  set d₀ := (P.β / (P.β + P.qMax)) * (amp / (1 + ratio))
  have hd₀_pos : 0 < d₀ := by positivity
  set M_rhs := P.μ + P.β + P.vNat + P.qMax
  set r := min (d₀ / 2) (Real.sqrt (d₀ ^ 2 / (4 * ((P.β + P.qMax) / (2 * P.β * m₀)))))
  set cS := min (Ss / 2) (Real.sqrt (Ss * (d₀ ^ 2 / 4)))
  set CT := (1 + M_rhs / (P.β * m₀)) / (Ss * P.β * r) +
    2 * r / (P.β * m₀ * cS) + 1 / (Ss * P.β * r)
  have hr_pos : 0 < r := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hcS_pos : 0 < cS := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hM_rhs_pos : 0 < M_rhs := by have := P.vNat_nonneg; positivity
  have hCT_pos : 0 < CT := by positivity
  have hlo_half : ∀ a b, 0 ≤ a → a ≤ b → amp ≤ |I b - I a| → cT ≤ b - a := by
    intro a b ha hab hdiff
    have hI'_le : ∀ t, 0 ≤ t → |P.β * I t * S t - P.δ * I t| ≤ P.β + P.δ := fun t ht => by
      have hdom := h.mem_domain_of_nonneg ht
      have hI1 : I t ≤ 1 := by linarith [hdom.2.1, hdom.2.2]
      have hS1 : S t ≤ 1 := by linarith [hdom.1, hdom.2.2]
      calc |P.β * I t * S t - P.δ * I t|
          ≤ |P.β * I t * S t| + |P.δ * I t| := abs_sub _ _
        _ = P.β * I t * S t + P.δ * I t := by
            rw [abs_of_pos (mul_pos (mul_pos hβ hdom.1) hdom.2.1), abs_of_pos (mul_pos hδ hdom.1)]
        _ ≤ P.β * 1 * 1 + P.δ * 1 := by
            have h1 : P.β * I t * S t ≤ P.β * 1 * 1 := by
              have hIS : I t * S t ≤ 1 := by nlinarith [hdom.1, hdom.2.1, hI1, hS1]
              nlinarith [hβ, hIS]
            have h2 : P.δ * I t ≤ P.δ * 1 := by nlinarith [hδ, hI1]
            linarith
        _ = P.β + P.δ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := I) (s := Icc a b)
      (fun t ht => (h.hasDerivWithinAt_I t (ha.trans ht.1)).mono fun x hx => ha.trans hx.1)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hI'_le t (ha.trans ht.1))
      (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt
    rw [div_le_iff₀ (add_pos hβ hδ)]; linarith
  have hd₀_le_amp : d₀ ≤ amp / (1 + ratio) := by
    have h1 : P.β / (P.β + P.qMax) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc d₀ = (P.β / (P.β + P.qMax)) * (amp / (1 + ratio)) := rfl
      _ ≤ 1 * (amp / (1 + ratio)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = amp / (1 + ratio) := one_mul _
  refine ⟨cT, hcT_pos, CT, hCT_pos, fun k => ?_⟩
  have ht0_nn : 0 ≤ c.τ (2 * k) := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have ht1_nn : 0 ≤ c.τ (2 * k + 1) := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
  have h01 : c.τ (2 * k) < c.τ (2 * k + 1) := c.strictMono (by omega)
  have h12 : c.τ (2 * k + 1) < c.τ (2 * k + 2) := c.strictMono (by omega)
  obtain ⟨xk, hxk_open, heq_xk, hxk_lo⟩ := half_period_asc_sep h c hm₀ hmin hamp_asc k
  obtain ⟨yk, hyk_open, heq_yk, hyk_hi⟩ := half_period_desc_sep h c hm₀ hmin hamp_desc k
  obtain ⟨xk1, hxk1_open, heq_xk1, hxk1_lo⟩ := half_period_asc_sep h c hm₀ hmin hamp_asc (k + 1)
  have hxk_hi : d₀ ≤ I (c.τ (2 * k + 1)) - xk := by
    set t0 := c.τ (2 * k); set t1 := c.τ (2 * k + 1)
    set ν₀ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t0
    set ν₁ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t1
    have hν₀_m : AEMeasurable ν₀ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t0
    have hν₀_01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1 :=
      fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
    have hν₁_m : AEMeasurable ν₁ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t1
    have hν₁_01 : ∀ α ∈ plane, ν₁ α = 0 ∨ ν₁ α = 1 :=
      fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
    have hmono := strictMonoOn_I_asc h c k
    have hv_match : ascBranch P ν₀ (I t1) = descBranch P ν₁ (I t1) := by
      have h1 : preisach P.q P.vNat ν I t1 = ascBranch P ν₀ (I t1) := by
        unfold preisach ascBranch; congr 1
        refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
        rw [relay_of_monotoneOn hα.2.1 ht0_nn h01.le hmono.monotoneOn]
      have h2 : preisach P.q P.vNat ν I t1 = descBranch P ν₁ (I t1) := by
        unfold preisach descBranch; congr 1
        refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
        rw [relay_of_antitoneOn hα.2.1 ht1_nn le_rfl (fun _ hx _ hy _ => by
          rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1])]
      linarith
    have hdesc_mono := (descBranch_mono_and_lip P hν₁_m hν₁_01 hyk_open.2.le).1
    have hasc_lip := (ascBranch_mono_and_lip P hν₀_m hν₀_01 hxk_open.2.le).2
    have h3 : P.β * xk + ascBranch P ν₀ xk = P.β * yk + descBranch P ν₁ yk :=
      mul_left_cancel₀ hSs_pos.ne' (by linarith [heq_xk, heq_yk])
    have h2 : P.β * (I t1 - yk) ≤ (P.β + P.qMax) * (I t1 - xk) := by
      linarith [hv_match, hdesc_mono, hasc_lip, h3]
    calc d₀ = (P.β / (P.β + P.qMax)) * (amp / (1 + ratio)) := rfl
      _ ≤ (P.β / (P.β + P.qMax)) * (I t1 - yk) := mul_le_mul_of_nonneg_left hyk_hi (by positivity)
      _ = (P.β * (I t1 - yk)) / (P.β + P.qMax) := by ring
      _ ≤ ((P.β + P.qMax) * (I t1 - xk)) / (P.β + P.qMax) :=
          div_le_div_of_nonneg_right h2 (by positivity)
      _ = I t1 - xk := by field_simp [(add_pos hβ hqM).ne']
  have hyk_lo : d₀ ≤ yk - I (c.τ (2 * k + 2)) := by
    set t1 := c.τ (2 * k + 1); set t2 := c.τ (2 * k + 2)
    have ht2_nn : 0 ≤ t2 := ht1_nn.trans h12.le
    have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k2] at hxk1_open heq_xk1 hxk1_lo
    set ν₁ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t1
    set ν₂ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t2
    have hν₁_m : AEMeasurable ν₁ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t1
    have hν₁_01 : ∀ α ∈ plane, ν₁ α = 0 ∨ ν₁ α = 1 :=
      fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
    have hν₂_m : AEMeasurable ν₂ (volume.restrict plane) := aemeasurable_relay h.initialState.1 t2
    have hν₂_01 : ∀ α ∈ plane, ν₂ α = 0 ∨ ν₂ α = 1 :=
      fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
    have hanti := strictAntiOn_I_desc h c k
    have hv_match : descBranch P ν₁ (I t2) = ascBranch P ν₂ (I t2) := by
      have h1 : preisach P.q P.vNat ν I t2 = descBranch P ν₁ (I t2) := by
        unfold preisach descBranch; congr 1
        refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
        rw [relay_of_antitoneOn hα.2.1 ht1_nn h12.le hanti.antitoneOn]
      have h2 : preisach P.q P.vNat ν I t2 = ascBranch P ν₂ (I t2) := by
        unfold preisach ascBranch; congr 1
        refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
        rw [relay_of_monotoneOn hα.2.1 ht2_nn le_rfl (fun _ hx _ hy _ => by
          rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1])]
      linarith
    have hasc_mono := (ascBranch_mono_and_lip P hν₂_m hν₂_01 hxk1_open.1.le).1
    have hdesc_lip := (descBranch_mono_and_lip P hν₁_m hν₁_01 hyk_open.1.le).2
    have h3 : P.β * yk + descBranch P ν₁ yk = P.β * xk1 + ascBranch P ν₂ xk1 :=
      mul_left_cancel₀ hSs_pos.ne' (by linarith [heq_yk, heq_xk1])
    have h2 : P.β * (xk1 - I t2) ≤ (P.β + P.qMax) * (yk - I t2) := by
      linarith [hv_match, hasc_mono, hdesc_lip, h3]
    calc d₀ = (P.β / (P.β + P.qMax)) * (amp / (1 + ratio)) := rfl
      _ ≤ (P.β / (P.β + P.qMax)) * (xk1 - I t2) := mul_le_mul_of_nonneg_left hxk1_lo (by positivity)
      _ = (P.β * (xk1 - I t2)) / (P.β + P.qMax) := by ring
      _ ≤ ((P.β + P.qMax) * (yk - I t2)) / (P.β + P.qMax) :=
          div_le_div_of_nonneg_right h2 (by positivity)
      _ = yk - I t2 := by field_simp [(add_pos hβ hqM).ne']
  have hmin2 : m₀ ≤ I (c.τ (2 * k + 2)) := by
    have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
    exact h2k2 ▸ hmin (k + 1)
  refine ⟨hlo_half _ _ ht0_nn h01.le
      (by rw [abs_of_nonneg (by linarith [hamp_asc k])]; exact hamp_asc k),
    half_period_asc_ub h c hm₀ hd₀_pos k (hmin k) (hd₀_le_amp.trans hxk_lo) hxk_hi heq_xk,
    hlo_half _ _ ht1_nn h12.le
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hamp_desc k])]; exact hamp_desc k),
    half_period_desc_ub h c hm₀ hd₀_pos k hmin2 hyk_lo (hd₀_le_amp.trans hyk_hi) heq_yk⟩

/-- Uniqueness of solutions to the autonomous branch SIR ODE on `[a, b]` by Grönwall's inequality
for the squared Euclidean distance. -/
private lemma branch_ode_unique {P : Params} {v I₁ S₁ I₂ S₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hv_lip : ∀ x y, |v x - v y| ≤ P.qMax * |x - y|)
    (hv_bd : ∀ x, 0 ≤ v x ∧ v x ≤ P.vNat + P.qMax)
    (h1_c : ContinuousOn I₁ (Icc a b) ∧ ContinuousOn S₁ (Icc a b))
    (h2_c : ContinuousOn I₂ (Icc a b) ∧ ContinuousOn S₂ (Icc a b))
    (h1_bd : ∀ t ∈ Icc a b, 0 ≤ I₁ t ∧ I₁ t ≤ 1 ∧ 0 ≤ S₁ t ∧ S₁ t ≤ 1)
    (h2_bd : ∀ t ∈ Icc a b, 0 ≤ I₂ t ∧ I₂ t ≤ 1 ∧ 0 ≤ S₂ t ∧ S₂ t ≤ 1)
    (h1_d : ∀ t ∈ Ioo a b,
      HasDerivAt I₁ (P.β * I₁ t * S₁ t - P.δ * I₁ t) t ∧
      HasDerivAt S₁ (-(P.β * I₁ t * S₁ t) - v (I₁ t) * S₁ t - P.μ * S₁ t + P.μ) t)
    (h2_d : ∀ t ∈ Ioo a b,
      HasDerivAt I₂ (P.β * I₂ t * S₂ t - P.δ * I₂ t) t ∧
      HasDerivAt S₂ (-(P.β * I₂ t * S₂ t) - v (I₂ t) * S₂ t - P.μ * S₂ t + P.μ) t)
    (hinit : I₁ a = I₂ a ∧ S₁ a = S₂ a) :
    ∀ t ∈ Icc a b, I₁ t = I₂ t ∧ S₁ t = S₂ t := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos; have hqM := params_qMax_pos P
  have hvN := P.vNat_nonneg
  set L : ℝ := 2 * (P.β + P.δ + P.μ + P.vNat + 2 * P.qMax)
  set C : ℝ := 4 * L
  set E : ℝ → ℝ := fun t => (I₁ t - I₂ t) ^ 2 + (S₁ t - S₂ t) ^ 2
  set F : ℝ → ℝ := fun t => Real.exp (-C * t) * E t
  have hF_anti : AntitoneOn F (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((h1_c.1.sub h2_c.1).pow 2).add ((h1_c.2.sub h2_c.2).pow 2))
    · intro t ht
      have hto : t ∈ Ioo a b := interior_Icc (a := a) (b := b) ▸ ht
      have he : HasDerivAt (fun s => Real.exp (-C * s)) (-C * Real.exp (-C * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-C)).exp
      have hE : DifferentiableAt ℝ E t :=
        ((((h1_d t hto).1.sub (h2_d t hto).1).pow 2).add
          (((h1_d t hto).2.sub (h2_d t hto).2).pow 2)).differentiableAt
      exact (he.differentiableAt.mul hE).differentiableWithinAt
    · intro t ht
      have hto : t ∈ Ioo a b := interior_Icc (a := a) (b := b) ▸ ht
      have htm : t ∈ Icc a b := Ioo_subset_Icc_self hto
      have hd1 := h1_d t hto; have hd2 := h2_d t hto
      have hb1 := h1_bd t htm; have hb2 := h2_bd t htm
      set dI := I₁ t - I₂ t; set dS := S₁ t - S₂ t
      set dI' := (P.β * I₁ t * S₁ t - P.δ * I₁ t) - (P.β * I₂ t * S₂ t - P.δ * I₂ t)
      set dS' := (-(P.β * I₁ t * S₁ t) - v (I₁ t) * S₁ t - P.μ * S₁ t + P.μ) -
        (-(P.β * I₂ t * S₂ t) - v (I₂ t) * S₂ t - P.μ * S₂ t + P.μ)
      have hEd : HasDerivAt E (2 * dI * dI' + 2 * dS * dS') t := by
        have h1 := ((hd1.1.sub hd2.1).pow 2).add ((hd1.2.sub hd2.2).pow 2)
        refine h1.congr_deriv ?_; dsimp only [Pi.sub_apply]; push_cast; ring
      have he : HasDerivAt (fun s => Real.exp (-C * s)) (-C * Real.exp (-C * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-C)).exp
      have hFd : HasDerivAt F
          (Real.exp (-C * t) * (2 * dI * dI' + 2 * dS * dS' - C * E t)) t := by
        refine (he.mul hEd).congr_deriv ?_; ring
      rw [hFd.deriv]
      have hIS : |I₁ t * S₁ t - I₂ t * S₂ t| ≤ |dI| + |dS| := by
        have heq : I₁ t * S₁ t - I₂ t * S₂ t = dI * S₁ t + I₂ t * dS := by ring
        rw [heq]
        calc |dI * S₁ t + I₂ t * dS| ≤ |dI * S₁ t| + |I₂ t * dS| := abs_add_le _ _
          _ = |dI| * S₁ t + I₂ t * |dS| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hb1.2.2.1, abs_of_nonneg hb2.1]
          _ ≤ |dI| * 1 + 1 * |dS| := by
              nlinarith [abs_nonneg dI, abs_nonneg dS, hb1.2.2.2, hb2.2.1]
          _ = |dI| + |dS| := by ring
      have hdI'_le : |dI'| ≤ L * (|dI| + |dS|) := by
        have heq : dI' = P.β * (I₁ t * S₁ t - I₂ t * S₂ t) - P.δ * dI := by dsimp [dI', dI]; ring
        rw [heq]
        calc |P.β * (I₁ t * S₁ t - I₂ t * S₂ t) - P.δ * dI|
            ≤ |P.β * (I₁ t * S₁ t - I₂ t * S₂ t)| + |P.δ * dI| := abs_sub _ _
          _ = P.β * |I₁ t * S₁ t - I₂ t * S₂ t| + P.δ * |dI| := by
              rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hδ]
          _ ≤ P.β * (|dI| + |dS|) + P.δ * |dI| := by nlinarith [hIS, hβ]
          _ ≤ L * (|dI| + |dS|) := by
              dsimp [L]; nlinarith [abs_nonneg dI, abs_nonneg dS, hβ, hδ, hμ, hvN, hqM]
      have hdS'_le : |dS'| ≤ L * (|dI| + |dS|) := by
        have hv1 := hv_bd (I₁ t)
        have hvlip : |v (I₁ t) - v (I₂ t)| ≤ P.qMax * |dI| := hv_lip (I₁ t) (I₂ t)
        have heq : dS' = -P.β * (I₁ t * S₁ t - I₂ t * S₂ t) -
            (v (I₁ t) * dS + (v (I₁ t) - v (I₂ t)) * S₂ t) - P.μ * dS := by
          dsimp [dS', dS]; ring
        rw [heq]
        have h1 : |v (I₁ t) * dS + (v (I₁ t) - v (I₂ t)) * S₂ t| ≤
            (P.vNat + P.qMax) * |dS| + P.qMax * |dI| := by
          calc |v (I₁ t) * dS + (v (I₁ t) - v (I₂ t)) * S₂ t|
              ≤ |v (I₁ t) * dS| + |(v (I₁ t) - v (I₂ t)) * S₂ t| := abs_add_le _ _
            _ = v (I₁ t) * |dS| + |v (I₁ t) - v (I₂ t)| * S₂ t := by
                rw [abs_mul, abs_mul, abs_of_nonneg hv1.1, abs_of_nonneg hb2.2.2.1]
            _ ≤ (P.vNat + P.qMax) * |dS| + (P.qMax * |dI|) * 1 := by
                have ha := mul_le_mul_of_nonneg_right hv1.2 (abs_nonneg dS)
                have hb := mul_le_mul hvlip hb2.2.2.2 hb2.2.2.1 (mul_nonneg hqM.le (abs_nonneg dI))
                linarith [ha, hb]
            _ = (P.vNat + P.qMax) * |dS| + P.qMax * |dI| := by ring
        calc |-P.β * (I₁ t * S₁ t - I₂ t * S₂ t) -
              (v (I₁ t) * dS + (v (I₁ t) - v (I₂ t)) * S₂ t) - P.μ * dS|
            ≤ |-P.β * (I₁ t * S₁ t - I₂ t * S₂ t)| +
              |v (I₁ t) * dS + (v (I₁ t) - v (I₂ t)) * S₂ t| + |P.μ * dS| := by
                calc _ ≤ |-P.β * (I₁ t * S₁ t - I₂ t * S₂ t) -
                      (v (I₁ t) * dS + (v (I₁ t) - v (I₂ t)) * S₂ t)| + |P.μ * dS| := abs_sub _ _
                  _ ≤ (|-P.β * (I₁ t * S₁ t - I₂ t * S₂ t)| +
                      |v (I₁ t) * dS + (v (I₁ t) - v (I₂ t)) * S₂ t|) + |P.μ * dS| := by
                      linarith [abs_sub (-P.β * (I₁ t * S₁ t - I₂ t * S₂ t))
                        (v (I₁ t) * dS + (v (I₁ t) - v (I₂ t)) * S₂ t)]
          _ = P.β * |I₁ t * S₁ t - I₂ t * S₂ t| +
              |v (I₁ t) * dS + (v (I₁ t) - v (I₂ t)) * S₂ t| + P.μ * |dS| := by
                rw [abs_mul, abs_neg, abs_of_pos hβ, abs_mul, abs_of_pos hμ]
          _ ≤ P.β * (|dI| + |dS|) + ((P.vNat + P.qMax) * |dS| + P.qMax * |dI|) + P.μ * |dS| := by
                nlinarith [hIS, h1, hβ]
          _ ≤ L * (|dI| + |dS|) := by
                dsimp [L]; nlinarith [abs_nonneg dI, abs_nonneg dS, hβ, hδ, hμ, hvN, hqM]
      have h2_le : 2 * dI * dI' + 2 * dS * dS' ≤ C * E t := by
        have h1 : dI * dI' ≤ |dI| * |dI'| := by rw [← abs_mul]; exact le_abs_self _
        have h2 : dS * dS' ≤ |dS| * |dS'| := by rw [← abs_mul]; exact le_abs_self _
        have h3 : (|dI| + |dS|) ^ 2 ≤ 2 * E t := by
          have : 0 ≤ (|dI| - |dS|) ^ 2 := sq_nonneg _
          dsimp [E, dI, dS]; nlinarith [sq_abs (I₁ t - I₂ t), sq_abs (S₁ t - S₂ t)]
        have hL_nn : 0 ≤ L := by dsimp [L]; positivity
        have h4 : |dI| * |dI'| + |dS| * |dS'| ≤ L * (|dI| + |dS|) ^ 2 := by
          nlinarith [hdI'_le, hdS'_le, abs_nonneg dI, abs_nonneg dS]
        have h5 : 2 * (|dI| * |dI'| + |dS| * |dS'|) ≤ C * E t := by
          dsimp [C]; have h6 := mul_le_mul_of_nonneg_left h3 hL_nn; linarith [h4, h6]
        linarith [h1, h2, h5]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h2_le)
  intro t ht
  have hle := hF_anti ⟨le_rfl, hab⟩ ht ht.1
  have hFa : F a = 0 := by dsimp [F, E]; rw [hinit.1, hinit.2]; ring
  rw [hFa] at hle
  have hE_le : E t ≤ 0 := by
    by_contra hgt; push Not at hgt
    have := mul_pos (Real.exp_pos (-C * t)) hgt
    linarith
  have h1 : (I₁ t - I₂ t) ^ 2 ≤ 0 := by dsimp [E] at hE_le; linarith only [hE_le, sq_nonneg (S₁ t -
    S₂ t)]
  have h2 : (S₁ t - S₂ t) ^ 2 ≤ 0 := by dsimp [E] at hE_le; linarith only [hE_le, sq_nonneg (I₁ t -
    I₂ t)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))⟩

/-- Vertical and horizontal lines have zero $2$-dimensional Lebesgue measure. -/
private lemma volume_fst_eq_zero (c : ℝ) :
    volume {α : ℝ × ℝ | α.1 = c} = 0 := by
  have heq : {α : ℝ × ℝ | α.1 = c} = ({c} : Set ℝ) ×ˢ (univ : Set ℝ) := by ext α; simp
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_snd_eq_zero (c : ℝ) :
    volume {α : ℝ × ℝ | α.2 = c} = 0 := by
  have heq : {α : ℝ × ℝ | α.2 = c} = (univ : Set ℝ) ×ˢ ({c} : Set ℝ) := by ext α; simp
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- Limiting relay states `ν_*` (at minima $m_*$) and `ν'_*` (at maxima $M_*$) for an oscillating
solution whose cycle extrema satisfy $m_k \to m_*$, $M_k \to M_*$ with $0 < m_* < M_*$. -/
private lemma relay_limit_of_oscillating {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {m_star M_star : ℝ}
    (_hm_pos : 0 < m_star) (hmM : m_star < M_star)
    (hm_lim : Tendsto (fun k => I (c.τ (2 * k))) atTop (𝓝 m_star))
    (hM_lim : Tendsto (fun k => I (c.τ (2 * k + 1))) atTop (𝓝 M_star)) :
    ∃ (ν_star ν_hi : ℝ × ℝ → ℝ),
      IsInitialState ν_star m_star ∧
      IsInitialState ν_hi M_star ∧
      (∀ α ∈ plane, ν_hi α = if α.2 ≤ M_star then 1 else ν_star α) ∧
      (∀ α ∈ plane, α.1 ≠ m_star → α.2 ≠ M_star →
        ν_star α = if m_star ≤ α.1 then 0 else ν_hi α) ∧
      (∀ᵐ α ∂(volume.restrict plane), ∀ᶠ k in atTop,
        relay I α (ν α) (c.τ (2 * k)) = ν_star α) ∧
      (∀ᵐ α ∂(volume.restrict plane), ∀ᶠ k in atTop,
        relay I α (ν α) (c.τ (2 * k + 1)) = ν_hi α) ∧
      (∀ x, Tendsto (fun k => ascBranch P (fun α => relay I α (ν α) (c.τ (2 * k))) x)
        atTop (𝓝 (ascBranch P ν_star x))) ∧
      (∀ x, Tendsto (fun k => descBranch P (fun α => relay I α (ν α) (c.τ (2 * k + 1))) x)
        atTop (𝓝 (descBranch P ν_hi x))) ∧
      ascBranch P ν_star M_star = descBranch P ν_hi M_star ∧
      descBranch P ν_hi m_star = ascBranch P ν_star m_star := by
  classical
  set ν_k : ℕ → ℝ × ℝ → ℝ := fun k α => relay I α (ν α) (c.τ (2 * k))
  set ν'_k : ℕ → ℝ × ℝ → ℝ := fun k α => relay I α (ν α) (c.τ (2 * k + 1))
  set ν_star : ℝ × ℝ → ℝ := fun α =>
    if m_star ≤ α.1 then 0 else if ∀ᶠ k in atTop, ν_k k α = 1 then 1 else 0
  set ν_hi : ℝ × ℝ → ℝ := fun α => if α.2 ≤ M_star then 1 else ν_star α
  -- Key pointwise stabilization off `{α.1 = m_star} ∪ {α.2 = M_star}`!
  have hstab : ∀ α ∈ plane, α.1 ≠ m_star → α.2 ≠ M_star →
      (∀ᶠ k in atTop, ν_k k α = ν_star α) ∧ (∀ᶠ k in atTop, ν'_k k α = ν_hi α) ∧
      (ν_star α = if m_star ≤ α.1 then 0 else ν_hi α) := by
    intro α hα h1ne h2ne
    have ht_nn : ∀ n, 0 ≤ c.τ n := fun n =>
      c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le n))
    have hstep_asc : ∀ k, ν'_k k α = if α.2 ≤ I (c.τ (2 * k + 1)) then 1 else ν_k k α := fun k => by
      exact relay_of_monotoneOn hα.2.1 (ht_nn (2 * k)) (c.strictMono (by omega : 2 * k < 2 * k +
        1)).le
        (strictMonoOn_I_asc h c k).monotoneOn
    have hstep_desc : ∀ k, ν_k (k + 1) α = if I (c.τ (2 * k + 2)) ≤ α.1 then 0 else ν'_k k α := by
      intro k
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
      dsimp only [ν_k, ν'_k]; rw [h2k2]
      exact relay_of_antitoneOn hα.2.1 (ht_nn (2 * k + 1))
        (c.strictMono (by omega : 2 * k + 1 < 2 * k + 2)).le
        (strictAntiOn_I_desc h c k).antitoneOn
    rcases lt_or_gt_of_ne h1ne with h1lt | h1gt
    · -- `α.1 < m_star`: eventually `α.1 < I (c.τ (2 * k))`.
      have hev_m : ∀ᶠ k in atTop, α.1 < I (c.τ (2 * k)) :=
        hm_lim.eventually (Ioi_mem_nhds h1lt)
      rcases lt_or_gt_of_ne h2ne with h2lt | h2gt
      · -- Subcase `α.1 < m_star` and `α.2 < M_star`: eventually `ν_k = 1` and `ν'_k = 1`.
        have hev_M : ∀ᶠ k in atTop, α.2 < I (c.τ (2 * k + 1)) :=
          hM_lim.eventually (Ioi_mem_nhds h2lt)
        obtain ⟨K, hK⟩ := (hev_m.and hev_M).exists_forall_of_atTop
        have h1_hi : ∀ k ≥ K, ν'_k k α = 1 := fun k hk => by
          rw [hstep_asc k, ite_eq_left (hK k hk).2.le]
        have h1_lo : ∀ k ≥ K + 1, ν_k k α = 1 := fun k hk => by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
          rw [hstep_desc j]
          have hjm : α.1 < I (c.τ (2 * j + 2)) := by
            have h2j2 : 2 * (j + 1) = 2 * j + 2 := by omega
            simpa [h2j2] using (hK (j + 1) (by omega)).1
          rw [ite_eq_right (not_le.mpr hjm), h1_hi j (by omega)]
        have hνs : ν_star α = 1 := by
          dsimp only [ν_star]; rw [ite_eq_right (not_le.mpr h1lt)]
          exact ite_eq_left (eventually_atTop.mpr ⟨K + 1, h1_lo⟩)
        have hνh : ν_hi α = 1 := ite_eq_left h2lt.le
        refine ⟨eventually_atTop.mpr ⟨K + 1, fun k hk => by rw [h1_lo k hk, hνs]⟩,
          eventually_atTop.mpr ⟨K, fun k hk => by rw [h1_hi k hk, hνh]⟩, ?_⟩
        rw [hνs, hνh, ite_eq_right (not_le.mpr h1lt)]
      · -- Subcase `α.1 < m_star` and `M_star < α.2`: eventually neither threshold is crossed!
        have hev_M : ∀ᶠ k in atTop, I (c.τ (2 * k + 1)) < α.2 :=
          hM_lim.eventually (Iio_mem_nhds h2gt)
        obtain ⟨K, hK⟩ := (hev_m.and hev_M).exists_forall_of_atTop
        have hconst : ∀ n, ν_k (K + n) α = ν_k K α ∧ ν'_k (K + n) α = ν_k K α := by
          intro n; induction n with
          | zero =>
            refine ⟨rfl, ?_⟩
            rw [Nat.add_zero, hstep_asc K, ite_eq_right (not_le.mpr (hK K le_rfl).2)]
          | succ n ih =>
            have hlo : ν_k (K + (n + 1)) α = ν_k K α := by
              rw [show K + (n + 1) = (K + n) + 1 by omega, hstep_desc (K + n)]
              have hjm : α.1 < I (c.τ (2 * (K + n) + 2)) := by
                have h2 : 2 * (K + n + 1) = 2 * (K + n) + 2 := by omega
                simpa [h2] using (hK (K + n + 1) (by omega)).1
              rw [ite_eq_right (not_le.mpr hjm), ih.2]
            refine ⟨hlo, ?_⟩
            rw [hstep_asc (K + (n + 1)), ite_eq_right (not_le.mpr (hK (K + (n + 1)) (by omega)).2),
              hlo]
        have h01 := relay_eq_zero_or_eq_one (I := I) (α := α) (t := c.τ (2 * K))
          (h.initialState.2 α hα).1
        have hνs : ν_star α = ν_k K α := by
          change ν_k K α = 0 ∨ ν_k K α = 1 at h01
          rcases h01 with h0 | h1
          · dsimp only [ν_star]
            rw [ite_eq_right (not_le.mpr h1lt), ite_eq_right (fun hev => by
              obtain ⟨M, hM⟩ := hev.exists_forall_of_atTop
              have h1 := hM (K + M) (by omega)
              have h2 := (hconst M).1
              linarith [h0, h1, h2]), h0]
          · dsimp only [ν_star]
            rw [ite_eq_right (not_le.mpr h1lt), ite_eq_left (eventually_atTop.mpr ⟨K, fun k hk => by
              obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [(hconst n).1, h1]⟩), h1]
        have hνh : ν_hi α = ν_star α := ite_eq_right (not_le.mpr h2gt)
        refine ⟨eventually_atTop.mpr ⟨K, fun k hk => by
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [(hconst n).1, hνs]⟩,
          eventually_atTop.mpr ⟨K, fun k hk => by
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [(hconst n).2, hνh, hνs]⟩, ?_⟩
        rw [hνh, ite_eq_right (not_le.mpr h1lt)]
    · -- `m_star < α.1`: eventually `I (c.τ (2 * k)) < α.1`, so `ν_k = 0`!
      have hev_m : ∀ᶠ k in atTop, I (c.τ (2 * k)) < α.1 := hm_lim.eventually (Iio_mem_nhds h1gt)
      obtain ⟨K, hK⟩ := hev_m.exists_forall_of_atTop
      have h0_lo : ∀ k ≥ K, ν_k k α = 0 := fun k hk =>
        (relay_isCompatible hα.2.1 (ht_nn (2 * k)) (h.initialState.2 α hα).1).2.1 (hK k hk).le
      have hνs : ν_star α = 0 := ite_eq_left h1gt.le
      have hev_lo : ∀ᶠ k in atTop, ν_k k α = ν_star α :=
        eventually_atTop.mpr ⟨K, fun k hk => by rw [h0_lo k hk, hνs]⟩
      rcases lt_or_gt_of_ne h2ne with h2lt | h2gt
      · have hev_M : ∀ᶠ k in atTop, α.2 < I (c.τ (2 * k + 1)) :=
          hM_lim.eventually (Ioi_mem_nhds h2lt)
        obtain ⟨K2, hK2⟩ := hev_M.exists_forall_of_atTop
        have hνh : ν_hi α = 1 := ite_eq_left h2lt.le
        refine ⟨hev_lo, eventually_atTop.mpr ⟨K2, fun k hk => by
            rw [hstep_asc k, ite_eq_left (hK2 k hk).le, hνh]⟩, ?_⟩
        rw [hνs, ite_eq_left h1gt.le]
      · have hev_M : ∀ᶠ k in atTop, I (c.τ (2 * k + 1)) < α.2 :=
          hM_lim.eventually (Iio_mem_nhds h2gt)
        obtain ⟨K2, hK2⟩ := hev_M.exists_forall_of_atTop
        have hνh : ν_hi α = 0 := by dsimp only [ν_hi]; rw [ite_eq_right (not_le.mpr h2gt), hνs]
        refine ⟨hev_lo, eventually_atTop.mpr ⟨max K K2, fun k hk => by
            rw [hstep_asc k, ite_eq_right (not_le.mpr (hK2 k (le_trans (le_max_right _ _) hk))),
              h0_lo k (le_trans (le_max_left _ _) hk), hνh]⟩, ?_⟩
        rw [hνs, ite_eq_left h1gt.le]
  -- Boundary `{α.1 = m_star} ∪ {α.2 = M_star}` has measure zero!
  have hae_off : ∀ᵐ α ∂(volume.restrict plane), α ∈ plane ∧ α.1 ≠ m_star ∧ α.2 ≠ M_star := by
    have h1 : volume {α : ℝ × ℝ | α.1 = m_star ∨ α.2 = M_star} = 0 :=
      measure_mono_null (fun α hα => hα) (measure_union_null (volume_fst_eq_zero m_star)
        (volume_snd_eq_zero M_star))
    have h2 : ∀ᵐ α ∂(volume.restrict plane), ¬(α.1 = m_star ∨ α.2 = M_star) := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      convert h1 using 2
      ext α; simp only [mem_ofPred_eq, not_not]
    filter_upwards [ae_restrict_mem measurableSet_plane, h2] with α hα hne
    exact ⟨hα, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
  have hae_lo : ∀ᵐ α ∂(volume.restrict plane), ∀ᶠ k in atTop, ν_k k α = ν_star α := by
    filter_upwards [hae_off] with α ⟨hα, h1, h2⟩; exact (hstab α hα h1 h2).1
  have hae_hi : ∀ᵐ α ∂(volume.restrict plane), ∀ᶠ k in atTop, ν'_k k α = ν_hi α := by
    filter_upwards [hae_off] with α ⟨hα, h1, h2⟩; exact (hstab α hα h1 h2).2.1
  -- AEMeasurability of `ν_star` and `ν_hi` from a.e. pointwise convergence!
  have hνs_meas : AEMeasurable ν_star (volume.restrict plane) :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun k => aemeasurable_relay h.initialState.1 (c.τ
      (2 * k)))
      (by filter_upwards [hae_lo] with α hα; exact tendsto_const_nhds.congr' (hα.mono fun _ hk =>
        hk.symm))
  have hνh_meas : AEMeasurable ν_hi (volume.restrict plane) :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun k => aemeasurable_relay h.initialState.1 (c.τ
      (2 * k + 1)))
      (by filter_upwards [hae_hi] with α hα; exact tendsto_const_nhds.congr' (hα.mono fun _ hk =>
        hk.symm))
  -- `IsInitialState ν_star m_star` and `IsInitialState ν_hi M_star`:
  have hinit_s : IsInitialState ν_star m_star := by
    refine ⟨hνs_meas, fun α hα => ⟨by dsimp [ν_star]; split_ifs <;> simp, fun hle => ?_, fun hle =>
      ?_⟩⟩
    · exact ite_eq_left hle
    · have h1lt : α.1 < m_star := hα.2.1.trans_le hle
      have h2lt : α.2 < M_star := hle.trans_lt hmM
      have hev := (hm_lim.eventually (Ioi_mem_nhds h1lt)).and (hM_lim.eventually
        (Ioi_mem_nhds h2lt))
      obtain ⟨K, hK⟩ := hev.exists_forall_of_atTop
      have ht_nn : ∀ n, 0 ≤ c.τ n := fun n =>
        c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le n))
      dsimp only [ν_star]; rw [ite_eq_right (not_le.mpr h1lt)]
      refine ite_eq_left (eventually_atTop.mpr ⟨K + 1, fun k hk => ?_⟩)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      have h2j2 : 2 * (j + 1) = 2 * j + 2 := by omega
      dsimp only [ν_k]; rw [h2j2]
      rw [relay_of_antitoneOn hα.2.1 (ht_nn (2 * j + 1))
        (c.strictMono (by omega : 2 * j + 1 < 2 * j + 2)).le (strictAntiOn_I_desc h c j).antitoneOn]
      have hjm : α.1 < I (c.τ (2 * j + 2)) := by simpa [h2j2] using (hK (j + 1) (by omega)).1
      rw [ite_eq_right (not_le.mpr hjm),
        relay_of_monotoneOn hα.2.1 (ht_nn (2 * j))
          (c.strictMono (by omega : 2 * j < 2 * j + 1)).le (strictMonoOn_I_asc h c j).monotoneOn,
        ite_eq_left (hK j (by omega)).2.le]
  have hinit_h : IsInitialState ν_hi M_star := by
    refine ⟨hνh_meas, fun α hα => ⟨?_, fun hle => ?_, fun hle =>
      by dsimp [ν_hi]; rw [ite_eq_left hle]⟩⟩
    · dsimp only [ν_hi]; split_ifs
      · exact Or.inr rfl
      · exact (hinit_s.2 α hα).1
    · have h2gt : M_star < α.2 := hle.trans_lt hα.2.1
      dsimp only [ν_hi]; rw [ite_eq_right (not_le.mpr h2gt)]
      exact (hinit_s.2 α hα).2.1 (hmM.le.trans hle)
  -- Convergence of `ascBranch` and `descBranch` by dominated convergence!
  have hasc_lim : ∀ x, Tendsto (fun k => ascBranch P (ν_k k) x) atTop (𝓝 (ascBranch P ν_star x)) :=
    by
    intro x
    unfold ascBranch
    refine tendsto_const_nhds.add ?_
    refine tendsto_integral_of_dominated_convergence (fun α => P.q α) ?_
      (integrableOn_q_plane P) ?_ ?_
    · intro k
      exact (integrableOn_q_mul_ite_asc P (aemeasurable_relay h.initialState.1 (c.τ (2 * k)))
        (fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1) x).aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.q_pos α hα)]
      split_ifs
      · simp
      · rcases relay_eq_zero_or_eq_one (I := I) (α := α) (t := c.τ (2 * k))
          (h.initialState.2 α hα).1 with h0 | h1
        · change P.q α * |relay I α (ν α) (c.τ (2 * k))| ≤ P.q α
          rw [h0, abs_zero, mul_zero]; exact (P.q_pos α hα).le
        · change P.q α * |relay I α (ν α) (c.τ (2 * k))| ≤ P.q α
          rw [h1, abs_one, mul_one]
    · filter_upwards [hae_lo] with α hα
      exact tendsto_const_nhds.congr' (hα.mono fun k hk => by simp [hk])
  have hdesc_lim : ∀ x, Tendsto (fun k => descBranch P (ν'_k k) x) atTop (𝓝
    (descBranch P ν_hi x)) := by
    intro x
    unfold descBranch
    refine tendsto_const_nhds.add ?_
    refine tendsto_integral_of_dominated_convergence (fun α => P.q α) ?_
      (integrableOn_q_plane P) ?_ ?_
    · intro k
      exact (integrableOn_q_mul_ite_desc P (aemeasurable_relay h.initialState.1 (c.τ (2 * k + 1)))
        (fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1) x).aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.q_pos α hα)]
      split_ifs
      · simp [(P.q_pos α hα).le]
      · rcases relay_eq_zero_or_eq_one (I := I) (α := α) (t := c.τ (2 * k + 1))
          (h.initialState.2 α hα).1 with h0 | h1
        · change P.q α * |relay I α (ν α) (c.τ (2 * k + 1))| ≤ P.q α
          rw [h0, abs_zero, mul_zero]; exact (P.q_pos α hα).le
        · change P.q α * |relay I α (ν α) (c.τ (2 * k + 1))| ≤ P.q α
          rw [h1, abs_one, mul_one]
    · filter_upwards [hae_hi] with α hα
      exact tendsto_const_nhds.congr' (hα.mono fun k hk => by simp [hk])
  -- Seam matching at `M_star` and `m_star`:
  have hmatch_M : ascBranch P ν_star M_star = descBranch P ν_hi M_star := by
    unfold ascBranch descBranch; congr 1
    refine setIntegral_congr_ae measurableSet_plane ?_
    have hae_ne : ∀ᵐ (α : ℝ × ℝ) ∂volume, α.1 ≠ M_star := by
      rw [ae_iff]; convert volume_fst_eq_zero M_star using 1; congr 1; ext α; simp
    filter_upwards [hae_ne] with α hne hα
    dsimp only [ν_hi]
    by_cases h1 : M_star ≤ α.1
    · have h2 : ¬(α.2 ≤ M_star) := not_le.mpr (h1.trans_lt hα.2.1)
      rw [ite_eq_left h1, ite_eq_right h2]
      rw [(hinit_s.2 α hα).2.1 (hmM.le.trans h1)]
    · rw [ite_eq_right h1]
  have hmatch_m : descBranch P ν_hi m_star = ascBranch P ν_star m_star := by
    unfold ascBranch descBranch; congr 1
    refine setIntegral_congr_ae measurableSet_plane ?_
    have hbad : volume {α : ℝ × ℝ | α.1 = m_star ∨ α.2 = M_star} = 0 :=
      measure_union_null (volume_fst_eq_zero m_star) (volume_snd_eq_zero M_star)
    have hae_ne : ∀ᵐ (α : ℝ × ℝ) ∂volume, ¬(α.1 = m_star ∨ α.2 = M_star) := by
      rw [ae_iff]; convert hbad using 2; ext α; simp only [mem_ofPred_eq, not_not]
    filter_upwards [hae_ne] with α hne hα
    have h1ne : α.1 ≠ m_star := fun h => hne (Or.inl h)
    have h2ne : α.2 ≠ M_star := fun h => hne (Or.inr h)
    have hrel := (hstab α hα h1ne h2ne).2.2
    by_cases h2 : α.2 ≤ m_star
    · have h1lt : α.1 < m_star := hα.2.1.trans_le h2
      rw [ite_eq_left h2, ite_eq_right (not_le.mpr h1lt)]
      dsimp only [ν_hi]; rw [ite_eq_left (h2.trans hmM.le)]
    · rw [ite_eq_right h2, hrel]
  exact ⟨ν_star, ν_hi, hinit_s, hinit_h, fun _ _ => rfl, fun α hα h1 h2 => (hstab α hα h1 h2).2.2,
    hae_lo, hae_hi, hasc_lim, hdesc_lim, hmatch_M, hmatch_m⟩

/-- One-sided derivatives at the endpoints of `[a, b]` from a continuous interior derivative. -/
private lemma hasDerivWithinAt_endpoints_of_interior {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) :
    HasDerivWithinAt f (g a) (Ici a) a ∧ HasDerivWithinAt f (g b) (Iic b) b := by
  constructor
  · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hgc⟩ := Metric.continuousWithinAt_iff.mp (hg a ⟨le_rfl, hab.le⟩) ε hε
    refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun x hx hdist => ?_⟩
    have hxa : a < x := lt_of_le_of_ne hx.1 (Ne.symm hx.2)
    have hxb : x < b := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxa)] at hdist
      linarith [min_le_right δ (b - a)]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun u => g u) hxa
      (hf.mono (Icc_subset_Icc le_rfl hxb.le))
      (fun u hu => hd u ⟨hu.1, hu.2.trans hxb⟩)
    rw [slope_def_field, ← hslope]
    refine hgc ⟨hc.1.le, (hc.2.trans hxb).le⟩ ?_
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxa)] at hdist
    exact lt_of_lt_of_le (by linarith [hc.2]) (hdist.le.trans (min_le_left δ (b - a)))
  · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hgc⟩ := Metric.continuousWithinAt_iff.mp (hg b ⟨hab.le, le_rfl⟩) ε hε
    refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun x hx hdist => ?_⟩
    have hxb : x < b := lt_of_le_of_ne hx.1 hx.2
    have hax : a < x := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxb), neg_sub] at hdist
      linarith [min_le_right δ (b - a)]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun u => g u) hxb
      (hf.mono (Icc_subset_Icc hax.le le_rfl))
      (fun u hu => hd u ⟨hax.trans hu.1, hu.2⟩)
    have hsl : slope f b x = (f b - f x) / (b - x) := by
      rw [slope_def_field]; field_simp [(sub_pos.mpr hxb).ne', (sub_neg.mpr hxb).ne]; ring
    rw [hsl, ← hslope]
    refine hgc ⟨(hax.trans hc.1).le, hc.2.le⟩ ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2), neg_sub]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxb), neg_sub] at hdist
    exact lt_of_lt_of_le (by linarith [hc.1]) (hdist.le.trans (min_le_left δ (b - a)))

private lemma ascBranch_bounds (P : Params) {ν₀ : ℝ × ℝ → ℝ}
    (hν₀ : AEMeasurable ν₀ (volume.restrict plane)) (h01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1)
    (x : ℝ) : 0 ≤ ascBranch P ν₀ x ∧ ascBranch P ν₀ x ≤ P.vNat + P.qMax := by
  unfold ascBranch
  have hnn : 0 ≤ ∫ α in plane, P.q α * (if α.2 ≤ x then 1 else ν₀ α) :=
    setIntegral_nonneg measurableSet_plane fun α hα => mul_nonneg (P.q_pos α hα).le (by
      split_ifs
      · norm_num
      · rcases h01 α hα with h0 | h1 <;> linarith)
  have hint := integrableOn_q_mul_ite_asc P hν₀ h01 x
  have hub : ∫ α in plane, P.q α * (if α.2 ≤ x then 1 else ν₀ α) ≤ P.qMax := by
    calc _ ≤ ∫ α in plane, P.qMax := by
          refine setIntegral_mono_on hint
            (integrableOn_const (lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top).ne
              (C := P.qMax)) measurableSet_plane fun α hα => ?_
          have hle1 : (if α.2 ≤ x then (1 : ℝ) else ν₀ α) ≤ 1 := by
            split_ifs
            · rfl
            · rcases h01 α hα with h0 | h1 <;> linarith
          calc P.q α * _ ≤ P.q α * 1 := mul_le_mul_of_nonneg_left hle1 (P.q_pos α hα).le
            _ = P.q α := mul_one _
            _ ≤ P.qMax := P.q_le α hα
      _ = (volume plane).toReal * P.qMax := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ 1 * P.qMax := mul_le_mul_of_nonneg_right
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top volume_plane_le_one)
          (params_qMax_pos P).le
      _ = P.qMax := one_mul _
  exact ⟨by linarith [P.vNat_nonneg], by linarith⟩

private lemma descBranch_bounds (P : Params) {ν₀ : ℝ × ℝ → ℝ}
    (hν₀ : AEMeasurable ν₀ (volume.restrict plane)) (h01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1)
    (x : ℝ) : 0 ≤ descBranch P ν₀ x ∧ descBranch P ν₀ x ≤ P.vNat + P.qMax := by
  unfold descBranch
  have hnn : 0 ≤ ∫ α in plane, P.q α * (if x ≤ α.1 then 0 else ν₀ α) :=
    setIntegral_nonneg measurableSet_plane fun α hα => mul_nonneg (P.q_pos α hα).le (by
      split_ifs
      · norm_num
      · rcases h01 α hα with h0 | h1 <;> linarith)
  have hint := integrableOn_q_mul_ite_desc P hν₀ h01 x
  have hub : ∫ α in plane, P.q α * (if x ≤ α.1 then 0 else ν₀ α) ≤ P.qMax := by
    calc _ ≤ ∫ α in plane, P.qMax := by
          refine setIntegral_mono_on hint
            (integrableOn_const (lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top).ne
              (C := P.qMax)) measurableSet_plane fun α hα => ?_
          have hle1 : (if x ≤ α.1 then (0 : ℝ) else ν₀ α) ≤ 1 := by
            split_ifs
            · norm_num
            · rcases h01 α hα with h0 | h1 <;> linarith
          calc P.q α * _ ≤ P.q α * 1 := mul_le_mul_of_nonneg_left hle1 (P.q_pos α hα).le
            _ = P.q α := mul_one _
            _ ≤ P.qMax := P.q_le α hα
      _ = (volume plane).toReal * P.qMax := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ 1 * P.qMax := mul_le_mul_of_nonneg_right
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top volume_plane_le_one)
          (params_qMax_pos P).le
      _ = P.qMax := one_mul _
  exact ⟨by linarith [P.vNat_nonneg], by linarith⟩

/-- Uniform bound on `-(β I S) - v S - μ S + μ` on `domain` when `0 ≤ v ≤ vNat + qMax`. -/
private lemma abs_branch_rhsS_le (P : Params) {i s v : ℝ}
    (hi : 0 < i) (hs : 0 < s) (his : i + s ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ P.vNat + P.qMax) :
    ‖-(P.β * i * s) - v * s - P.μ * s + P.μ‖ ≤
      P.β + P.δ + P.μ + P.vNat + P.qMax := by
  have hi1 : i ≤ 1 := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hβ := P.β_pos
  have hμ := P.μ_pos
  have hδ : 0 < P.δ := add_pos P.γ_pos P.μ_pos
  have hvN := P.vNat_nonneg
  have hqM := params_qMax_pos P
  have his1 : i * s ≤ 1 := by
    calc i * s ≤ 1 * 1 := mul_le_mul hi1 hs1 hs.le zero_le_one
      _ = 1 := one_mul 1
  have ha1 : P.β * i * s ≤ P.β := by
    rw [mul_assoc]; exact mul_le_of_le_one_right hβ.le his1
  have ha2 : v * s ≤ P.vNat + P.qMax := by
    calc v * s ≤ (P.vNat + P.qMax) * 1 := mul_le_mul hv1 hs1 hs.le (by linarith)
      _ = P.vNat + P.qMax := mul_one _
  have ha3 : P.μ * s ≤ P.μ := mul_le_of_le_one_right hμ.le hs1
  have h2 : 0 ≤ P.β * i * s := mul_nonneg (mul_nonneg hβ.le hi.le) hs.le
  have h3 : 0 ≤ v * s := mul_nonneg hv0 hs.le
  have h4 : 0 ≤ P.μ * s := mul_nonneg hμ.le hs.le
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Extract a subsequential limit cycle `(I₀, S₀, t₁, t₂)` via Arzelà–Ascoli along any strictly
increasing sequence `ψ : ℕ → ℕ` of cycle indices. -/
private lemma extract_cycle_limit {P : Params} {ν ν_star ν_hi : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) (c : CrossingSeq P ν I S) {m_star M_star cT CT : ℝ}
    (_hm_pos : 0 < m_star) (hmM : m_star < M_star) (hcT : 0 < cT) (hCT : 0 < CT)
    (hm_lim : Tendsto (fun k => I (c.τ (2 * k))) atTop (𝓝 m_star))
    (hM_lim : Tendsto (fun k => I (c.τ (2 * k + 1))) atTop (𝓝 M_star))
    (hT_bd : ∀ k, cT ≤ c.τ (2 * k + 1) - c.τ (2 * k) ∧ c.τ (2 * k + 1) - c.τ (2 * k) ≤ CT ∧
      cT ≤ c.τ (2 * k + 2) - c.τ (2 * k + 1) ∧ c.τ (2 * k + 2) - c.τ (2 * k + 1) ≤ CT)
    (hνs : IsInitialState ν_star m_star) (hνh : IsInitialState ν_hi M_star)
    (hasc_lim : ∀ x, Tendsto (fun k => ascBranch P (fun α => relay I α (ν α) (c.τ (2 * k))) x)
      atTop (𝓝 (ascBranch P ν_star x)))
    (hdesc_lim : ∀ x, Tendsto (fun k => descBranch P (fun α => relay I α (ν α) (c.τ (2 * k + 1))) x)
      atTop (𝓝 (descBranch P ν_hi x)))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (t₁ t₂ : ℝ) (I₀ S₀ : ℝ → ℝ),
      StrictMono φ ∧
      t₁ ∈ Icc cT CT ∧ t₂ ∈ Icc cT CT ∧
      Tendsto (fun n => c.τ (2 * ψ (φ n) + 1) - c.τ (2 * ψ (φ n))) atTop (𝓝 t₁) ∧
      Tendsto (fun n => c.τ (2 * ψ (φ n) + 2) - c.τ (2 * ψ (φ n) + 1)) atTop (𝓝 t₂) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) (2 * CT),
        |I (c.τ (2 * ψ (φ n)) + t) - I₀ t| < ε ∧ |S (c.τ (2 * ψ (φ n)) + t) - S₀ t| < ε) ∧
      ContinuousOn I₀ (Icc 0 (t₁ + t₂)) ∧ ContinuousOn S₀ (Icc 0 (t₁ + t₂)) ∧
      I₀ 0 = m_star ∧ I₀ t₁ = M_star ∧ I₀ (t₁ + t₂) = m_star ∧
      S₀ 0 = P.δ / P.β ∧ S₀ t₁ = P.δ / P.β ∧ S₀ (t₁ + t₂) = P.δ / P.β ∧
      MonotoneOn I₀ (Icc 0 t₁) ∧ AntitoneOn I₀ (Icc t₁ (t₁ + t₂)) ∧
      (∀ t ∈ Icc 0 (t₁ + t₂), 0 ≤ I₀ t ∧ I₀ t ≤ 1 ∧ 0 ≤ S₀ t ∧ S₀ t ≤ 1 ∧ I₀ t + S₀ t ≤ 1) ∧
      (∀ t ∈ Ioo 0 t₁,
        HasDerivAt I₀ (P.β * I₀ t * S₀ t - P.δ * I₀ t) t ∧
        HasDerivAt S₀ (-(P.β * I₀ t * S₀ t) - ascBranch P ν_star (I₀ t) * S₀ t -
          P.μ * S₀ t + P.μ) t) ∧
      (∀ t ∈ Ioo t₁ (t₁ + t₂),
        HasDerivAt I₀ (P.β * I₀ t * S₀ t - P.δ * I₀ t) t ∧
        HasDerivAt S₀ (-(P.β * I₀ t * S₀ t) - descBranch P ν_hi (I₀ t) * S₀ t -
          P.μ * S₀ t + P.μ) t) := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos; have hqM := params_qMax_pos P
  have hvN := P.vNat_nonneg
  set Ss := P.δ / P.β
  have hSs_pos : 0 < Ss := div_pos hδ hβ
  set L_IS : ℝ := P.β + P.δ + P.μ + P.vNat + P.qMax
  have hL_pos : 0 < L_IS := by positivity
  -- Uniform Lipschitz bound for `I` and `S` on `[0, ∞)`.
  have hI_lip : ∀ a b, 0 ≤ a → 0 ≤ b → |I a - I b| ≤ L_IS * |a - b| := by
    intro a b ha hb
    have hbd : ∀ t, 0 ≤ t → |P.β * I t * S t - P.δ * I t| ≤ L_IS := fun t ht => by
      have hd := h.mem_domain_of_nonneg ht
      have hI1 : I t ≤ 1 := by linarith [hd.2.1, hd.2.2]
      have hS1 : S t ≤ 1 := by linarith [hd.1, hd.2.2]
      have hIS1 : I t * S t ≤ 1 := by nlinarith [hd.1, hd.2.1, hI1, hS1]
      calc |P.β * I t * S t - P.δ * I t| ≤ |P.β * I t * S t| + |P.δ * I t| := abs_sub _ _
        _ = P.β * (I t * S t) + P.δ * I t := by
            rw [mul_assoc, abs_mul, abs_of_pos hβ, abs_of_pos (mul_pos hd.1 hd.2.1),
              abs_mul, abs_of_pos hδ, abs_of_pos hd.1]
        _ ≤ P.β * 1 + P.δ * 1 := by nlinarith [hβ, hδ, hI1, hIS1]
        _ ≤ L_IS := by dsimp [L_IS]; linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := I) (s := Ici 0)
      (fun t ht => h.hasDerivWithinAt_I t ht)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hbd t ht)
      (convex_Ici 0) hb ha
    simpa [Real.norm_eq_abs] using hmvt
  have hS_lip : ∀ a b, 0 ≤ a → 0 ≤ b → |S a - S b| ≤ L_IS * |a - b| := by
    intro a b ha hb
    have hbd : ∀ t, 0 ≤ t →
        |-(P.β * I t * S t) - preisach P.q P.vNat ν I t * S t - P.μ * S t + P.μ| ≤ L_IS := by
      intro t ht
      have hd := h.mem_domain_of_nonneg ht
      have hI1 : I t ≤ 1 := by linarith [hd.2.1, hd.2.2]
      have hS1 : S t ≤ 1 := by linarith [hd.1, hd.2.2]
      have hIS1 : I t * S t ≤ 1 := by nlinarith [hd.1, hd.2.1, hI1, hS1]
      have hv_ub := preisach_le_vNat_add_qMax h t
      have hv_nn : 0 ≤ preisach P.q P.vNat ν I t := by
        unfold preisach
        have h1 : 0 ≤ ∫ α in plane, P.q α * relay I α (ν α) t :=
          setIntegral_nonneg measurableSet_plane fun α hα =>
            mul_nonneg (P.q_pos α hα).le (by
              rcases relay_eq_zero_or_eq_one (I := I) (α := α) (t := t)
                (h.initialState.2 α hα).1 with h0 | h1 <;> linarith)
        linarith
      have h1 : -(P.β * I t * S t) - preisach P.q P.vNat ν I t * S t - P.μ * S t + P.μ ≤ L_IS := by
        have h2 : 0 ≤ P.β * I t * S t := mul_nonneg (mul_nonneg hβ.le hd.1.le) hd.2.1.le
        have h3 : 0 ≤ preisach P.q P.vNat ν I t * S t := mul_nonneg hv_nn hd.2.1.le
        have h4 : 0 ≤ P.μ * S t := mul_nonneg hμ.le hd.2.1.le
        dsimp [L_IS]; linarith
      have h2 : -L_IS ≤ -(P.β * I t * S t) - preisach P.q P.vNat ν I t * S t - P.μ * S t + P.μ := by
        have ha1 : P.β * I t * S t ≤ P.β := by nlinarith [hβ, hIS1]
        have ha2 : preisach P.q P.vNat ν I t * S t ≤ P.vNat + P.qMax := by
          nlinarith [hv_ub, hd.2.1, hS1, hv_nn]
        have ha3 : P.μ * S t ≤ P.μ := by nlinarith [hμ, hS1]
        dsimp [L_IS]; linarith
      exact abs_le.mpr ⟨h2, h1⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := S) (s := Ici 0)
      (fun t ht => h.hasDerivWithinAt_S t ht)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hbd t ht)
      (convex_Ici 0) hb ha
    simpa [Real.norm_eq_abs] using hmvt
  -- Build bounded continuous functions on `K := Icc (0 : ℝ) (2 * CT)`.
  set K := Icc (0 : ℝ) (2 * CT)
  have ht_nn : ∀ n, 0 ≤ c.τ n := fun n =>
    c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le n))
  let F : ℕ → BoundedContinuousFunction K (ℝ × ℝ) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => (I (c.τ (2 * ψ n) + x.1), S (c.τ (2 * ψ n) + x.1)),
        Continuous.prodMk
          ((continuousOn_I_of_isSolution h).comp_continuous
            (continuous_const.add continuous_subtype_val) (fun x => add_nonneg (ht_nn _) x.2.1))
          ((continuousOn_S_of_isSolution h).comp_continuous
            (continuous_const.add continuous_subtype_val) (fun x => add_nonneg (ht_nn _) x.2.1))⟩
  have hAA : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (isCompact_Icc.prod isCompact_Icc) (range F) ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      have hd := h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ n)) x.2.1)
      have hI1 : I (c.τ (2 * ψ n) + x.1) ≤ 1 := by linarith [hd.2.1, hd.2.2]
      have hS1 : S (c.τ (2 * ψ n) + x.1) ≤ 1 := by linarith [hd.1, hd.2.2]
      exact ⟨⟨hd.1.le, hI1⟩, ⟨hd.2.1.le, hS1⟩⟩
    · intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      rw [Metric.eventually_nhds_iff]
      refine ⟨ε / L_IS, by positivity, fun y hy ⟨_, n, rfl⟩ => ?_⟩
      change max (dist (I (c.τ (2 * ψ n) + x.1)) (I (c.τ (2 * ψ n) + y.1)))
        (dist (S (c.τ (2 * ψ n) + x.1)) (S (c.τ (2 * ψ n) + y.1))) < ε
      rw [max_lt_iff, Real.dist_eq, Real.dist_eq]
      have hdist : |x.1 - y.1| < ε / L_IS := by
        rw [abs_sub_comm]; simpa [Subtype.dist_eq, Real.dist_eq] using hy
      have heq : (c.τ (2 * ψ n) + x.1) - (c.τ (2 * ψ n) + y.1) = x.1 - y.1 := by ring
      constructor
      · calc |I (c.τ (2 * ψ n) + x.1) - I (c.τ (2 * ψ n) + y.1)|
            ≤ L_IS * |(c.τ (2 * ψ n) + x.1) - (c.τ (2 * ψ n) + y.1)| :=
              hI_lip _ _ (add_nonneg (ht_nn _) x.2.1) (add_nonneg (ht_nn _) y.2.1)
          _ = L_IS * |x.1 - y.1| := by rw [heq]
          _ < L_IS * (ε / L_IS) := mul_lt_mul_of_pos_left hdist hL_pos
          _ = ε := mul_div_cancel₀ ε hL_pos.ne'
      · calc |S (c.τ (2 * ψ n) + x.1) - S (c.τ (2 * ψ n) + y.1)|
            ≤ L_IS * |(c.τ (2 * ψ n) + x.1) - (c.τ (2 * ψ n) + y.1)| :=
              hS_lip _ _ (add_nonneg (ht_nn _) x.2.1) (add_nonneg (ht_nn _) y.2.1)
          _ = L_IS * |x.1 - y.1| := by rw [heq]
          _ < L_IS * (ε / L_IS) := mul_lt_mul_of_pos_left hdist hL_pos
          _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  -- Extract convergent subsequence for `(F n, T₁ (ψ n), T₂ (ψ n))` in the compact product!
  set T1 : ℕ → ℝ := fun k => c.τ (2 * k + 1) - c.τ (2 * k)
  set T2 : ℕ → ℝ := fun k => c.τ (2 * k + 2) - c.τ (2 * k + 1)
  have hcomp_prod : IsCompact (closure (range F) ×ˢ (Icc cT CT ×ˢ Icc cT CT)) :=
    hAA.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨f₀, t₁, t₂⟩, ⟨_, ht₁, ht₂⟩, φ, hφ, hlim⟩ := hcomp_prod.tendsto_subseq
    (x := fun n => (F n, T1 (ψ n), T2 (ψ n)))
    (fun n => ⟨subset_closure ⟨n, rfl⟩,
      ⟨(hT_bd (ψ n)).1, (hT_bd (ψ n)).2.1⟩, ⟨(hT_bd (ψ n)).2.2.1, (hT_bd (ψ n)).2.2.2⟩⟩)
  have hF_lim : Tendsto (F ∘ φ) atTop (𝓝 f₀) := (continuous_fst.tendsto _).comp hlim
  have hT1_lim : Tendsto (fun n => T1 (ψ (φ n))) atTop (𝓝 t₁) :=
    (continuous_fst.comp continuous_snd |>.tendsto _).comp hlim
  have hT2_lim : Tendsto (fun n => T2 (ψ (φ n))) atTop (𝓝 t₂) :=
    (continuous_snd.comp continuous_snd |>.tendsto _).comp hlim
  -- Define `I₀, S₀ : ℝ → ℝ` by clamping to `K = [0, 2 * CT]`.
  let clamp : ℝ → K := fun t =>
    ⟨max 0 (min t (2 * CT)), le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  have hclamp_eq : ∀ t (ht : t ∈ K), clamp t = ⟨t, ht⟩ := fun t ht => by
    ext; simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  let I₀ : ℝ → ℝ := fun t => (f₀ (clamp t)).1
  let S₀ : ℝ → ℝ := fun t => (f₀ (clamp t)).2
  have hI₀_cont : Continuous I₀ := continuous_fst.comp (f₀.continuous.comp hclamp_cont)
  have hS₀_cont : Continuous S₀ := continuous_snd.comp (f₀.continuous.comp hclamp_cont)
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ K,
      |I (c.τ (2 * ψ (φ n)) + t) - I₀ t| < ε ∧ |S (c.τ (2 * ψ (φ n)) + t) - S₀ t| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn t ht => ?_⟩
    have hd := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩) (hN n hn)
    have h1 : (F (φ n) ⟨t, ht⟩).1 = I (c.τ (2 * ψ (φ n)) + t) := rfl
    have h2 : (F (φ n) ⟨t, ht⟩).2 = S (c.τ (2 * ψ (φ n)) + t) := rfl
    have h3 : (f₀ ⟨t, ht⟩).1 = I₀ t := by simp [I₀, hclamp_eq t ht]
    have h4 : (f₀ ⟨t, ht⟩).2 = S₀ t := by simp [S₀, hclamp_eq t ht]
    change max (dist (F (φ n) ⟨t, ht⟩).1 (f₀ ⟨t, ht⟩).1)
      (dist (F (φ n) ⟨t, ht⟩).2 (f₀ ⟨t, ht⟩).2) < ε at hd
    rw [max_lt_iff, h1, h2, h3, h4, Real.dist_eq, Real.dist_eq] at hd
    exact hd
  -- Pointwise convergence of `I_{ψ (φ n)} t → I₀ t` and `S_{ψ (φ n)} t → S₀ t` on `K`.
  have hpt : ∀ t ∈ K,
      Tendsto (fun n => I (c.τ (2 * ψ (φ n)) + t)) atTop (𝓝 (I₀ t)) ∧
      Tendsto (fun n => S (c.τ (2 * ψ (φ n)) + t)) atTop (𝓝 (S₀ t)) := fun t ht => by
    constructor <;> rw [Metric.tendsto_atTop] <;> intro ε hε
    · obtain ⟨N, hN⟩ := (hunif ε hε).exists_forall_of_atTop
      exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn t ht).1⟩
    · obtain ⟨N, hN⟩ := (hunif ε hε).exists_forall_of_atTop
      exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn t ht).2⟩
  -- Evaluation at converging times `s_n → s ∈ K`!
  have heval_lim : ∀ {s_n : ℕ → ℝ} {s : ℝ}, s ∈ K → (∀ n, 0 ≤ s_n n) →
      Tendsto s_n atTop (𝓝 s) →
      Tendsto (fun n => I (c.τ (2 * ψ (φ n)) + s_n n)) atTop (𝓝 (I₀ s)) ∧
      Tendsto (fun n => S (c.τ (2 * ψ (φ n)) + s_n n)) atTop (𝓝 (S₀ s)) := by
    intro s_n s hs hs_nn hs_lim
    constructor <;> rw [Metric.tendsto_atTop] <;> intro ε hε
    · obtain ⟨N₁, hN₁⟩ := (hunif (ε / 2) (by positivity)).exists_forall_of_atTop
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hs_lim (ε / (2 * L_IS)) (by positivity)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have htr := hI_lip (c.τ (2 * ψ (φ n)) + s_n n) (c.τ (2 * ψ (φ n)) + s)
        (add_nonneg (ht_nn _) (hs_nn n)) (add_nonneg (ht_nn _) hs.1)
      have heq : (c.τ (2 * ψ (φ n)) + s_n n) - (c.τ (2 * ψ (φ n)) + s) = s_n n - s := by ring
      rw [heq] at htr
      have hdist : |s_n n - s| < ε / (2 * L_IS) := by
        simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn)
      have hstep1 : |I (c.τ (2 * ψ (φ n)) + s_n n) - I (c.τ (2 * ψ (φ n)) + s)| < ε / 2 := by
        calc _ ≤ L_IS * |s_n n - s| := htr
          _ < L_IS * (ε / (2 * L_IS)) := mul_lt_mul_of_pos_left hdist hL_pos
          _ = ε / 2 := by field_simp [hL_pos.ne']
      calc |I (c.τ (2 * ψ (φ n)) + s_n n) - I₀ s|
          ≤ |I (c.τ (2 * ψ (φ n)) + s_n n) - I (c.τ (2 * ψ (φ n)) + s)| +
            |I (c.τ (2 * ψ (φ n)) + s) - I₀ s| := abs_sub_le _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hstep1 (hN₁ n (le_trans (le_max_left _ _) hn) s hs).1
        _ = ε := add_halves ε
    · obtain ⟨N₁, hN₁⟩ := (hunif (ε / 2) (by positivity)).exists_forall_of_atTop
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hs_lim (ε / (2 * L_IS)) (by positivity)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have htr := hS_lip (c.τ (2 * ψ (φ n)) + s_n n) (c.τ (2 * ψ (φ n)) + s)
        (add_nonneg (ht_nn _) (hs_nn n)) (add_nonneg (ht_nn _) hs.1)
      have heq : (c.τ (2 * ψ (φ n)) + s_n n) - (c.τ (2 * ψ (φ n)) + s) = s_n n - s := by ring
      rw [heq] at htr
      have hdist : |s_n n - s| < ε / (2 * L_IS) := by
        simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn)
      have hstep1 : |S (c.τ (2 * ψ (φ n)) + s_n n) - S (c.τ (2 * ψ (φ n)) + s)| < ε / 2 := by
        calc _ ≤ L_IS * |s_n n - s| := htr
          _ < L_IS * (ε / (2 * L_IS)) := mul_lt_mul_of_pos_left hdist hL_pos
          _ = ε / 2 := by field_simp [hL_pos.ne']
      calc |S (c.τ (2 * ψ (φ n)) + s_n n) - S₀ s|
          ≤ |S (c.τ (2 * ψ (φ n)) + s_n n) - S (c.τ (2 * ψ (φ n)) + s)| +
            |S (c.τ (2 * ψ (φ n)) + s) - S₀ s| := abs_sub_le _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hstep1 (hN₁ n (le_trans (le_max_left _ _) hn) s hs).2
        _ = ε := add_halves ε
  -- Boundary values at `0`, `t₁`, `t₁ + t₂`!
  have h0K : (0 : ℝ) ∈ K := ⟨le_rfl, by linarith⟩
  have ht1K : t₁ ∈ K := ⟨hcT.le.trans ht₁.1, by linarith [ht₁.2]⟩
  have hpK : t₁ + t₂ ∈ K := ⟨by linarith [hcT, ht₁.1, ht₂.1], by linarith [ht₁.2, ht₂.2]⟩
  have hI₀0 : I₀ 0 = m_star := tendsto_nhds_unique
    (show Tendsto (fun n => I (c.τ (2 * ψ (φ n)))) atTop (𝓝 (I₀ 0)) by
      simpa only [add_zero] using (hpt 0 h0K).1)
    (hm_lim.comp (hψ.comp hφ).tendsto_atTop)
  have hS₀0 : S₀ 0 = Ss := tendsto_nhds_unique
    (show Tendsto (fun n => S (c.τ (2 * ψ (φ n)))) atTop (𝓝 (S₀ 0)) by
      simpa only [add_zero] using (hpt 0 h0K).2)
    (tendsto_const_nhds.congr fun n => (c.S_eq (2 * ψ (φ n))).symm)
  have hI₀t1 : I₀ t₁ = M_star := by
    have h1 := (heval_lim ht1K (fun n => (hcT.le.trans (hT_bd (ψ (φ n))).1)) hT1_lim).1
    have h2 : (fun n => I (c.τ (2 * ψ (φ n)) + T1 (ψ (φ n)))) =
        fun n => I (c.τ (2 * ψ (φ n) + 1)) := by ext n; dsimp [T1]; congr 1; ring
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hM_lim.comp (hψ.comp hφ).tendsto_atTop)
  have hS₀t1 : S₀ t₁ = Ss := by
    have h1 := (heval_lim ht1K (fun n => (hcT.le.trans (hT_bd (ψ (φ n))).1)) hT1_lim).2
    have h2 : (fun n => S (c.τ (2 * ψ (φ n)) + T1 (ψ (φ n)))) =
        fun n => S (c.τ (2 * ψ (φ n) + 1)) := by ext n; dsimp [T1]; congr 1; ring
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (c.S_eq _).symm)
  have hI₀p : I₀ (t₁ + t₂) = m_star := by
    have h1 := (heval_lim hpK (fun n => add_nonneg (hcT.le.trans (hT_bd _).1)
      (hcT.le.trans (hT_bd _).2.2.1)) (hT1_lim.add hT2_lim)).1
    have h2 : (fun n => I (c.τ (2 * ψ (φ n)) + (T1 (ψ (φ n)) + T2 (ψ (φ n))))) =
        fun n => I (c.τ (2 * (ψ (φ n) + 1))) := by
      ext n; dsimp [T1, T2]
      have h2k : 2 * (ψ (φ n) + 1) = 2 * ψ (φ n) + 2 := by omega
      rw [h2k]; congr 1; ring
    rw [h2] at h1
    exact tendsto_nhds_unique h1
      (hm_lim.comp ((tendsto_add_atTop_nat 1).comp (hψ.comp hφ).tendsto_atTop))
  have hS₀p : S₀ (t₁ + t₂) = Ss := by
    have h1 := (heval_lim hpK (fun n => add_nonneg (hcT.le.trans (hT_bd _).1)
      (hcT.le.trans (hT_bd _).2.2.1)) (hT1_lim.add hT2_lim)).2
    have h2 : (fun n => S (c.τ (2 * ψ (φ n)) + (T1 (ψ (φ n)) + T2 (ψ (φ n))))) =
        fun n => S (c.τ (2 * ψ (φ n) + 2)) := by ext n; dsimp [T1, T2]; congr 1; ring
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (c.S_eq _).symm)
  -- Monotonicity of `I₀` on `[0, t₁]` and antitonicity on `[t₁, t₁ + t₂]`!
  have hI₀_mono : MonotoneOn I₀ (Icc 0 t₁) := by
    intro a ha b hb hab
    by_cases hbt : b < t₁
    · have hev : ∀ᶠ n in atTop, b < T1 (ψ (φ n)) := hT1_lim.eventually (Ioi_mem_nhds hbt)
      have hle : ∀ᶠ n in atTop, I (c.τ (2 * ψ (φ n)) + a) ≤ I (c.τ (2 * ψ (φ n)) + b) := by
        filter_upwards [hev] with n hn
        exact (strictMonoOn_I_asc h c (ψ (φ n))).monotoneOn
          ⟨by linarith [ha.1], by dsimp [T1] at hn; linarith⟩
          ⟨by linarith [hb.1], by dsimp [T1] at hn; linarith⟩ (by linarith)
      exact le_of_tendsto_of_tendsto (hpt a ⟨ha.1, ha.2.trans ht1K.2⟩).1
        (hpt b ⟨hb.1, hb.2.trans ht1K.2⟩).1 hle
    · have hbeq : b = t₁ := le_antisymm hb.2 (not_lt.mp hbt)
      rw [hbeq]
      by_cases hat : a < t₁
      · rw [hI₀t1]
        have hle : ∀ᶠ n in atTop, I (c.τ (2 * ψ (φ n)) + a) ≤ I (c.τ (2 * ψ (φ n) + 1)) := by
          filter_upwards [hT1_lim.eventually (Ioi_mem_nhds hat)] with n hn
          exact (strictMonoOn_I_asc h c (ψ (φ n))).monotoneOn
            ⟨by linarith [ha.1], by dsimp [T1] at hn; linarith⟩
            ⟨(c.strictMono (by omega : 2 * ψ (φ n) < 2 * ψ (φ n) + 1)).le, le_rfl⟩
            (by dsimp [T1] at hn; linarith)
        exact le_of_tendsto_of_tendsto (hpt a ⟨ha.1, ha.2.trans ht1K.2⟩).1
          (hM_lim.comp (hψ.comp hφ).tendsto_atTop) hle
      · rw [le_antisymm ha.2 (not_lt.mp hat)]
  have hI₀_anti : AntitoneOn I₀ (Icc t₁ (t₁ + t₂)) := by
    intro a ha b hb hab
    by_cases hat : t₁ < a
    · by_cases hbp : b < t₁ + t₂
      · have hev1 : ∀ᶠ n in atTop, T1 (ψ (φ n)) < a := hT1_lim.eventually (Iio_mem_nhds hat)
        have hev2 : ∀ᶠ n in atTop, b < T1 (ψ (φ n)) + T2 (ψ (φ n)) :=
          (hT1_lim.add hT2_lim).eventually (Ioi_mem_nhds hbp)
        have hle : ∀ᶠ n in atTop, I (c.τ (2 * ψ (φ n)) + b) ≤ I (c.τ (2 * ψ (φ n)) + a) := by
          filter_upwards [hev1, hev2] with n hn1 hn2
          exact (strictAntiOn_I_desc h c (ψ (φ n))).antitoneOn
            ⟨by dsimp [T1] at hn1; linarith, by dsimp [T1, T2] at hn2; linarith⟩
            ⟨by dsimp [T1] at hn1; linarith, by dsimp [T1, T2] at hn2; linarith⟩ (by linarith)
        exact le_of_tendsto_of_tendsto (hpt b ⟨ht1K.1.trans hb.1, hb.2.trans hpK.2⟩).1
          (hpt a ⟨ht1K.1.trans ha.1, ha.2.trans hpK.2⟩).1 hle
      · have hbeq : b = t₁ + t₂ := le_antisymm hb.2 (not_lt.mp hbp)
        rw [hbeq, hI₀p]
        have hev1 : ∀ᶠ n in atTop, T1 (ψ (φ n)) < a := hT1_lim.eventually (Iio_mem_nhds hat)
        by_cases hap : a < t₁ + t₂
        · have hev2' : ∀ᶠ n in atTop, a < T1 (ψ (φ n)) + T2 (ψ (φ n)) :=
            (hT1_lim.add hT2_lim).eventually (Ioi_mem_nhds hap)
          have hle : ∀ᶠ n in atTop,
              I (c.τ (2 * (ψ (φ n) + 1))) ≤ I (c.τ (2 * ψ (φ n)) + a) := by
            filter_upwards [hev1, hev2'] with n hn1 hn2
            have h2k : 2 * (ψ (φ n) + 1) = 2 * ψ (φ n) + 2 := by omega
            rw [h2k]
            exact (strictAntiOn_I_desc h c (ψ (φ n))).antitoneOn
              ⟨by dsimp [T1] at hn1; linarith, by dsimp [T1, T2] at hn2; linarith⟩
              ⟨(c.strictMono (by omega : 2 * ψ (φ n) + 1 < 2 * ψ (φ n) + 2)).le, le_rfl⟩
              (by dsimp [T1, T2] at hn2; linarith)
          exact le_of_tendsto_of_tendsto
            (hm_lim.comp ((tendsto_add_atTop_nat 1).comp (hψ.comp hφ).tendsto_atTop))
            (hpt a ⟨ht1K.1.trans ha.1, ha.2.trans hpK.2⟩).1 hle
        · rw [le_antisymm ha.2 (not_lt.mp hap), hI₀p]
    · have haeq : a = t₁ := le_antisymm (not_lt.mp hat) ha.1
      rw [haeq, hI₀t1]
      by_cases hbt : t₁ < b
      · by_cases hbp : b < t₁ + t₂
        · have hev1 : ∀ᶠ n in atTop, T1 (ψ (φ n)) < b := hT1_lim.eventually (Iio_mem_nhds hbt)
          have hev2 : ∀ᶠ n in atTop, b < T1 (ψ (φ n)) + T2 (ψ (φ n)) :=
            (hT1_lim.add hT2_lim).eventually (Ioi_mem_nhds hbp)
          have hle : ∀ᶠ n in atTop, I (c.τ (2 * ψ (φ n)) + b) ≤ I (c.τ (2 * ψ (φ n) + 1)) := by
            filter_upwards [hev1, hev2] with n hn1 hn2
            exact (strictAntiOn_I_desc h c (ψ (φ n))).antitoneOn
              ⟨le_rfl, (c.strictMono (by omega : 2 * ψ (φ n) + 1 < 2 * ψ (φ n) + 2)).le⟩
              ⟨by dsimp [T1] at hn1; linarith, by dsimp [T1, T2] at hn2; linarith⟩
              (by dsimp [T1] at hn1; linarith)
          exact le_of_tendsto_of_tendsto (hpt b ⟨ht1K.1.trans hb.1, hb.2.trans hpK.2⟩).1
            (hM_lim.comp (hψ.comp hφ).tendsto_atTop) hle
        · rw [le_antisymm hb.2 (not_lt.mp hbp), hI₀p]; exact hmM.le
      · rw [le_antisymm (not_lt.mp hbt) hb.1, hI₀t1]
  -- Closed domain bounds on `[0, t₁ + t₂]`!
  have hbd : ∀ t ∈ Icc 0 (t₁ + t₂),
      0 ≤ I₀ t ∧ I₀ t ≤ 1 ∧ 0 ≤ S₀ t ∧ S₀ t ≤ 1 ∧ I₀ t + S₀ t ≤ 1 := by
    intro t ht
    have htK : t ∈ K := ⟨ht.1, ht.2.trans hpK.2⟩
    have h1 := (hpt t htK).1; have h2 := (hpt t htK).2
    refine ⟨ge_of_tendsto' h1 fun n => (h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ
      (φ n))) ht.1)).1.le,
      le_of_tendsto' h1 fun n => by
        have hd := h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ (φ n))) ht.1)
        exact le_of_lt (by linarith [hd.2.1, hd.2.2]),
      ge_of_tendsto' h2 fun n => (h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ
        (φ n))) ht.1)).2.1.le,
      le_of_tendsto' h2 fun n => by
        have hd := h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ (φ n))) ht.1)
        exact le_of_lt (by linarith [hd.1, hd.2.2]),
      le_of_tendsto' (h1.add h2) fun n =>
        (h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ (φ n))) ht.1)).2.2⟩
  -- ODE on `Ioo 0 t₁` via integral convergence!
  have hv_asc_cont : Continuous (ascBranch P ν_star) :=
    ascBranch_continuous P hνs.1 (fun α hα => (hνs.2 α hα).1)
  have hv_desc_cont : Continuous (descBranch P ν_hi) :=
    descBranch_continuous P hνh.1 (fun α hα => (hνh.2 α hα).1)
  have hode_asc : ∀ t ∈ Ioo 0 t₁,
      HasDerivAt I₀ (P.β * I₀ t * S₀ t - P.δ * I₀ t) t ∧
      HasDerivAt S₀ (-(P.β * I₀ t * S₀ t) - ascBranch P ν_star (I₀ t) * S₀ t -
        P.μ * S₀ t + P.μ) t := by
    -- Show `I₀ x - I₀ 0 = ∫ u in 0..x, ...` and `S₀ x - S₀ 0 = ∫ u in 0..x, ...` for all `x ∈ [0,
    -- t₁)`.
    have hint_eq : ∀ x ∈ Ico (0 : ℝ) t₁,
        I₀ x - I₀ 0 = ∫ u in (0 : ℝ)..x, (P.β * I₀ u * S₀ u - P.δ * I₀ u) ∧
        S₀ x - S₀ 0 = ∫ u in (0 : ℝ)..x,
          (-(P.β * I₀ u * S₀ u) - ascBranch P ν_star (I₀ u) * S₀ u - P.μ * S₀ u + P.μ) := by
      intro x hx
      have hxK : x ∈ K := ⟨hx.1, hx.2.le.trans ht1K.2⟩
      have hev : ∀ᶠ n in atTop, x < T1 (ψ (φ n)) := hT1_lim.eventually (Ioi_mem_nhds hx.2)
      -- Integral identities for each large `n`:
      have hn_eq : ∀ᶠ n in atTop,
          I (c.τ (2 * ψ (φ n)) + x) - I (c.τ (2 * ψ (φ n))) =
            ∫ u in (0 : ℝ)..x,
              (P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u) -
                P.δ * I (c.τ (2 * ψ (φ n)) + u)) ∧
          S (c.τ (2 * ψ (φ n)) + x) - S (c.τ (2 * ψ (φ n))) =
            ∫ u in (0 : ℝ)..x,
              (-(P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u)) -
                ascBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n))))
                  (I (c.τ (2 * ψ (φ n)) + u)) * S (c.τ (2 * ψ (φ n)) + u) -
                P.μ * S (c.τ (2 * ψ (φ n)) + u) + P.μ) := by
        filter_upwards [hev] with n hn
        set tn := c.τ (2 * ψ (φ n))
        have htn_nn : 0 ≤ tn := ht_nn _
        have hIc : ContinuousOn (fun u => I (tn + u)) (Icc 0 x) :=
          (continuousOn_I_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
            fun u hu => add_nonneg htn_nn hu.1
        have hSc : ContinuousOn (fun u => S (tn + u)) (Icc 0 x) :=
          (continuousOn_S_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
            fun u hu => add_nonneg htn_nn hu.1
        have hmono_n := strictMonoOn_I_asc h c (ψ (φ n))
        have hv_eq_n : ∀ u ∈ Icc (0 : ℝ) x, preisach P.q P.vNat ν I (tn + u) =
            ascBranch P (fun α => relay I α (ν α) tn) (I (tn + u)) := by
          intro u hu; unfold preisach ascBranch; congr 1
          refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
          rw [relay_of_monotoneOn hα.2.1 htn_nn (by linarith [hu.1])
            (hmono_n.monotoneOn.mono (Icc_subset_Icc_right (by dsimp [T1] at hn; linarith [hu.2])))]
        have hv_c_n : Continuous (ascBranch P (fun α => relay I α (ν α) tn)) :=
          ascBranch_continuous P (aemeasurable_relay h.initialState.1 tn)
            (fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1)
        constructor
        · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun u => I (tn + u))
            (f' := fun u => P.β * I (tn + u) * S (tn + u) - P.δ * I (tn + u)) hx.1 hIc
            (fun u hu => by
              have h1 := ((h.hasDerivWithinAt_I (tn + u) (add_nonneg htn_nn hu.1.le)).hasDerivAt
                (Ici_mem_nhds (by linarith [htn_nn, hu.1]))).comp u
                  ((hasDerivAt_id' u).const_add tn)
              simpa only [mul_one, Function.comp_def] using h1)
            ((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_sub
              (continuousOn_const.fun_mul hIc)).mono
                (by rw [uIcc_of_le hx.1]) |>.intervalIntegrable)
          simpa only [add_zero] using hftc.symm
        · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun u => S (tn + u))
            (f' := fun u => -(P.β * I (tn + u) * S (tn + u)) -
              ascBranch P (fun α => relay I α (ν α) tn) (I (tn + u)) * S (tn + u) -
              P.μ * S (tn + u) + P.μ) hx.1 hSc
            (fun u hu => by
              have h1 := ((h.hasDerivWithinAt_S (tn + u) (add_nonneg htn_nn hu.1.le)).hasDerivAt
                (Ici_mem_nhds (by linarith [htn_nn, hu.1]))).comp u
                  ((hasDerivAt_id' u).const_add tn)
              rw [hv_eq_n u ⟨hu.1.le, hu.2.le⟩] at h1
              simpa only [mul_one, Function.comp_def] using h1)
            ((((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_neg.fun_sub
              ((hv_c_n.continuousOn.comp hIc (mapsTo_univ _ _)).fun_mul hSc)).fun_sub
              (continuousOn_const.fun_mul hSc)).fun_add continuousOn_const).mono
              (by rw [uIcc_of_le hx.1]) |>.intervalIntegrable)
          simpa only [add_zero] using hftc.symm
      -- Pass both integrals to the limit via dominated convergence!
      have hlim_I : Tendsto (fun n => ∫ u in (0 : ℝ)..x,
          (P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u) -
            P.δ * I (c.τ (2 * ψ (φ n)) + u))) atTop
          (𝓝 (∫ u in (0 : ℝ)..x, (P.β * I₀ u * S₀ u - P.δ * I₀ u))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => L_IS) ?_ ?_ intervalIntegrable_const ?_
        · exact Eventually.of_forall fun n => by
            have hIc : ContinuousOn (fun u => I (c.τ (2 * ψ (φ n)) + u)) (uIcc 0 x) :=
              (continuousOn_I_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
                fun u hu => add_nonneg (ht_nn _) (uIcc_of_le hx.1 ▸ hu).1
            have hSc : ContinuousOn (fun u => S (c.τ (2 * ψ (φ n)) + u)) (uIcc 0 x) :=
              (continuousOn_S_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
                fun u hu => add_nonneg (ht_nn _) (uIcc_of_le hx.1 ▸ hu).1
            exact ((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_sub
              (continuousOn_const.fun_mul hIc)).mono
              (by rw [uIoc_of_le hx.1,
                uIcc_of_le hx.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
              measurableSet_uIoc
        · exact Eventually.of_forall fun n => Eventually.of_forall fun u hu => by
            rw [uIoc_of_le hx.1] at hu
            have hd := h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ (φ n))) hu.1.le)
            have hI1 : I (c.τ (2 * ψ (φ n)) + u) ≤ 1 := by linarith [hd.2.1, hd.2.2]
            have hS1 : S (c.τ (2 * ψ (φ n)) + u) ≤ 1 := by linarith [hd.1, hd.2.2]
            have hIS1 : I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u) ≤ 1 := by
              nlinarith [hd.1, hd.2.1, hI1, hS1]
            rw [Real.norm_eq_abs]
            calc |P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u) -
                  P.δ * I (c.τ (2 * ψ (φ n)) + u)|
                ≤ |P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u)| +
                  |P.δ * I (c.τ (2 * ψ (φ n)) + u)| := abs_sub _ _
              _ = P.β * (I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u)) +
                  P.δ * I (c.τ (2 * ψ (φ n)) + u) := by
                    rw [mul_assoc, abs_mul, abs_of_pos hβ, abs_of_pos (mul_pos hd.1 hd.2.1),
                      abs_mul, abs_of_pos hδ, abs_of_pos hd.1]
              _ ≤ P.β * 1 + P.δ * 1 := by nlinarith [hβ, hδ, hI1, hIS1]
              _ ≤ L_IS := by dsimp [L_IS]; linarith
        · refine Eventually.of_forall fun u hu => ?_
          rw [uIoc_of_le hx.1] at hu
          have huK : u ∈ K := ⟨hu.1.le, hu.2.trans hxK.2⟩
          exact ((tendsto_const_nhds.mul (hpt u huK).1).mul (hpt u huK).2).sub
            (tendsto_const_nhds.mul (hpt u huK).1)
      have hlim_S : Tendsto (fun n => ∫ u in (0 : ℝ)..x,
          (-(P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u)) -
            ascBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n))))
              (I (c.τ (2 * ψ (φ n)) + u)) * S (c.τ (2 * ψ (φ n)) + u) -
            P.μ * S (c.τ (2 * ψ (φ n)) + u) + P.μ)) atTop
          (𝓝 (∫ u in (0 : ℝ)..x,
            (-(P.β * I₀ u * S₀ u) - ascBranch P ν_star (I₀ u) * S₀ u - P.μ * S₀ u + P.μ))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => L_IS) ?_ ?_ intervalIntegrable_const ?_
        · exact Eventually.of_forall fun n => by
            have hIc : ContinuousOn (fun u => I (c.τ (2 * ψ (φ n)) + u)) (uIcc 0 x) :=
              (continuousOn_I_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
                fun u hu => add_nonneg (ht_nn _) (uIcc_of_le hx.1 ▸ hu).1
            have hSc : ContinuousOn (fun u => S (c.τ (2 * ψ (φ n)) + u)) (uIcc 0 x) :=
              (continuousOn_S_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
                fun u hu => add_nonneg (ht_nn _) (uIcc_of_le hx.1 ▸ hu).1
            have hv_c := ascBranch_continuous P
              (aemeasurable_relay (I := I) h.initialState.1 (c.τ (2 * ψ (φ n))))
              (fun α hα => relay_eq_zero_or_eq_one (I := I) (α := α) (t := c.τ (2 * ψ (φ n)))
                (h.initialState.2 α hα).1)
            exact ((((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_neg.fun_sub
              ((hv_c.continuousOn.comp hIc (mapsTo_univ _ _)).fun_mul hSc)).fun_sub
              (continuousOn_const.fun_mul hSc)).fun_add continuousOn_const).mono
              (by rw [uIoc_of_le hx.1,
                uIcc_of_le hx.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
              measurableSet_uIoc
        · exact Eventually.of_forall fun n => Eventually.of_forall fun u hu => by
            rw [uIoc_of_le hx.1] at hu
            set tn := c.τ (2 * ψ (φ n))
            have hd := h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ (φ n))) hu.1.le)
            have hvb := ascBranch_bounds P (aemeasurable_relay (I := I) h.initialState.1 tn)
              (fun α hα => relay_eq_zero_or_eq_one (I := I) (α := α) (t := tn)
                (h.initialState.2 α hα).1) (I (tn + u))
            exact (abs_branch_rhsS_le P hd.1 hd.2.1 hd.2.2 hvb.1 hvb.2).trans
              (by dsimp [L_IS]; linarith)
        · refine Eventually.of_forall fun u hu => ?_
          rw [uIoc_of_le hx.1] at hu
          have huK : u ∈ K := ⟨hu.1.le, hu.2.trans hxK.2⟩
          have hv_pt : Tendsto (fun n => ascBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n))))
              (I (c.τ (2 * ψ (φ n)) + u))) atTop (𝓝 (ascBranch P ν_star (I₀ u))) := by
            rw [Metric.tendsto_atTop]; intro ε hε
            obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
              ((hasc_lim (I₀ u)).comp (hψ.comp hφ).tendsto_atTop) (ε / 2) (by positivity)
            obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hpt u huK).1 (ε / (2 * P.qMax))
              (by positivity)
            refine ⟨max N₁ N₂, fun n hn => ?_⟩
            rw [Real.dist_eq]
            have hlip : |ascBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n))))
                (I (c.τ (2 * ψ (φ n)) + u)) -
                ascBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n)))) (I₀ u)| ≤
                P.qMax * |I (c.τ (2 * ψ (φ n)) + u) - I₀ u| := by
              have hm := aemeasurable_relay (I := I) h.initialState.1 (c.τ (2 * ψ (φ n)))
              have h01 : ∀ α ∈ plane, relay I α (ν α) (c.τ (2 * ψ (φ n))) = 0 ∨
                  relay I α (ν α) (c.τ (2 * ψ (φ n))) = 1 :=
                fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
              rcases le_or_gt (I₀ u) (I (c.τ (2 * ψ (φ n)) + u)) with hle | hgt
              · have hl := ascBranch_mono_and_lip P hm h01 hle
                rw [abs_of_nonneg (sub_nonneg.mpr hl.1), abs_of_nonneg (sub_nonneg.mpr hle)]
                exact hl.2
              · have hl := ascBranch_mono_and_lip P hm h01 hgt.le
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl.1),
                  abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
                exact hl.2
            have hd2 : |I (c.τ (2 * ψ (φ n)) + u) - I₀ u| < ε / (2 * P.qMax) := by
              simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn)
            have hd1 : |ascBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n)))) (I₀ u) -
                ascBranch P ν_star (I₀ u)| < ε / 2 := by
              simpa [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn)
            have hstep : P.qMax * |I (c.τ (2 * ψ (φ n)) + u) - I₀ u| < ε / 2 := by
              calc _ < P.qMax * (ε / (2 * P.qMax)) := mul_lt_mul_of_pos_left hd2 hqM
                _ = ε / 2 := by field_simp [hqM.ne']
            linarith [abs_sub_le
              (ascBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n)))) (I (c.τ (2 * ψ (φ n)) +
                u)))
              (ascBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n)))) (I₀ u))
              (ascBranch P ν_star (I₀ u))]
          exact ((((tendsto_const_nhds.mul (hpt u huK).1).mul (hpt u huK).2).neg.sub
            (hv_pt.mul (hpt u huK).2)).sub (tendsto_const_nhds.mul (hpt u huK).2)).add
            tendsto_const_nhds
      have hLHS_I : Tendsto (fun n => I (c.τ (2 * ψ (φ n)) + x) - I (c.τ (2 * ψ (φ n)))) atTop
          (𝓝 (I₀ x - I₀ 0)) := by
        simpa using (hpt x hxK).1.sub (hpt 0 h0K).1
      have hLHS_S : Tendsto (fun n => S (c.τ (2 * ψ (φ n)) + x) - S (c.τ (2 * ψ (φ n)))) atTop
          (𝓝 (S₀ x - S₀ 0)) := by
        simpa using (hpt x hxK).2.sub (hpt 0 h0K).2
      exact ⟨tendsto_nhds_unique hLHS_I (hlim_I.congr' (hn_eq.mono fun _ h => h.1.symm)),
        tendsto_nhds_unique hLHS_S (hlim_S.congr' (hn_eq.mono fun _ h => h.2.symm))⟩
    intro t ht
    have hcontI : Continuous (fun u => P.β * I₀ u * S₀ u - P.δ * I₀ u) :=
      ((continuous_const.mul hI₀_cont).mul hS₀_cont).sub (continuous_const.mul hI₀_cont)
    have hcontS : Continuous (fun u =>
        -(P.β * I₀ u * S₀ u) - ascBranch P ν_star (I₀ u) * S₀ u - P.μ * S₀ u + P.μ) :=
      ((((continuous_const.mul hI₀_cont).mul hS₀_cont).neg.sub
        ((hv_asc_cont.comp hI₀_cont).mul hS₀_cont)).sub
        (continuous_const.mul hS₀_cont)).add continuous_const
    constructor
    · have h1 := (intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t)
        (hcontI.intervalIntegrable 0 t) (hcontI.stronglyMeasurableAtFilter volume (𝓝 t))
        hcontI.continuousAt).const_add (I₀ 0)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      linarith [(hint_eq x ⟨hx.1.le, hx.2⟩).1]
    · have h1 := (intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t)
        (hcontS.intervalIntegrable 0 t) (hcontS.stronglyMeasurableAtFilter volume (𝓝 t))
        hcontS.continuousAt).const_add (S₀ 0)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      linarith [(hint_eq x ⟨hx.1.le, hx.2⟩).2]
  -- Symmetric ODE on `Ioo t₁ (t₁ + t₂)` via integral convergence from `a = (t₁ + t) / 2`!
  have hode_desc : ∀ t ∈ Ioo t₁ (t₁ + t₂),
      HasDerivAt I₀ (P.β * I₀ t * S₀ t - P.δ * I₀ t) t ∧
      HasDerivAt S₀ (-(P.β * I₀ t * S₀ t) - descBranch P ν_hi (I₀ t) * S₀ t -
        P.μ * S₀ t + P.μ) t := by
    intro t ht
    set a := (t₁ + t) / 2
    have ha_gt : t₁ < a := by dsimp [a]; linarith [ht.1]
    have ha_lt : a < t := by dsimp [a]; linarith [ht.1]
    have hint_eq : ∀ x ∈ Ico a (t₁ + t₂),
        I₀ x - I₀ a = ∫ u in a..x, (P.β * I₀ u * S₀ u - P.δ * I₀ u) ∧
        S₀ x - S₀ a = ∫ u in a..x,
          (-(P.β * I₀ u * S₀ u) - descBranch P ν_hi (I₀ u) * S₀ u - P.μ * S₀ u + P.μ) := by
      intro x hx
      have haK : a ∈ K := ⟨by linarith [ht1K.1, ha_gt], by linarith [ht.2, hpK.2, ha_lt]⟩
      have hxK : x ∈ K := ⟨haK.1.trans hx.1, hx.2.le.trans hpK.2⟩
      have hev1 : ∀ᶠ n in atTop, T1 (ψ (φ n)) < a := hT1_lim.eventually (Iio_mem_nhds ha_gt)
      have hev2 : ∀ᶠ n in atTop, x < T1 (ψ (φ n)) + T2 (ψ (φ n)) :=
        (hT1_lim.add hT2_lim).eventually (Ioi_mem_nhds hx.2)
      have hn_eq : ∀ᶠ n in atTop,
          I (c.τ (2 * ψ (φ n)) + x) - I (c.τ (2 * ψ (φ n)) + a) =
            ∫ u in a..x,
              (P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u) -
                P.δ * I (c.τ (2 * ψ (φ n)) + u)) ∧
          S (c.τ (2 * ψ (φ n)) + x) - S (c.τ (2 * ψ (φ n)) + a) =
            ∫ u in a..x,
              (-(P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u)) -
                descBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n) + 1)))
                  (I (c.τ (2 * ψ (φ n)) + u)) * S (c.τ (2 * ψ (φ n)) + u) -
                P.μ * S (c.τ (2 * ψ (φ n)) + u) + P.μ) := by
        filter_upwards [hev1, hev2] with n hn1 hn2
        set tn := c.τ (2 * ψ (φ n)); set tn1 := c.τ (2 * ψ (φ n) + 1)
        have htn_nn : 0 ≤ tn := ht_nn _; have htn1_nn : 0 ≤ tn1 := ht_nn _
        have hIc : ContinuousOn (fun u => I (tn + u)) (Icc a x) :=
          (continuousOn_I_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
            fun u hu => add_nonneg htn_nn (haK.1.trans hu.1)
        have hSc : ContinuousOn (fun u => S (tn + u)) (Icc a x) :=
          (continuousOn_S_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
            fun u hu => add_nonneg htn_nn (haK.1.trans hu.1)
        have hanti_n := strictAntiOn_I_desc h c (ψ (φ n))
        have hv_eq_n : ∀ u ∈ Icc a x, preisach P.q P.vNat ν I (tn + u) =
            descBranch P (fun α => relay I α (ν α) tn1) (I (tn + u)) := by
          intro u hu; unfold preisach descBranch; congr 1
          refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
          rw [relay_of_antitoneOn hα.2.1 htn1_nn (by dsimp [T1] at hn1; linarith [hu.1])
            (hanti_n.antitoneOn.mono (Icc_subset_Icc_right
              (by dsimp [T1, T2] at hn2; linarith [hu.2])))]
        have hv_c_n : Continuous (descBranch P (fun α => relay I α (ν α) tn1)) :=
          descBranch_continuous P (aemeasurable_relay h.initialState.1 tn1)
            (fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1)
        constructor
        · symm
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun u => I (tn + u))
            (f' := fun u => P.β * I (tn + u) * S (tn + u) - P.δ * I (tn + u)) hx.1 hIc (fun u hu =>
              ?_) ?_
          · have h1 := ((h.hasDerivWithinAt_I (tn + u)
              (add_nonneg htn_nn (haK.1.trans hu.1.le))).hasDerivAt
              (Ici_mem_nhds (by linarith [htn_nn, ht₁, ha_gt, hu.1]))).comp u
              ((hasDerivAt_id' u).const_add tn)
            simpa only [mul_one, Function.comp_def] using h1
          · exact (((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_sub
              (continuousOn_const.fun_mul hIc)).mono (by rw [uIcc_of_le hx.1]) |>.intervalIntegrable
        · symm
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun u => S (tn + u))
            (f' := fun u => -(P.β * I (tn + u) * S (tn + u)) -
              descBranch P (fun α => relay I α (ν α) tn1) (I (tn + u)) * S (tn + u) -
              P.μ * S (tn + u) + P.μ) hx.1 hSc (fun u hu => ?_) ?_
          · have h1 := ((h.hasDerivWithinAt_S (tn + u)
              (add_nonneg htn_nn (haK.1.trans hu.1.le))).hasDerivAt
              (Ici_mem_nhds (by linarith [htn_nn, ht₁, ha_gt, hu.1]))).comp u
              ((hasDerivAt_id' u).const_add tn)
            rw [hv_eq_n u ⟨hu.1.le, hu.2.le⟩] at h1
            simpa only [mul_one, Function.comp_def] using h1
          · exact (((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_neg.fun_sub
              ((hv_c_n.continuousOn.comp hIc (mapsTo_univ _ _)).fun_mul hSc)).fun_sub
              (continuousOn_const.fun_mul hSc)).fun_add continuousOn_const).mono
              (by rw [uIcc_of_le hx.1]) |>.intervalIntegrable
      have hlim_I : Tendsto (fun n => ∫ u in a..x,
          (P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u) -
            P.δ * I (c.τ (2 * ψ (φ n)) + u))) atTop
          (𝓝 (∫ u in a..x, (P.β * I₀ u * S₀ u - P.δ * I₀ u))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => L_IS) ?_ ?_ intervalIntegrable_const ?_
        · exact Eventually.of_forall fun n => by
            have hIc : ContinuousOn (fun u => I (c.τ (2 * ψ (φ n)) + u)) (uIcc a x) :=
              (continuousOn_I_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
                fun u hu => add_nonneg (ht_nn _) (haK.1.trans (uIcc_of_le hx.1 ▸ hu).1)
            have hSc : ContinuousOn (fun u => S (c.τ (2 * ψ (φ n)) + u)) (uIcc a x) :=
              (continuousOn_S_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
                fun u hu => add_nonneg (ht_nn _) (haK.1.trans (uIcc_of_le hx.1 ▸ hu).1)
            exact ((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_sub
              (continuousOn_const.fun_mul hIc)).mono
              (by rw [uIoc_of_le hx.1,
                uIcc_of_le hx.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
              measurableSet_uIoc
        · exact Eventually.of_forall fun n => Eventually.of_forall fun u hu => by
            rw [uIoc_of_le hx.1] at hu
            have hd := h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ (φ n)))
              (haK.1.trans hu.1.le))
            have hI1 : I (c.τ (2 * ψ (φ n)) + u) ≤ 1 := by linarith [hd.2.1, hd.2.2]
            have hS1 : S (c.τ (2 * ψ (φ n)) + u) ≤ 1 := by linarith [hd.1, hd.2.2]
            have hIS1 : I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u) ≤ 1 := by
              nlinarith [hd.1, hd.2.1, hI1, hS1]
            rw [Real.norm_eq_abs]
            calc |P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u) -
                  P.δ * I (c.τ (2 * ψ (φ n)) + u)|
                ≤ |P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u)| +
                  |P.δ * I (c.τ (2 * ψ (φ n)) + u)| := abs_sub _ _
              _ = P.β * (I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u)) +
                  P.δ * I (c.τ (2 * ψ (φ n)) + u) := by
                    rw [mul_assoc, abs_mul, abs_of_pos hβ, abs_of_pos (mul_pos hd.1 hd.2.1),
                      abs_mul, abs_of_pos hδ, abs_of_pos hd.1]
              _ ≤ P.β * 1 + P.δ * 1 := by nlinarith [hβ, hδ, hI1, hIS1]
              _ ≤ L_IS := by dsimp [L_IS]; linarith
        · refine Eventually.of_forall fun u hu => ?_
          rw [uIoc_of_le hx.1] at hu
          have huK : u ∈ K := ⟨haK.1.trans hu.1.le, hu.2.trans hxK.2⟩
          exact ((tendsto_const_nhds.mul (hpt u huK).1).mul (hpt u huK).2).sub
            (tendsto_const_nhds.mul (hpt u huK).1)
      have hlim_S : Tendsto (fun n => ∫ u in a..x,
          (-(P.β * I (c.τ (2 * ψ (φ n)) + u) * S (c.τ (2 * ψ (φ n)) + u)) -
            descBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n) + 1)))
              (I (c.τ (2 * ψ (φ n)) + u)) * S (c.τ (2 * ψ (φ n)) + u) -
            P.μ * S (c.τ (2 * ψ (φ n)) + u) + P.μ)) atTop
          (𝓝 (∫ u in a..x,
            (-(P.β * I₀ u * S₀ u) - descBranch P ν_hi (I₀ u) * S₀ u - P.μ * S₀ u + P.μ))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => L_IS) ?_ ?_ intervalIntegrable_const ?_
        · exact Eventually.of_forall fun n => by
            have hIc : ContinuousOn (fun u => I (c.τ (2 * ψ (φ n)) + u)) (uIcc a x) :=
              (continuousOn_I_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
                fun u hu => add_nonneg (ht_nn _) (haK.1.trans (uIcc_of_le hx.1 ▸ hu).1)
            have hSc : ContinuousOn (fun u => S (c.τ (2 * ψ (φ n)) + u)) (uIcc a x) :=
              (continuousOn_S_of_isSolution h).comp (continuousOn_const.add continuousOn_id)
                fun u hu => add_nonneg (ht_nn _) (haK.1.trans (uIcc_of_le hx.1 ▸ hu).1)
            have hv_c := descBranch_continuous P
              (aemeasurable_relay (I := I) h.initialState.1 (c.τ (2 * ψ (φ n) + 1)))
              (fun α hα => relay_eq_zero_or_eq_one (I := I) (α := α) (t := c.τ (2 * ψ (φ n) + 1))
                (h.initialState.2 α hα).1)
            exact ((((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_neg.fun_sub
              ((hv_c.continuousOn.comp hIc (mapsTo_univ _ _)).fun_mul hSc)).fun_sub
              (continuousOn_const.fun_mul hSc)).fun_add continuousOn_const).mono
              (by rw [uIoc_of_le hx.1,
                uIcc_of_le hx.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
              measurableSet_uIoc
        · exact Eventually.of_forall fun n => Eventually.of_forall fun u hu => by
            rw [uIoc_of_le hx.1] at hu
            set tn := c.τ (2 * ψ (φ n)); set tn1 := c.τ (2 * ψ (φ n) + 1)
            have hd := h.mem_domain_of_nonneg (add_nonneg (ht_nn (2 * ψ (φ n)))
              (haK.1.trans hu.1.le))
            have hvb := descBranch_bounds P (aemeasurable_relay (I := I) h.initialState.1 tn1)
              (fun α hα => relay_eq_zero_or_eq_one (I := I) (α := α) (t := tn1)
                (h.initialState.2 α hα).1) (I (tn + u))
            exact (abs_branch_rhsS_le P hd.1 hd.2.1 hd.2.2 hvb.1 hvb.2).trans
              (by dsimp [L_IS]; linarith)
        · refine Eventually.of_forall fun u hu => ?_
          rw [uIoc_of_le hx.1] at hu
          have huK : u ∈ K := ⟨haK.1.trans hu.1.le, hu.2.trans hxK.2⟩
          have hv_pt : Tendsto (fun n => descBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n) +
            1)))
              (I (c.τ (2 * ψ (φ n)) + u))) atTop (𝓝 (descBranch P ν_hi (I₀ u))) := by
            rw [Metric.tendsto_atTop]; intro ε hε
            obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
              ((hdesc_lim (I₀ u)).comp (hψ.comp hφ).tendsto_atTop) (ε / 2) (by positivity)
            obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hpt u huK).1 (ε / (2 * P.qMax))
              (by positivity)
            refine ⟨max N₁ N₂, fun n hn => ?_⟩
            rw [Real.dist_eq]
            have hlip : |descBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n) + 1)))
                (I (c.τ (2 * ψ (φ n)) + u)) -
                descBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n) + 1))) (I₀ u)| ≤
                P.qMax * |I (c.τ (2 * ψ (φ n)) + u) - I₀ u| := by
              have hm := aemeasurable_relay (I := I) h.initialState.1 (c.τ (2 * ψ (φ n) + 1))
              have h01 : ∀ α ∈ plane, relay I α (ν α) (c.τ (2 * ψ (φ n) + 1)) = 0 ∨
                  relay I α (ν α) (c.τ (2 * ψ (φ n) + 1)) = 1 :=
                fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
              rcases le_or_gt (I₀ u) (I (c.τ (2 * ψ (φ n)) + u)) with hle | hgt
              · have hl := descBranch_mono_and_lip P hm h01 hle
                rw [abs_of_nonneg (sub_nonneg.mpr hl.1), abs_of_nonneg (sub_nonneg.mpr hle)]
                exact hl.2
              · have hl := descBranch_mono_and_lip P hm h01 hgt.le
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl.1),
                  abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
                exact hl.2
            have hd2 : |I (c.τ (2 * ψ (φ n)) + u) - I₀ u| < ε / (2 * P.qMax) := by
              simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn)
            have hd1 : |descBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n) + 1))) (I₀ u) -
                descBranch P ν_hi (I₀ u)| < ε / 2 := by
              simpa [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn)
            have hstep : P.qMax * |I (c.τ (2 * ψ (φ n)) + u) - I₀ u| < ε / 2 := by
              calc _ < P.qMax * (ε / (2 * P.qMax)) := mul_lt_mul_of_pos_left hd2 hqM
                _ = ε / 2 := by field_simp [hqM.ne']
            linarith [abs_sub_le
              (descBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n) + 1))) (I (c.τ (2 * ψ
                (φ n)) + u)))
              (descBranch P (fun α => relay I α (ν α) (c.τ (2 * ψ (φ n) + 1))) (I₀ u))
              (descBranch P ν_hi (I₀ u))]
          exact ((((tendsto_const_nhds.mul (hpt u huK).1).mul (hpt u huK).2).neg.sub
            (hv_pt.mul (hpt u huK).2)).sub (tendsto_const_nhds.mul (hpt u huK).2)).add
            tendsto_const_nhds
      have hLHS_I : Tendsto (fun n => I (c.τ (2 * ψ (φ n)) + x) - I (c.τ (2 * ψ (φ n)) + a)) atTop
          (𝓝 (I₀ x - I₀ a)) := (hpt x hxK).1.sub (hpt a haK).1
      have hLHS_S : Tendsto (fun n => S (c.τ (2 * ψ (φ n)) + x) - S (c.τ (2 * ψ (φ n)) + a)) atTop
          (𝓝 (S₀ x - S₀ a)) := (hpt x hxK).2.sub (hpt a haK).2
      exact ⟨tendsto_nhds_unique hLHS_I (hlim_I.congr' (hn_eq.mono fun _ h => h.1.symm)),
        tendsto_nhds_unique hLHS_S (hlim_S.congr' (hn_eq.mono fun _ h => h.2.symm))⟩
    have hcontI : Continuous (fun u => P.β * I₀ u * S₀ u - P.δ * I₀ u) :=
      ((continuous_const.mul hI₀_cont).mul hS₀_cont).sub (continuous_const.mul hI₀_cont)
    have hcontS : Continuous (fun u =>
        -(P.β * I₀ u * S₀ u) - descBranch P ν_hi (I₀ u) * S₀ u - P.μ * S₀ u + P.μ) :=
      ((((continuous_const.mul hI₀_cont).mul hS₀_cont).neg.sub
        ((hv_desc_cont.comp hI₀_cont).mul hS₀_cont)).sub
        (continuous_const.mul hS₀_cont)).add continuous_const
    constructor
    · have h1 := (intervalIntegral.integral_hasDerivAt_right (a := a) (b := t)
        (hcontI.intervalIntegrable a t) (hcontI.stronglyMeasurableAtFilter volume (𝓝 t))
        hcontI.continuousAt).const_add (I₀ a)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ha_lt ht.2] with x hx
      linarith [(hint_eq x ⟨hx.1.le, hx.2⟩).1]
    · have h1 := (intervalIntegral.integral_hasDerivAt_right (a := a) (b := t)
        (hcontS.intervalIntegrable a t) (hcontS.stronglyMeasurableAtFilter volume (𝓝 t))
        hcontS.continuousAt).const_add (S₀ a)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ha_lt ht.2] with x hx
      linarith [(hint_eq x ⟨hx.1.le, hx.2⟩).2]
  exact ⟨φ, t₁, t₂, I₀, S₀, hφ, ht₁, ht₂, hT1_lim, hT2_lim, hunif,
    hI₀_cont.continuousOn, hS₀_cont.continuousOn, hI₀0, hI₀t1, hI₀p, hS₀0, hS₀t1, hS₀p,
    hI₀_mono, hI₀_anti, hbd, hode_asc, hode_desc⟩

/-- If an autonomous branch solution on `[a, b]` hits an equilibrium `(I₀ t, δ/β)` at `t ∈ (a, b)`,
then `I₀ a = I₀ b` (forward + backward Grönwall). -/
private lemma branch_ode_eq_of_hit {P : Params} {v I₀ S₀ : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hvlip : ∀ x y, |v x - v y| ≤ P.qMax * |x - y|)
    (hvbd : ∀ x, 0 ≤ v x ∧ v x ≤ P.vNat + P.qMax)
    (hIc' : ContinuousOn I₀ (Icc a b)) (hSc' : ContinuousOn S₀ (Icc a b))
    (hbd' : ∀ u ∈ Icc a b, 0 ≤ I₀ u ∧ I₀ u ≤ 1 ∧ 0 ≤ S₀ u ∧ S₀ u ≤ 1)
    (hode' : ∀ u ∈ Ioo a b,
      HasDerivAt I₀ (P.β * I₀ u * S₀ u - P.δ * I₀ u) u ∧
      HasDerivAt S₀ (-(P.β * I₀ u * S₀ u) - v (I₀ u) * S₀ u - P.μ * S₀ u + P.μ) u)
    (hSt : S₀ t = P.δ / P.β)
    (hSd0 : -(P.β * I₀ t * S₀ t) - v (I₀ t) * S₀ t - P.μ * S₀ t + P.μ = 0) :
    I₀ a = I₀ b := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos; have hqM := params_qMax_pos P
  have hvN := P.vNat_nonneg
  set Ss := P.δ / P.β
  have hfwd := branch_ode_unique ht.2.le hvlip hvbd
    ⟨hIc'.mono (Icc_subset_Icc ht.1.le le_rfl), hSc'.mono (Icc_subset_Icc ht.1.le le_rfl)⟩
    ⟨continuousOn_const, continuousOn_const⟩
    (fun u hu => hbd' u ⟨ht.1.le.trans hu.1, hu.2⟩)
    (fun _ _ => hbd' t (Ioo_subset_Icc_self ht))
    (fun u hu => hode' u ⟨ht.1.trans hu.1, hu.2⟩)
    (fun u _ => ⟨by
        have h0 : P.β * I₀ t * S₀ t - P.δ * I₀ t = 0 := by
          rw [hSt]; dsimp [Ss]; field_simp [hβ.ne']; ring
        rw [h0]; exact hasDerivAt_const u (I₀ t),
      by rw [hSd0]; exact hasDerivAt_const u (S₀ t)⟩)
    ⟨rfl, rfl⟩
  have hb_eq : I₀ b = I₀ t := (hfwd b ⟨ht.2.le, le_rfl⟩).1
  set L : ℝ := 2 * (P.β + P.δ + P.μ + P.vNat + 2 * P.qMax)
  set C : ℝ := 4 * L
  set E : ℝ → ℝ := fun u => (I₀ u - I₀ t) ^ 2 + (S₀ u - S₀ t) ^ 2
  set G : ℝ → ℝ := fun u => Real.exp (C * u) * E u
  have hG_mono : MonotoneOn G (Icc a t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a t) ?_ ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((hIc'.mono (Icc_subset_Icc le_rfl ht.2.le)).sub continuousOn_const).pow 2 |>.add
          (((hSc'.mono (Icc_subset_Icc le_rfl ht.2.le)).sub continuousOn_const).pow 2))
    · intro u hu
      have huo : u ∈ Ioo a t := interior_Icc (a := a) (b := t) ▸ hu
      have hdu := hode' u ⟨huo.1, huo.2.trans ht.2⟩
      have he : HasDerivAt (fun s => Real.exp (C * s)) (C * Real.exp (C * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id' u).const_mul C).exp
      have hE : DifferentiableAt ℝ E u :=
        (((hdu.1.sub_const _).pow 2).add ((hdu.2.sub_const _).pow 2)).differentiableAt
      exact (he.differentiableAt.mul hE).differentiableWithinAt
    · intro u hu
      have huo : u ∈ Ioo a t := interior_Icc (a := a) (b := t) ▸ hu
      have hdu := hode' u ⟨huo.1, huo.2.trans ht.2⟩
      have hbu := hbd' u ⟨huo.1.le, (huo.2.trans ht.2).le⟩
      have hbt := hbd' t (Ioo_subset_Icc_self ht)
      set dI := I₀ u - I₀ t; set dS := S₀ u - S₀ t
      set dI' := P.β * I₀ u * S₀ u - P.δ * I₀ u
      set dS' := -(P.β * I₀ u * S₀ u) - v (I₀ u) * S₀ u - P.μ * S₀ u + P.μ
      have hEd : HasDerivAt E (2 * dI * dI' + 2 * dS * dS') u := by
        have h1 := ((hdu.1.sub_const (I₀ t)).pow 2).add ((hdu.2.sub_const (S₀ t)).pow 2)
        refine h1.congr_deriv ?_; push_cast; ring
      have he : HasDerivAt (fun s => Real.exp (C * s)) (C * Real.exp (C * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id' u).const_mul C).exp
      have hGd : HasDerivAt G
          (Real.exp (C * u) * (C * E u + 2 * dI * dI' + 2 * dS * dS')) u := by
        refine (he.mul hEd).congr_deriv ?_; ring
      rw [hGd.deriv]
      have h0I : P.β * I₀ t * S₀ t - P.δ * I₀ t = 0 := by
        rw [hSt]; dsimp [Ss]; field_simp [hβ.ne']; ring
      have hIS : |I₀ u * S₀ u - I₀ t * S₀ t| ≤ |dI| + |dS| := by
        have heq : I₀ u * S₀ u - I₀ t * S₀ t = dI * S₀ u + I₀ t * dS := by ring
        rw [heq]
        calc |dI * S₀ u + I₀ t * dS| ≤ |dI * S₀ u| + |I₀ t * dS| := abs_add_le _ _
          _ = |dI| * S₀ u + I₀ t * |dS| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hbu.2.2.1, abs_of_nonneg hbt.1]
          _ ≤ |dI| * 1 + 1 * |dS| := by
              nlinarith [abs_nonneg dI, abs_nonneg dS, hbu.2.2.2, hbt.2.1]
          _ = |dI| + |dS| := by ring
      have hdI'_le : |dI'| ≤ L * (|dI| + |dS|) := by
        have heq : dI' = P.β * (I₀ u * S₀ u - I₀ t * S₀ t) - P.δ * dI := by
          dsimp [dI', dI]; linarith [h0I]
        rw [heq]
        calc |P.β * (I₀ u * S₀ u - I₀ t * S₀ t) - P.δ * dI|
            ≤ |P.β * (I₀ u * S₀ u - I₀ t * S₀ t)| + |P.δ * dI| := abs_sub _ _
          _ = P.β * |I₀ u * S₀ u - I₀ t * S₀ t| + P.δ * |dI| := by
              rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hδ]
          _ ≤ P.β * (|dI| + |dS|) + P.δ * |dI| := by nlinarith [hIS, hβ]
          _ ≤ L * (|dI| + |dS|) := by
              dsimp [L]; nlinarith [abs_nonneg dI, abs_nonneg dS, hβ, hδ, hμ, hvN, hqM]
      have hdS'_le : |dS'| ≤ L * (|dI| + |dS|) := by
        have hv1 := hvbd (I₀ u)
        have hvl : |v (I₀ u) - v (I₀ t)| ≤ P.qMax * |dI| := hvlip (I₀ u) (I₀ t)
        have heq : dS' = -P.β * (I₀ u * S₀ u - I₀ t * S₀ t) -
            (v (I₀ u) * dS + (v (I₀ u) - v (I₀ t)) * S₀ t) - P.μ * dS := by
          dsimp [dS', dS]; linarith [hSd0]
        rw [heq]
        have h1 : |v (I₀ u) * dS + (v (I₀ u) - v (I₀ t)) * S₀ t| ≤
            (P.vNat + P.qMax) * |dS| + P.qMax * |dI| := by
          calc |v (I₀ u) * dS + (v (I₀ u) - v (I₀ t)) * S₀ t|
              ≤ |v (I₀ u) * dS| + |(v (I₀ u) - v (I₀ t)) * S₀ t| := abs_add_le _ _
            _ = v (I₀ u) * |dS| + |v (I₀ u) - v (I₀ t)| * S₀ t := by
                rw [abs_mul, abs_mul, abs_of_nonneg hv1.1, abs_of_nonneg hbt.2.2.1]
            _ ≤ (P.vNat + P.qMax) * |dS| + (P.qMax * |dI|) * 1 := by
                have ha := mul_le_mul_of_nonneg_right hv1.2 (abs_nonneg dS)
                have hb := mul_le_mul hvl hbt.2.2.2 hbt.2.2.1 (mul_nonneg hqM.le (abs_nonneg dI))
                linarith [ha, hb]
            _ = (P.vNat + P.qMax) * |dS| + P.qMax * |dI| := by ring
        calc |-P.β * (I₀ u * S₀ u - I₀ t * S₀ t) -
              (v (I₀ u) * dS + (v (I₀ u) - v (I₀ t)) * S₀ t) - P.μ * dS|
            ≤ |-P.β * (I₀ u * S₀ u - I₀ t * S₀ t)| +
              |v (I₀ u) * dS + (v (I₀ u) - v (I₀ t)) * S₀ t| + |P.μ * dS| := by
                calc _ ≤ |-P.β * (I₀ u * S₀ u - I₀ t * S₀ t) -
                      (v (I₀ u) * dS + (v (I₀ u) - v (I₀ t)) * S₀ t)| + |P.μ * dS| := abs_sub _ _
                  _ ≤ (|-P.β * (I₀ u * S₀ u - I₀ t * S₀ t)| +
                      |v (I₀ u) * dS + (v (I₀ u) - v (I₀ t)) * S₀ t|) + |P.μ * dS| := by
                      linarith [abs_sub (-P.β * (I₀ u * S₀ u - I₀ t * S₀ t))
                        (v (I₀ u) * dS + (v (I₀ u) - v (I₀ t)) * S₀ t)]
          _ = P.β * |I₀ u * S₀ u - I₀ t * S₀ t| +
              |v (I₀ u) * dS + (v (I₀ u) - v (I₀ t)) * S₀ t| + P.μ * |dS| := by
                rw [abs_mul, abs_neg, abs_of_pos hβ, abs_mul, abs_of_pos hμ]
          _ ≤ P.β * (|dI| + |dS|) + ((P.vNat + P.qMax) * |dS| + P.qMax * |dI|) + P.μ * |dS| := by
                nlinarith [hIS, h1, hβ]
          _ ≤ L * (|dI| + |dS|) := by
                dsimp [L]; nlinarith [abs_nonneg dI, abs_nonneg dS, hβ, hδ, hμ, hvN, hqM]
      have h2_le : -(2 * dI * dI' + 2 * dS * dS') ≤ C * E u := by
        have h1 : -(dI * dI') ≤ |dI| * |dI'| := by rw [← abs_mul]; exact neg_le_abs _
        have h2 : -(dS * dS') ≤ |dS| * |dS'| := by rw [← abs_mul]; exact neg_le_abs _
        have h3 : (|dI| + |dS|) ^ 2 ≤ 2 * E u := by
          have : 0 ≤ (|dI| - |dS|) ^ 2 := sq_nonneg _
          dsimp [E, dI, dS]; nlinarith [sq_abs (I₀ u - I₀ t), sq_abs (S₀ u - S₀ t)]
        have hL_nn : 0 ≤ L := by dsimp [L]; positivity
        have h4 : |dI| * |dI'| + |dS| * |dS'| ≤ L * (|dI| + |dS|) ^ 2 := by
          nlinarith [hdI'_le, hdS'_le, abs_nonneg dI, abs_nonneg dS]
        have h5 : 2 * (|dI| * |dI'| + |dS| * |dS'|) ≤ C * E u := by
          dsimp [C]; have h6 := mul_le_mul_of_nonneg_left h3 hL_nn; linarith [h4, h6]
        linarith [h1, h2, h5]
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hle := hG_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
  have hGt : G t = 0 := by dsimp [G, E]; ring
  rw [hGt] at hle
  have hEa : E a ≤ 0 := by
    by_contra hgt; push Not at hgt
    have := mul_pos (Real.exp_pos (C * a)) hgt; linarith
  have h1 : (I₀ a - I₀ t) ^ 2 ≤ 0 := by dsimp [E] at hEa; linarith only [hEa, sq_nonneg (S₀ a -
    S₀ t)]
  have ha_eq : I₀ a = I₀ t := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)))
  rw [ha_eq, hb_eq]

/-- Strict monotonicity, strict antitonicity, and open domain membership for a cycle limit. -/
private lemma cycle_limit_properties {P : Params} {ν_star ν_hi : ℝ × ℝ → ℝ} {I₀ S₀ : ℝ → ℝ}
    {m_star M_star t₁ t₂ : ℝ} (hm_pos : 0 < m_star) (hmM : m_star < M_star)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hνs : IsInitialState ν_star m_star) (hνh : IsInitialState ν_hi M_star)
    (hIc : ContinuousOn I₀ (Icc 0 (t₁ + t₂))) (hSc : ContinuousOn S₀ (Icc 0 (t₁ + t₂)))
    (hI0 : I₀ 0 = m_star) (hIt1 : I₀ t₁ = M_star) (hIp : I₀ (t₁ + t₂) = m_star)
    (hS0 : S₀ 0 = P.δ / P.β) (hSt1 : S₀ t₁ = P.δ / P.β) (hSp : S₀ (t₁ + t₂) = P.δ / P.β)
    (hmono : MonotoneOn I₀ (Icc 0 t₁)) (hanti : AntitoneOn I₀ (Icc t₁ (t₁ + t₂)))
    (hbd : ∀ t ∈ Icc 0 (t₁ + t₂), 0 ≤ I₀ t ∧ I₀ t ≤ 1 ∧ 0 ≤ S₀ t ∧ S₀ t ≤ 1 ∧ I₀ t + S₀ t ≤ 1)
    (hode_asc : ∀ t ∈ Ioo 0 t₁,
      HasDerivAt I₀ (P.β * I₀ t * S₀ t - P.δ * I₀ t) t ∧
      HasDerivAt S₀ (-(P.β * I₀ t * S₀ t) - ascBranch P ν_star (I₀ t) * S₀ t -
        P.μ * S₀ t + P.μ) t)
    (hode_desc : ∀ t ∈ Ioo t₁ (t₁ + t₂),
      HasDerivAt I₀ (P.β * I₀ t * S₀ t - P.δ * I₀ t) t ∧
      HasDerivAt S₀ (-(P.β * I₀ t * S₀ t) - descBranch P ν_hi (I₀ t) * S₀ t -
        P.μ * S₀ t + P.μ) t) :
    StrictMonoOn I₀ (Icc 0 t₁) ∧ StrictAntiOn I₀ (Icc t₁ (t₁ + t₂)) ∧
      (∀ t ∈ Ioo 0 t₁, P.δ / P.β < S₀ t) ∧
      (∀ t ∈ Ioo t₁ (t₁ + t₂), S₀ t < P.δ / P.β) ∧
      (∀ t ∈ Icc 0 (t₁ + t₂), (I₀ t, S₀ t) ∈ domain) := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos; have hqM := params_qMax_pos P
  have hvN := P.vNat_nonneg; have hγ := P.γ_pos
  set Ss := P.δ / P.β
  have hSs_pos : 0 < Ss := div_pos hδ hβ
  have hI_pos : ∀ t ∈ Icc 0 (t₁ + t₂), 0 < I₀ t := fun t ht => by
    rcases le_or_gt t t₁ with hle | hgt
    · exact hm_pos.trans_le (hI0 ▸ hmono ⟨le_rfl, ht₁.le⟩ ⟨ht.1, hle⟩ ht.1)
    · exact hm_pos.trans_le (hIp ▸ hanti ⟨hgt.le, ht.2⟩ ⟨by linarith, le_rfl⟩ ht.2)
  have hv_asc_lip : ∀ x y, |ascBranch P ν_star x - ascBranch P ν_star y| ≤ P.qMax * |x - y| := by
    intro x y
    rcases le_or_gt y x with hle | hgt
    · have hl := ascBranch_mono_and_lip P hνs.1 (fun α hα => (hνs.2 α hα).1) hle
      rw [abs_of_nonneg (sub_nonneg.mpr hl.1), abs_of_nonneg (sub_nonneg.mpr hle)]; exact hl.2
    · have hl := ascBranch_mono_and_lip P hνs.1 (fun α hα => (hνs.2 α hα).1) hgt.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl.1),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]; exact hl.2
  have hv_desc_lip : ∀ x y, |descBranch P ν_hi x - descBranch P ν_hi y| ≤ P.qMax * |x - y| := by
    intro x y
    rcases le_or_gt y x with hle | hgt
    · have hl := descBranch_mono_and_lip P hνh.1 (fun α hα => (hνh.2 α hα).1) hle
      rw [abs_of_nonneg (sub_nonneg.mpr hl.1), abs_of_nonneg (sub_nonneg.mpr hle)]; exact hl.2
    · have hl := descBranch_mono_and_lip P hνh.1 (fun α hα => (hνh.2 α hα).1) hgt.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl.1),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]; exact hl.2
  have hv_asc_bd : ∀ x, 0 ≤ ascBranch P ν_star x ∧ ascBranch P ν_star x ≤ P.vNat + P.qMax :=
    fun x => by
    unfold ascBranch
    have hnn : 0 ≤ ∫ α in plane, P.q α * (if α.2 ≤ x then 1 else ν_star α) :=
      setIntegral_nonneg measurableSet_plane fun α hα => mul_nonneg (P.q_pos α hα).le (by
        split_ifs
        · norm_num
        · rcases (hνs.2 α hα).1 with h0 | h1 <;> linarith)
    have hint := integrableOn_q_mul_ite_asc P hνs.1 (fun α hα => (hνs.2 α hα).1) x
    have hub : ∫ α in plane, P.q α * (if α.2 ≤ x then 1 else ν_star α) ≤ P.qMax := by
      calc _ ≤ ∫ α in plane, P.qMax := by
            refine setIntegral_mono_on hint
              (integrableOn_const (lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top).ne
                (C := P.qMax)) measurableSet_plane fun α hα => ?_
            have hle1 : (if α.2 ≤ x then (1 : ℝ) else ν_star α) ≤ 1 := by
              split_ifs
              · rfl
              · rcases (hνs.2 α hα).1 with h0 | h1 <;> linarith
            calc P.q α * _ ≤ P.q α * 1 := mul_le_mul_of_nonneg_left hle1 (P.q_pos α hα).le
              _ = P.q α := mul_one _
              _ ≤ P.qMax := P.q_le α hα
        _ = (volume plane).toReal * P.qMax := by rw [setIntegral_const, smul_eq_mul,
          measureReal_def]
        _ ≤ 1 * P.qMax := mul_le_mul_of_nonneg_right
            (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top volume_plane_le_one) hqM.le
        _ = P.qMax := one_mul _
    exact ⟨by linarith, by linarith⟩
  have hv_desc_bd : ∀ x, 0 ≤ descBranch P ν_hi x ∧ descBranch P ν_hi x ≤ P.vNat + P.qMax :=
    fun x => by
    unfold descBranch
    have hnn : 0 ≤ ∫ α in plane, P.q α * (if x ≤ α.1 then 0 else ν_hi α) :=
      setIntegral_nonneg measurableSet_plane fun α hα => mul_nonneg (P.q_pos α hα).le (by
        split_ifs
        · norm_num
        · rcases (hνh.2 α hα).1 with h0 | h1 <;> linarith)
    have hint := integrableOn_q_mul_ite_desc P hνh.1 (fun α hα => (hνh.2 α hα).1) x
    have hub : ∫ α in plane, P.q α * (if x ≤ α.1 then 0 else ν_hi α) ≤ P.qMax := by
      calc _ ≤ ∫ α in plane, P.qMax := by
            refine setIntegral_mono_on hint
              (integrableOn_const (lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top).ne
                (C := P.qMax)) measurableSet_plane fun α hα => ?_
            have hle1 : (if x ≤ α.1 then (0 : ℝ) else ν_hi α) ≤ 1 := by
              split_ifs
              · norm_num
              · rcases (hνh.2 α hα).1 with h0 | h1 <;> linarith
            calc P.q α * _ ≤ P.q α * 1 := mul_le_mul_of_nonneg_left hle1 (P.q_pos α hα).le
              _ = P.q α := mul_one _
              _ ≤ P.qMax := P.q_le α hα
        _ = (volume plane).toReal * P.qMax := by rw [setIntegral_const, smul_eq_mul,
          measureReal_def]
        _ ≤ 1 * P.qMax := mul_le_mul_of_nonneg_right
            (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top volume_plane_le_one) hqM.le
        _ = P.qMax := one_mul _
    exact ⟨by linarith, by linarith⟩
  -- `S₀ t ≥ Ss` on `[0, t₁]` and `S₀ t ≤ Ss` on `[t₁, t₁ + t₂]` from monotonicity of `I₀`:
  have hS_ge : ∀ t ∈ Ioo 0 t₁, Ss ≤ S₀ t := by
    intro t ht
    have hd := (hode_asc t ht).1
    have hnn : 0 ≤ P.β * I₀ t * S₀ t - P.δ * I₀ t := by
      have hge : ∀ᶠ s in 𝓝[>] t, 0 ≤ slope I₀ t s := by
        filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hmono ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le.trans hs.1.le, hs.2.le⟩
          hs.1.le)) (sub_pos.mpr hs.1).le
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Ioi t))
      rw [sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)] at h1
      exact ge_of_tendsto h1 hge
    have hIp := hI_pos t ⟨ht.1.le, ht.2.le.trans (by linarith)⟩
    have heq : P.β * I₀ t * S₀ t - P.δ * I₀ t = P.β * I₀ t * (S₀ t - Ss) := by
      dsimp [Ss]; field_simp [hβ.ne']
    rw [heq] at hnn
    have h2 : 0 ≤ S₀ t - Ss := nonneg_of_mul_nonneg_right hnn (mul_pos hβ hIp)
    linarith
  have hS_le : ∀ t ∈ Ioo t₁ (t₁ + t₂), S₀ t ≤ Ss := by
    intro t ht
    have hd := (hode_desc t ht).1
    have hnp : P.β * I₀ t * S₀ t - P.δ * I₀ t ≤ 0 := by
      have hle : ∀ᶠ s in 𝓝[>] t, slope I₀ t s ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (hanti ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le.trans hs.1.le, hs.2.le⟩ hs.1.le)) (sub_pos.mpr hs.1).le
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Ioi t))
      rw [sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)] at h1
      exact le_of_tendsto h1 hle
    have hIp := hI_pos t ⟨ht₁.le.trans ht.1.le, ht.2.le⟩
    have heq : P.β * I₀ t * S₀ t - P.δ * I₀ t = P.β * I₀ t * (S₀ t - Ss) := by
      dsimp [Ss]; field_simp [hβ.ne']
    rw [heq] at hnp
    have h2 : S₀ t - Ss ≤ 0 := nonpos_of_mul_nonpos_right hnp (mul_pos hβ hIp)
    linarith
  -- Strict `S₀ t > Ss` on `(0, t₁)` and `S₀ t < Ss` on `(t₁, t₁ + t₂)`!
  have hS_gt : ∀ t ∈ Ioo 0 t₁, Ss < S₀ t := by
    intro t ht
    refine lt_of_le_of_ne (hS_ge t ht) fun heq => ?_
    have hmin_t : IsLocalMin S₀ t := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu; rw [← heq]; exact hS_ge u hu
    have hSd0 : -(P.β * I₀ t * S₀ t) - ascBranch P ν_star (I₀ t) * S₀ t - P.μ * S₀ t + P.μ = 0 := by
      rw [← (hode_asc t ht).2.deriv]; exact hmin_t.deriv_eq_zero
    have h01 := branch_ode_eq_of_hit ht hv_asc_lip hv_asc_bd
      (hIc.mono (Icc_subset_Icc_right (by linarith)))
      (hSc.mono (Icc_subset_Icc_right (by linarith)))
      (fun u hu => let hb := hbd u ⟨hu.1, hu.2.trans (by linarith)⟩
        ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩)
      hode_asc heq.symm hSd0
    linarith [hI0, hIt1, hmM, h01]
  have hS_lt : ∀ t ∈ Ioo t₁ (t₁ + t₂), S₀ t < Ss := by
    intro t ht
    refine lt_of_le_of_ne (hS_le t ht) fun heq => ?_
    have hmax_t : IsLocalMax S₀ t := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu; rw [heq]; exact hS_le u hu
    have hSd0 : -(P.β * I₀ t * S₀ t) - descBranch P ν_hi (I₀ t) * S₀ t - P.μ * S₀ t + P.μ = 0 := by
      rw [← (hode_desc t ht).2.deriv]; exact hmax_t.deriv_eq_zero
    have h12 := branch_ode_eq_of_hit ht hv_desc_lip hv_desc_bd
      (hIc.mono (Icc_subset_Icc_left ht₁.le))
      (hSc.mono (Icc_subset_Icc_left ht₁.le))
      (fun u hu => let hb := hbd u ⟨ht₁.le.trans hu.1, hu.2⟩
        ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩)
      hode_desc heq hSd0
    linarith [hIt1, hIp, hmM, h12]
  -- `StrictMonoOn I₀ (Icc 0 t₁)` and `StrictAntiOn I₀ (Icc t₁ (t₁ + t₂))`!
  have hI_smono : StrictMonoOn I₀ (Icc 0 t₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₁)
      (hIc.mono (Icc_subset_Icc_right (by linarith))) fun t ht => ?_
    have hto : t ∈ Ioo 0 t₁ := interior_Icc (a := 0) (b := t₁) ▸ ht
    rw [(hode_asc t hto).1.deriv]
    have heq : P.β * I₀ t * S₀ t - P.δ * I₀ t = P.β * I₀ t * (S₀ t - Ss) := by
      dsimp [Ss]; field_simp [hβ.ne']
    rw [heq]
    exact mul_pos (mul_pos hβ (hI_pos t ⟨hto.1.le, hto.2.le.trans (by linarith)⟩))
      (sub_pos.mpr (hS_gt t hto))
  have hI_santi : StrictAntiOn I₀ (Icc t₁ (t₁ + t₂)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₁ (t₁ + t₂))
      (hIc.mono (Icc_subset_Icc_left ht₁.le)) fun t ht => ?_
    have hto : t ∈ Ioo t₁ (t₁ + t₂) := interior_Icc (a := t₁) (b := t₁ + t₂) ▸ ht
    rw [(hode_desc t hto).1.deriv]
    have heq : P.β * I₀ t * S₀ t - P.δ * I₀ t = P.β * I₀ t * (S₀ t - Ss) := by
      dsimp [Ss]; field_simp [hβ.ne']
    rw [heq]
    exact mul_neg_of_pos_of_neg (mul_pos hβ (hI_pos t ⟨ht₁.le.trans hto.1.le, hto.2.le⟩))
      (sub_neg.mpr (hS_lt t hto))
  -- Open domain `(I₀ t, S₀ t) ∈ domain` on `[0, t₁ + t₂]`!
  have hdom : ∀ t ∈ Icc 0 (t₁ + t₂), (I₀ t, S₀ t) ∈ domain := by
    intro t ht
    refine ⟨hI_pos t ht, ?_, (hbd t ht).2.2.2.2⟩
    · rcases le_or_gt t t₁ with hle | hgt
      · rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [hS0]; exact hSs_pos
        · rcases eq_or_lt_of_le hle with rfl | htt1
          · rw [hSt1]; exact hSs_pos
          · exact hSs_pos.trans (hS_gt t ⟨ht0, htt1⟩)
      · rcases eq_or_lt_of_le ht.2 with rfl | htp
        · rw [hSp]; exact hSs_pos
        · refine lt_of_le_of_ne (hbd t ht).2.2.1 fun h0 => ?_
          have hS0_t : S₀ t = 0 := h0.symm
          have hmin_t : IsLocalMin S₀ t := by
            filter_upwards [Ioo_mem_nhds hgt htp] with u hu
            rw [hS0_t]; exact (hbd u ⟨ht₁.le.trans hu.1.le, hu.2.le⟩).2.2.1
          have hd0 : -(P.β * I₀ t * S₀ t) - descBranch P ν_hi (I₀ t) * S₀ t - P.μ * S₀ t + P.μ =
            0 := by
            rw [← (hode_desc t ⟨hgt, htp⟩).2.deriv]; exact hmin_t.deriv_eq_zero
          rw [hS0_t] at hd0; linarith [hμ]
  exact ⟨hI_smono, hI_santi, hS_gt, hS_lt, hdom⟩

/-- Periodic extension of a cycle limit `(I₀, S₀)` on `[0, t₁ + t₂]` to a simple periodic solution
`(I', S')` on `[0, ∞)` with initial state `ν_star`. -/
private lemma periodic_solution_of_cycle_limit {P : Params} {ν_star ν_hi : ℝ × ℝ → ℝ}
    {I₀ S₀ : ℝ → ℝ} {m_star M_star t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hνs : IsInitialState ν_star m_star) (hνh : IsInitialState ν_hi M_star)
    (hν_hi_eq : ∀ α ∈ plane, ν_hi α = if α.2 ≤ M_star then 1 else ν_star α)
    (hν_lo_eq : ∀ α ∈ plane, α.1 ≠ m_star → α.2 ≠ M_star →
      ν_star α = if m_star ≤ α.1 then 0 else ν_hi α)
    (hmatch_M : ascBranch P ν_star M_star = descBranch P ν_hi M_star)
    (hmatch_m : descBranch P ν_hi m_star = ascBranch P ν_star m_star)
    (hIc : ContinuousOn I₀ (Icc 0 (t₁ + t₂))) (hSc : ContinuousOn S₀ (Icc 0 (t₁ + t₂)))
    (hI0 : I₀ 0 = m_star) (hIt1 : I₀ t₁ = M_star) (hIp : I₀ (t₁ + t₂) = m_star)
    (hS0 : S₀ 0 = P.δ / P.β) (_hSt1 : S₀ t₁ = P.δ / P.β) (hSp : S₀ (t₁ + t₂) = P.δ / P.β)
    (hsmono : StrictMonoOn I₀ (Icc 0 t₁)) (hsanti : StrictAntiOn I₀ (Icc t₁ (t₁ + t₂)))
    (hdom : ∀ t ∈ Icc 0 (t₁ + t₂), (I₀ t, S₀ t) ∈ domain)
    (hode_asc : ∀ t ∈ Ioo 0 t₁,
      HasDerivAt I₀ (P.β * I₀ t * S₀ t - P.δ * I₀ t) t ∧
      HasDerivAt S₀ (-(P.β * I₀ t * S₀ t) - ascBranch P ν_star (I₀ t) * S₀ t -
        P.μ * S₀ t + P.μ) t)
    (hode_desc : ∀ t ∈ Ioo t₁ (t₁ + t₂),
      HasDerivAt I₀ (P.β * I₀ t * S₀ t - P.δ * I₀ t) t ∧
      HasDerivAt S₀ (-(P.β * I₀ t * S₀ t) - descBranch P ν_hi (I₀ t) * S₀ t -
        P.μ * S₀ t + P.μ) t) :
    ∃ I' S' : ℝ → ℝ,
      (∀ t ∈ Icc 0 (t₁ + t₂), I' t = I₀ t ∧ S' t = S₀ t) ∧
      IsSolution P ν_star I' S' ∧ IsSimplePeriodic I' S' := by
  set p := t₁ + t₂
  have hp : 0 < p := add_pos ht₁ ht₂
  let rem : ℝ → ℝ := fun t => t - (⌊t / p⌋ : ℝ) * p
  let I' : ℝ → ℝ := fun t => I₀ (rem t)
  let S' : ℝ → ℝ := fun t => S₀ (rem t)
  have hrem_ge : ∀ t, 0 ≤ rem t := fun t => by
    dsimp [rem]
    have h1 := Int.floor_le (t / p)
    have h2 := mul_le_mul_of_nonneg_right h1 hp.le
    rw [div_mul_cancel₀ _ hp.ne'] at h2; linarith
  have hrem_lt : ∀ t, rem t < p := fun t => by
    dsimp [rem]
    have h1 := Int.lt_floor_add_one (t / p)
    have h2 := mul_lt_mul_of_pos_right h1 hp
    rw [div_mul_cancel₀ _ hp.ne'] at h2; linarith
  have hrem_add : ∀ t, rem (t + p) = rem t := fun t => by
    dsimp [rem]
    have h1 : (t + p) / p = t / p + 1 := by field_simp [hp.ne']
    rw [h1, Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
  have hrem_shift : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u < p → rem ((n : ℝ) * p + u) = u :=
    fun n u hu hup => by
    dsimp [rem]
    have h1 : ((n : ℝ) * p + u) / p = (n : ℝ) + u / p := by field_simp [hp.ne']
    have h2 : ⌊(n : ℝ) + u / p⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      exact ⟨by linarith [div_nonneg hu hp.le], by linarith [(div_lt_one hp).mpr hup]⟩
    rw [h1, h2, Int.cast_natCast]; ring
  have hrem_mul : ∀ (n : ℕ), rem ((n : ℝ) * p) = 0 := fun n => by
    simpa using hrem_shift n 0 le_rfl hp
  have hshift_eq : ∀ (n : ℕ) (u : ℝ), u ∈ Icc 0 p →
      I' ((n : ℝ) * p + u) = I₀ u ∧ S' ((n : ℝ) * p + u) = S₀ u := fun n u hu => by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · have heq : (n : ℝ) * p + p = ((n + 1 : ℕ) : ℝ) * p := by push_cast; ring
      rw [heq]; dsimp only [I', S']; rw [hrem_mul (n + 1), hI0, hIp, hS0, hSp]
      exact ⟨rfl, rfl⟩
    · dsimp only [I', S']; rw [hrem_shift n u hu.1 hlt]; exact ⟨rfl, rfl⟩
  have heq0p : ∀ t ∈ Icc 0 p, I' t = I₀ t ∧ S' t = S₀ t := fun t ht => by
    simpa using hshift_eq 0 t ht
  have hper : ∀ t, 0 ≤ t → I' (t + p) = I' t ∧ S' (t + p) = S' t := fun t _ => by
    dsimp only [I', S']; rw [hrem_add t]; exact ⟨rfl, rfl⟩
  -- Piecewise monotonicity of `I'` on each half-cycle `[n*p, n*p + t₁]` and `[n*p + t₁, (n+1)*p]`:
  have hmono_n : ∀ n : ℕ, MonotoneOn I' (Icc ((n : ℝ) * p) ((n : ℝ) * p + t₁)) := by
    intro n a ha b hb hab
    have h1 := (hshift_eq n (a - (n : ℝ) * p) ⟨by linarith [ha.1], by linarith [ha.2, ht₂]⟩).1
    have h2 := (hshift_eq n (b - (n : ℝ) * p) ⟨by linarith [hb.1], by linarith [hb.2, ht₂]⟩).1
    rw [add_sub_cancel] at h1 h2; rw [h1, h2]
    exact hsmono.monotoneOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
  have hanti_n : ∀ n : ℕ, AntitoneOn I' (Icc ((n : ℝ) * p + t₁) (((n + 1 : ℕ) : ℝ) * p)) := by
    intro n a ha b hb hab
    have hnp : ((n + 1 : ℕ) : ℝ) * p = (n : ℝ) * p + p := by push_cast; ring
    have h1 := (hshift_eq n (a - (n : ℝ) * p) ⟨by linarith [ha.1, ht₁], by linarith [ha.2, hnp]⟩).1
    have h2 := (hshift_eq n (b - (n : ℝ) * p) ⟨by linarith [hb.1, ht₁], by linarith [hb.2, hnp]⟩).1
    rw [add_sub_cancel] at h1 h2; rw [h1, h2]
    exact hsanti.antitoneOn ⟨by linarith [ha.1], by linarith [ha.2, hnp]⟩
      ⟨by linarith [hb.1], by linarith [hb.2, hnp]⟩ (by linarith)
  -- Relay periodicity by induction on `n : ℕ` off `{α.1 = m_star} ∪ {α.2 = M_star}`:
  have hrel_per : ∀ α ∈ plane, α.1 ≠ m_star → α.2 ≠ M_star → ∀ n : ℕ,
      relay I' α (ν_star α) ((n : ℝ) * p) = ν_star α ∧
      relay I' α (ν_star α) ((n : ℝ) * p + t₁) = ν_hi α := by
    intro α hα h1ne h2ne n
    induction n with
    | zero =>
      have h0 : relay I' α (ν_star α) 0 = ν_star α :=
        relay_zero hα.2.1 (by simpa [(heq0p 0 ⟨le_rfl, hp.le⟩).1, hI0] using hνs.2 α hα)
      refine ⟨by simpa using h0, ?_⟩
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [relay_of_monotoneOn hα.2.1 le_rfl ht₁.le (by simpa using hmono_n 0), h0,
        (heq0p t₁ ⟨ht₁.le, by linarith⟩).1, hIt1, hν_hi_eq α hα]
    | succ n ih =>
      have hnp : ((n + 1 : ℕ) : ℝ) * p = (n : ℝ) * p + p := by push_cast; ring
      have hlo : relay I' α (ν_star α) (((n + 1 : ℕ) : ℝ) * p) = ν_star α := by
        rw [relay_of_antitoneOn hα.2.1 (by positivity) (by rw [hnp]; linarith [ht₂]) (hanti_n n),
          ih.2]
        have hIeq : I' (((n + 1 : ℕ) : ℝ) * p) = m_star := by
          dsimp [I']; rw [hrem_mul (n + 1), hI0]
        rw [hIeq, ← hν_lo_eq α hα h1ne h2ne]
      refine ⟨hlo, ?_⟩
      rw [relay_of_monotoneOn hα.2.1 (by positivity) (by linarith [ht₁]) (hmono_n (n + 1)), hlo]
      have hIeq : I' (((n + 1 : ℕ) : ℝ) * p + t₁) = M_star := by
        rw [(hshift_eq (n + 1) t₁ ⟨ht₁.le, by linarith⟩).1, hIt1]
      rw [hIeq, hν_hi_eq α hα]
  -- Preisach evaluation on every cycle:
  have hpr_asc : ∀ (n : ℕ) (u : ℝ), u ∈ Icc 0 t₁ →
      preisach P.q P.vNat ν_star I' ((n : ℝ) * p + u) = ascBranch P ν_star (I₀ u) := by
    intro n u hu
    unfold preisach ascBranch; congr 1
    refine setIntegral_congr_ae measurableSet_plane ?_
    have hbad : volume {α : ℝ × ℝ | α.1 = m_star ∨ α.2 = M_star} = 0 :=
      measure_union_null (volume_fst_eq_zero m_star) (volume_snd_eq_zero M_star)
    have hae_ne : ∀ᵐ (α : ℝ × ℝ) ∂volume, ¬(α.1 = m_star ∨ α.2 = M_star) := by
      rw [ae_iff]; convert hbad using 2; ext α; simp only [mem_ofPred_eq, not_not]
    filter_upwards [hae_ne] with α hne hα
    have h1ne : α.1 ≠ m_star := fun h => hne (Or.inl h)
    have h2ne : α.2 ≠ M_star := fun h => hne (Or.inr h)
    rw [relay_of_monotoneOn hα.2.1 (by positivity) (by linarith [hu.1])
      ((hmono_n n).mono (Icc_subset_Icc_right (by linarith [hu.2]))),
      (hrel_per α hα h1ne h2ne n).1, (hshift_eq n u ⟨hu.1, hu.2.trans (by linarith)⟩).1]
  have hpr_desc : ∀ (n : ℕ) (u : ℝ), u ∈ Icc t₁ p →
      preisach P.q P.vNat ν_star I' ((n : ℝ) * p + u) = descBranch P ν_hi (I₀ u) := by
    intro n u hu
    unfold preisach descBranch; congr 1
    refine setIntegral_congr_ae measurableSet_plane ?_
    have hbad : volume {α : ℝ × ℝ | α.1 = m_star ∨ α.2 = M_star} = 0 :=
      measure_union_null (volume_fst_eq_zero m_star) (volume_snd_eq_zero M_star)
    have hae_ne : ∀ᵐ (α : ℝ × ℝ) ∂volume, ¬(α.1 = m_star ∨ α.2 = M_star) := by
      rw [ae_iff]; convert hbad using 2; ext α; simp only [mem_ofPred_eq, not_not]
    filter_upwards [hae_ne] with α hne hα
    have h1ne : α.1 ≠ m_star := fun h => hne (Or.inl h)
    have h2ne : α.2 ≠ M_star := fun h => hne (Or.inr h)
    have hnp : ((n + 1 : ℕ) : ℝ) * p = (n : ℝ) * p + p := by push_cast; ring
    rw [relay_of_antitoneOn hα.2.1 (by positivity) (by linarith [hu.1])
      ((hanti_n n).mono (Icc_subset_Icc_right (by rw [hnp]; linarith [hu.2]))),
      (hrel_per α hα h1ne h2ne n).2, (hshift_eq n u ⟨ht₁.le.trans hu.1, hu.2⟩).1]
  -- One-sided derivatives of `I₀` and `S₀` at `0, t₁, p`:
  have hv_asc_c := ascBranch_continuous P hνs.1 (fun α hα => (hνs.2 α hα).1)
  have hv_desc_c := descBranch_continuous P hνh.1 (fun α hα => (hνh.2 α hα).1)
  have hI_asc_end := hasDerivWithinAt_endpoints_of_interior ht₁
    (hIc.mono (Icc_subset_Icc_right (by linarith)))
    ((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_sub (continuousOn_const.fun_mul hIc)).mono
      (Icc_subset_Icc_right (by linarith)))
    (fun u hu => (hode_asc u hu).1)
  have hS_asc_end := hasDerivWithinAt_endpoints_of_interior ht₁
    (hSc.mono (Icc_subset_Icc_right (by linarith)))
    ((((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_neg.fun_sub
      ((hv_asc_c.continuousOn.comp hIc (mapsTo_univ _ _)).fun_mul hSc)).fun_sub
      (continuousOn_const.fun_mul hSc)).fun_add continuousOn_const).mono
      (Icc_subset_Icc_right (by linarith)))
    (fun u hu => (hode_asc u hu).2)
  have hI_desc_end := hasDerivWithinAt_endpoints_of_interior (a := t₁) (b := p) (by linarith)
    (hIc.mono (Icc_subset_Icc_left ht₁.le))
    ((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_sub (continuousOn_const.fun_mul hIc)).mono
      (Icc_subset_Icc_left ht₁.le))
    (fun u hu => (hode_desc u hu).1)
  have hS_desc_end := hasDerivWithinAt_endpoints_of_interior (a := t₁) (b := p) (by linarith)
    (hSc.mono (Icc_subset_Icc_left ht₁.le))
    ((((((continuousOn_const.fun_mul hIc).fun_mul hSc).fun_neg.fun_sub
      ((hv_desc_c.continuousOn.comp hIc (mapsTo_univ _ _)).fun_mul hSc)).fun_sub
      (continuousOn_const.fun_mul hSc)).fun_add continuousOn_const).mono
      (Icc_subset_Icc_left ht₁.le))
    (fun u hu => (hode_desc u hu).2)
  -- Helper: combine left and right derivatives into `HasDerivWithinAt ... (Ici 0) t`:
  have hjoin : ∀ {f : ℝ → ℝ} {t d : ℝ}, 0 ≤ t →
      HasDerivWithinAt f d (Iic t) t → HasDerivWithinAt f d (Ici t) t →
      HasDerivWithinAt f d (Ici 0) t := fun {f t d} _ hL hR => by
    have h1 : HasDerivWithinAt f d (Iic t ∪ Ici t) t := hL.union hR
    rw [Iic_union_Ici] at h1
    exact h1.mono (subset_univ _)
  -- Verify `IsSolution P ν_star I' S'`:
  have hsol : IsSolution P ν_star I' S' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [(heq0p 0 ⟨le_rfl, hp.le⟩).1, hI0] using hνs
    · exact hdom (rem 0) ⟨hrem_ge 0, (hrem_lt 0).le⟩
    · -- `hasDerivWithinAt_I`:
      intro t ht
      set n : ℕ := ⌊t / p⌋.toNat
      have hn_eq : (n : ℤ) = ⌊t / p⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr
        (div_nonneg ht hp.le))
      set u := t - (n : ℝ) * p
      have ht_eq : t = (n : ℝ) * p + u := by ring
      have hu_ge : 0 ≤ u := by
        have h1 : (n : ℝ) = (⌊t / p⌋ : ℝ) := by exact_mod_cast hn_eq
        dsimp [u]; rw [h1]; exact hrem_ge t
      have hu_lt : u < p := by
        have h1 : (n : ℝ) = (⌊t / p⌋ : ℝ) := by exact_mod_cast hn_eq
        dsimp [u]; rw [h1]; exact hrem_lt t
      have hI_val : I' t = I₀ u := by rw [ht_eq, (hshift_eq n u ⟨hu_ge, hu_lt.le⟩).1]
      have hS_val : S' t = S₀ u := by rw [ht_eq, (hshift_eq n u ⟨hu_ge, hu_lt.le⟩).2]
      rw [hI_val, hS_val]
      rcases lt_trichotomy u t₁ with hlt | heq_t1 | hgt
      · rcases eq_or_lt_of_le hu_ge with hu0 | hu_pos
        · -- `u = 0`: `t = n * p`.
          have hR : HasDerivWithinAt I' (P.β * I₀ u * S₀ u - P.δ * I₀ u) (Ici t) t := by
            rw [← hu0]
            have htn0 : t - (n : ℝ) * p = 0 := by linarith [ht_eq, hu0]
            have h1 : HasDerivWithinAt (fun s => I₀ (s - (n : ℝ) * p))
                (P.β * I₀ 0 * S₀ 0 - P.δ * I₀ 0) (Ici t) t := by
              have h0 := (htn0 ▸ hI_asc_end.1).comp t
                (((hasDerivAt_id' t).sub_const ((n : ℝ) * p)).hasDerivWithinAt (s := Ici t))
                (fun s hs => by
                  change t ≤ s at hs; change t - (n : ℝ) * p ≤ s - (n : ℝ) * p; linarith)
              simpa only [mul_one, htn0, Function.comp_def] using h0
            refine h1.congr_of_eventuallyEq ?_ (by simpa [u] using hI_val)
            filter_upwards [Ico_mem_nhdsGE (show t < (n : ℝ) * p + p by linarith [ht_eq, hu0,
              hp])] with s hs
            have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [ht_eq, hu0, hs.1],
              by linarith [hs.2]⟩).1
            simpa [add_sub_cancel] using h2
          rcases n with _ | m
          · have ht0 : t = 0 := by
              simp only [Nat.cast_zero, zero_mul, zero_add] at ht_eq; linarith [ht_eq, hu0]
            rw [ht0] at hR ⊢; exact hR
          · have hL : HasDerivWithinAt I' (P.β * I₀ u * S₀ u - P.δ * I₀ u) (Iic t) t := by
              rw [← hu0, hI0, hS0, ← hIp, ← hSp]
              have htp : t - (m : ℝ) * p = p := by
                have : ((m + 1 : ℕ) : ℝ) * p = (m : ℝ) * p + p := by push_cast; ring
                linarith [ht_eq, hu0, this]
              have h1 : HasDerivWithinAt (fun s => I₀ (s - (m : ℝ) * p))
                  (P.β * I₀ p * S₀ p - P.δ * I₀ p) (Iic t) t := by
                have h0 := (htp ▸ hI_desc_end.2).comp t
                  (((hasDerivAt_id' t).sub_const ((m : ℝ) * p)).hasDerivWithinAt (s := Iic t))
                  (fun s hs => by
                    change s ≤ t at hs; change s - (m : ℝ) * p ≤ t - (m : ℝ) * p; linarith)
                simpa only [mul_one, htp, Function.comp_def] using h0
              refine h1.congr_of_eventuallyEq ?_ (by rw [htp, hI_val, ← hu0, hI0, ← hIp])
              filter_upwards [Ioc_mem_nhdsLE (show (m : ℝ) * p < t by linarith [htp, hp])] with s hs
              have h2 := (hshift_eq m (s - (m : ℝ) * p) ⟨by linarith [hs.1], by linarith [htp,
                hs.2]⟩).1
              simpa [add_sub_cancel] using h2
            exact hjoin ht hL hR
        · -- `0 < u < t₁`: interior of ascending half!
          have h1 := (hode_asc u ⟨hu_pos, hlt⟩).1.comp t ((hasDerivAt_id' t).sub_const ((n : ℝ) *
            p))
          simp only [mul_one] at h1
          refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
          filter_upwards [Ioo_mem_nhds (show (n : ℝ) * p < t by linarith [ht_eq, hu_pos])
            (show t < (n : ℝ) * p + p by linarith [ht_eq, hu_lt])] with s hs
          have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
          simpa [add_sub_cancel] using h2
      · -- `u = t₁`: seam between ascending and descending!
        have hL : HasDerivWithinAt I' (P.β * I₀ u * S₀ u - P.δ * I₀ u) (Iic t) t := by
          rw [heq_t1]
          have h1 : HasDerivWithinAt (fun s => I₀ (s - (n : ℝ) * p))
              (P.β * I₀ t₁ * S₀ t₁ - P.δ * I₀ t₁) (Iic t) t := by
            have h0 := (heq_t1.symm ▸ hI_asc_end.2).comp t
              (((hasDerivAt_id' t).sub_const ((n : ℝ) * p)).hasDerivWithinAt (s := Iic t))
              (fun s hs => by change s ≤ t at hs; change s - (n : ℝ) * p ≤ u; linarith [ht_eq,
                heq_t1])
            simpa only [mul_one, heq_t1, Function.comp_def] using h0
          refine h1.congr_of_eventuallyEq ?_ (by simpa [u] using hI_val)
          filter_upwards [Ioc_mem_nhdsLE (show (n : ℝ) * p < t by linarith [ht_eq, heq_t1,
            ht₁])] with s hs
          have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [hs.1], by linarith [ht_eq,
            heq_t1, hs.2, ht₂]⟩).1
          simpa [add_sub_cancel] using h2
        have hR : HasDerivWithinAt I' (P.β * I₀ u * S₀ u - P.δ * I₀ u) (Ici t) t := by
          rw [heq_t1]
          have h1 : HasDerivWithinAt (fun s => I₀ (s - (n : ℝ) * p))
              (P.β * I₀ t₁ * S₀ t₁ - P.δ * I₀ t₁) (Ici t) t := by
            have h0 := (heq_t1.symm ▸ hI_desc_end.1).comp t
              (((hasDerivAt_id' t).sub_const ((n : ℝ) * p)).hasDerivWithinAt (s := Ici t))
              (fun s hs => by change t ≤ s at hs; change u ≤ s - (n : ℝ) * p; linarith [ht_eq,
                heq_t1])
            simpa only [mul_one, heq_t1, Function.comp_def] using h0
          refine h1.congr_of_eventuallyEq ?_ (by simpa [u] using hI_val)
          filter_upwards [Ico_mem_nhdsGE (show t < (n : ℝ) * p + p by linarith [ht_eq,
            hu_lt])] with s hs
          have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [ht_eq, heq_t1, hs.1, ht₁],
            by linarith [hs.2]⟩).1
          simpa [add_sub_cancel] using h2
        exact hjoin ht hL hR
      · -- `t₁ < u < p`: interior of descending half!
        have h1 := (hode_desc u ⟨hgt, hu_lt⟩).1.comp t ((hasDerivAt_id' t).sub_const ((n : ℝ) * p))
        simp only [mul_one] at h1
        refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
        filter_upwards [Ioo_mem_nhds (show (n : ℝ) * p < t by linarith [ht_eq, ht₁, hgt])
          (show t < (n : ℝ) * p + p by linarith [ht_eq, hu_lt])] with s hs
        have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
        simpa [add_sub_cancel] using h2
    · -- `hasDerivWithinAt_S`:
      intro t ht
      set n : ℕ := ⌊t / p⌋.toNat
      have hn_eq : (n : ℤ) = ⌊t / p⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr
        (div_nonneg ht hp.le))
      set u := t - (n : ℝ) * p
      have ht_eq : t = (n : ℝ) * p + u := by ring
      have hu_ge : 0 ≤ u := by
        have h1 : (n : ℝ) = (⌊t / p⌋ : ℝ) := by exact_mod_cast hn_eq
        dsimp [u]; rw [h1]; exact hrem_ge t
      have hu_lt : u < p := by
        have h1 : (n : ℝ) = (⌊t / p⌋ : ℝ) := by exact_mod_cast hn_eq
        dsimp [u]; rw [h1]; exact hrem_lt t
      have hI_val : I' t = I₀ u := by rw [ht_eq, (hshift_eq n u ⟨hu_ge, hu_lt.le⟩).1]
      have hS_val : S' t = S₀ u := by rw [ht_eq, (hshift_eq n u ⟨hu_ge, hu_lt.le⟩).2]
      rw [hI_val, hS_val]
      rcases lt_trichotomy u t₁ with hlt | heq_t1 | hgt
      · have hpr_val : preisach P.q P.vNat ν_star I' t = ascBranch P ν_star (I₀ u) := by
          rw [ht_eq, hpr_asc n u ⟨hu_ge, hlt.le⟩]
        rw [hpr_val]
        rcases eq_or_lt_of_le hu_ge with hu0 | hu_pos
        · have hR : HasDerivWithinAt S' (-(P.β * I₀ u * S₀ u) - ascBranch P ν_star (I₀ u) * S₀ u -
              P.μ * S₀ u + P.μ) (Ici t) t := by
            rw [← hu0]
            have htn0 : t - (n : ℝ) * p = 0 := by linarith [ht_eq, hu0]
            have h1 : HasDerivWithinAt (fun s => S₀ (s - (n : ℝ) * p))
                (-(P.β * I₀ 0 * S₀ 0) - ascBranch P ν_star (I₀ 0) * S₀ 0 - P.μ * S₀ 0 + P.μ)
                (Ici t) t := by
              have h0 := (htn0 ▸ hS_asc_end.1).comp t
                (((hasDerivAt_id' t).sub_const ((n : ℝ) * p)).hasDerivWithinAt (s := Ici t))
                (fun s hs => by
                  change t ≤ s at hs; change t - (n : ℝ) * p ≤ s - (n : ℝ) * p; linarith)
              simpa only [mul_one, htn0, Function.comp_def] using h0
            refine h1.congr_of_eventuallyEq ?_ (by simpa [u] using hS_val)
            filter_upwards [Ico_mem_nhdsGE (show t < (n : ℝ) * p + p by linarith [ht_eq, hu0,
              hp])] with s hs
            have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [ht_eq, hu0, hs.1],
              by linarith [hs.2]⟩).2
            simpa [add_sub_cancel] using h2
          rcases n with _ | m
          · have ht0 : t = 0 := by
              simp only [Nat.cast_zero, zero_mul, zero_add] at ht_eq; linarith [ht_eq, hu0]
            rw [ht0] at hR ⊢; exact hR
          · have hL : HasDerivWithinAt S' (-(P.β * I₀ u * S₀ u) - ascBranch P ν_star (I₀ u) * S₀ u -
                P.μ * S₀ u + P.μ) (Iic t) t := by
              rw [← hu0, hI0, hS0, ← hmatch_m, ← hIp, ← hSp]
              have htp : t - (m : ℝ) * p = p := by
                have : ((m + 1 : ℕ) : ℝ) * p = (m : ℝ) * p + p := by push_cast; ring
                linarith [ht_eq, hu0, this]
              have h1 : HasDerivWithinAt (fun s => S₀ (s - (m : ℝ) * p))
                  (-(P.β * I₀ p * S₀ p) - descBranch P ν_hi (I₀ p) * S₀ p - P.μ * S₀ p + P.μ)
                  (Iic t) t := by
                have h0 := (htp ▸ hS_desc_end.2).comp t
                  (((hasDerivAt_id' t).sub_const ((m : ℝ) * p)).hasDerivWithinAt (s := Iic t))
                  (fun s hs => by
                    change s ≤ t at hs; change s - (m : ℝ) * p ≤ t - (m : ℝ) * p; linarith)
                simpa only [mul_one, htp, Function.comp_def] using h0
              refine h1.congr_of_eventuallyEq ?_ (by rw [htp, hS_val, ← hu0, hS0, ← hSp])
              filter_upwards [Ioc_mem_nhdsLE (show (m : ℝ) * p < t by linarith [htp, hp])] with s hs
              have h2 := (hshift_eq m (s - (m : ℝ) * p) ⟨by linarith [hs.1], by linarith [htp,
                hs.2]⟩).2
              simpa [add_sub_cancel] using h2
            exact hjoin ht hL hR
        · have h1 := (hode_asc u ⟨hu_pos, hlt⟩).2.comp t ((hasDerivAt_id' t).sub_const ((n : ℝ) *
          p))
          simp only [mul_one] at h1
          refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
          filter_upwards [Ioo_mem_nhds (show (n : ℝ) * p < t by linarith [ht_eq, hu_pos])
            (show t < (n : ℝ) * p + p by linarith [ht_eq, hu_lt])] with s hs
          have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
          simpa [add_sub_cancel] using h2
      · have hpr_val : preisach P.q P.vNat ν_star I' t = ascBranch P ν_star (I₀ u) := by
          rw [ht_eq, hpr_asc n u ⟨hu_ge, heq_t1.le⟩]
        rw [hpr_val]
        have hL : HasDerivWithinAt S' (-(P.β * I₀ u * S₀ u) - ascBranch P ν_star (I₀ u) * S₀ u -
            P.μ * S₀ u + P.μ) (Iic t) t := by
          rw [heq_t1]
          have h1 : HasDerivWithinAt (fun s => S₀ (s - (n : ℝ) * p))
              (-(P.β * I₀ t₁ * S₀ t₁) - ascBranch P ν_star (I₀ t₁) * S₀ t₁ - P.μ * S₀ t₁ + P.μ)
              (Iic t) t := by
            have h0 := (heq_t1.symm ▸ hS_asc_end.2).comp t
              (((hasDerivAt_id' t).sub_const ((n : ℝ) * p)).hasDerivWithinAt (s := Iic t))
              (fun s hs => by change s ≤ t at hs; change s - (n : ℝ) * p ≤ u; linarith [ht_eq,
                heq_t1])
            simpa only [mul_one, heq_t1, Function.comp_def] using h0
          refine h1.congr_of_eventuallyEq ?_ (by simpa [u] using hS_val)
          filter_upwards [Ioc_mem_nhdsLE (show (n : ℝ) * p < t by linarith [ht_eq, heq_t1,
            ht₁])] with s hs
          have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [hs.1], by linarith [ht_eq,
            heq_t1, hs.2, ht₂]⟩).2
          simpa [add_sub_cancel] using h2
        have hR : HasDerivWithinAt S' (-(P.β * I₀ u * S₀ u) - ascBranch P ν_star (I₀ u) * S₀ u -
            P.μ * S₀ u + P.μ) (Ici t) t := by
          rw [heq_t1, hIt1, hmatch_M, ← hIt1]
          have h1 : HasDerivWithinAt (fun s => S₀ (s - (n : ℝ) * p))
              (-(P.β * I₀ t₁ * S₀ t₁) - descBranch P ν_hi (I₀ t₁) * S₀ t₁ - P.μ * S₀ t₁ + P.μ)
              (Ici t) t := by
            have h0 := (heq_t1.symm ▸ hS_desc_end.1).comp t
              (((hasDerivAt_id' t).sub_const ((n : ℝ) * p)).hasDerivWithinAt (s := Ici t))
              (fun s hs => by change t ≤ s at hs; change u ≤ s - (n : ℝ) * p; linarith [ht_eq,
                heq_t1])
            simpa only [mul_one, heq_t1, Function.comp_def] using h0
          refine h1.congr_of_eventuallyEq ?_ (by simpa [u] using hS_val)
          filter_upwards [Ico_mem_nhdsGE (show t < (n : ℝ) * p + p by linarith [ht_eq,
            hu_lt])] with s hs
          have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [ht_eq, heq_t1, hs.1, ht₁],
            by linarith [hs.2]⟩).2
          simpa [add_sub_cancel] using h2
        exact hjoin ht hL hR
      · have hpr_val : preisach P.q P.vNat ν_star I' t = descBranch P ν_hi (I₀ u) := by
          rw [ht_eq, hpr_desc n u ⟨hgt.le, hu_lt.le⟩]
        rw [hpr_val]
        have h1 := (hode_desc u ⟨hgt, hu_lt⟩).2.comp t ((hasDerivAt_id' t).sub_const ((n : ℝ) * p))
        simp only [mul_one] at h1
        refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
        filter_upwards [Ioo_mem_nhds (show (n : ℝ) * p < t by linarith [ht_eq, ht₁, hgt])
          (show t < (n : ℝ) * p + p by linarith [ht_eq, hu_lt])] with s hs
        have h2 := (hshift_eq n (s - (n : ℝ) * p) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
        simpa [add_sub_cancel] using h2
  have hsimple : IsSimplePeriodic I' S' := by
    refine ⟨p, hp, hper, 0, le_rfl, t₁, ⟨ht₁, by linarith⟩, ?_, ?_⟩
    · intro a ha b hb hab
      rw [(heq0p a ⟨ha.1, ha.2.trans (by linarith)⟩).1, (heq0p b ⟨hb.1, hb.2.trans
        (by linarith)⟩).1]
      exact hsmono ha hb hab
    · intro a ha b hb hab
      rw [(heq0p a ⟨ht₁.le.trans ha.1, by simpa using ha.2⟩).1,
        (heq0p b ⟨ht₁.le.trans hb.1, by simpa using hb.2⟩).1]
      exact hsanti ⟨ha.1, by simpa using ha.2⟩ ⟨hb.1, by simpa using hb.2⟩ hab
  exact ⟨I', S', heq0p, hsol, hsimple⟩

/-- Uniform Lipschitz bound on `I` and `S` for any solution on `[0, ∞)`. -/
private lemma isSolution_lipschitz {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |I a - I b| ≤ (P.β + P.δ + P.μ + P.vNat + P.qMax + 1) * |a - b| ∧
    |S a - S b| ≤ (P.β + P.δ + P.μ + P.vNat + P.qMax + 1) * |a - b| := by
  have hβ := P.β_pos; have hδ := params_δ_pos P; have hμ := P.μ_pos; have hqM := params_qMax_pos P
  have hvN := P.vNat_nonneg
  set L_all := P.β + P.δ + P.μ + P.vNat + P.qMax + 1
  constructor
  · have hbdI : ∀ t, 0 ≤ t → |P.β * I t * S t - P.δ * I t| ≤ L_all := fun t ht => by
      have hd := h.mem_domain_of_nonneg ht
      have hI1 : I t ≤ 1 := by linarith [hd.2.1, hd.2.2]
      have hS1 : S t ≤ 1 := by linarith [hd.1, hd.2.2]
      have hIS1 : I t * S t ≤ 1 := by nlinarith [hd.1, hd.2.1, hI1, hS1]
      calc |P.β * I t * S t - P.δ * I t| ≤ |P.β * I t * S t| + |P.δ * I t| := abs_sub _ _
        _ = P.β * (I t * S t) + P.δ * I t := by
            rw [mul_assoc, abs_mul, abs_of_pos hβ, abs_of_pos (mul_pos hd.1 hd.2.1),
              abs_mul, abs_of_pos hδ, abs_of_pos hd.1]
        _ ≤ P.β * 1 + P.δ * 1 := by nlinarith [hβ, hδ, hI1, hIS1]
        _ ≤ L_all := by dsimp [L_all]; linarith
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := I)
      (s := Ici 0) (fun t ht => h.hasDerivWithinAt_I t ht)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hbdI t ht) (convex_Ici 0) hb ha
  · have hbdS : ∀ t, 0 ≤ t →
        |-(P.β * I t * S t) - preisach P.q P.vNat ν I t * S t - P.μ * S t + P.μ| ≤ L_all := by
      intro t ht
      have hd := h.mem_domain_of_nonneg ht
      have hI1 : I t ≤ 1 := by linarith [hd.2.1, hd.2.2]
      have hS1 : S t ≤ 1 := by linarith [hd.1, hd.2.2]
      have hIS1 : I t * S t ≤ 1 := by nlinarith [hd.1, hd.2.1, hI1, hS1]
      have hv_ub := preisach_le_vNat_add_qMax h t
      have hv_nn : 0 ≤ preisach P.q P.vNat ν I t := by
        unfold preisach
        have h1 : 0 ≤ ∫ α in plane, P.q α * relay I α (ν α) t :=
          setIntegral_nonneg measurableSet_plane fun α hα => mul_nonneg (P.q_pos α hα).le (by
            rcases relay_eq_zero_or_eq_one (I := I) (α := α) (t := t)
              (h.initialState.2 α hα).1 with h0 | h1 <;> linarith)
        linarith
      rw [abs_le]; constructor
      · have ha1 : P.β * I t * S t ≤ P.β := by nlinarith [hβ, hIS1]
        have ha2 : preisach P.q P.vNat ν I t * S t ≤ P.vNat + P.qMax := by
          have := mul_le_mul hv_ub hS1 hd.2.1.le (by linarith)
          linarith
        have ha3 : P.μ * S t ≤ P.μ := by nlinarith [hμ, hS1]
        dsimp [L_all]; linarith
      · have h2 : 0 ≤ P.β * I t * S t := mul_nonneg (mul_nonneg hβ.le hd.1.le) hd.2.1.le
        have h3 : 0 ≤ preisach P.q P.vNat ν I t * S t := mul_nonneg hv_nn hd.2.1.le
        have h4 : 0 ≤ P.μ * S t := mul_nonneg hμ.le hd.2.1.le
        dsimp [L_all]; linarith
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := S)
      (s := Ici 0) (fun t ht => h.hasDerivWithinAt_S t ht)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hbdS t ht) (convex_Ici 0) hb ha

end Theorem1

/-- **Poincaré–Bendixson-type alternative.** If `R₀ > 1`, every solution either converges to an
endemic equilibrium (`I → x` and `S → δ / β` for an endemic equilibrium `(x, νₑ)`), or there is a
simple periodic solution `(I', S')` of the model, from some initial state, such that the distance
from `(I t, S t)` to the orbit `{(I' τ, S' τ) : τ ≥ 0}` tends to `0`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, Theorem 1. -/
theorem tendsto_endemic_or_periodicOrbit {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (hR : 1 < P.R0) (h : IsSolution P ν I S) :
    (∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
        Tendsto S atTop (𝓝 (P.δ / P.β))) ∨
      ∃ ν' I' S', IsSolution P ν' I' S' ∧ IsSimplePeriodic I' S' ∧
        Tendsto (fun t => infDist (I t, S t) ((fun τ => (I' τ, S' τ)) '' Ici 0)) atTop (𝓝 0) := by
  -- Case 1: `S t` is eventually `≠ δ / β` → `IsSolution.tendsto_endemic_of_eventually_ne`.
  by_cases hev : ∀ᶠ t in atTop, S t ≠ P.δ / P.β
  · obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    obtain ⟨x, νe, heq, hI, hS, _⟩ := h.tendsto_endemic_of_eventually_ne hR (T := max T 0)
      (fun t ht => hT t (le_trans (le_max_left _ _) ht))
    exact Or.inl ⟨x, νe, heq, hI, hS⟩
  have hunb : ∀ T, ∃ t, T ≤ t ∧ S t = P.δ / P.β := by
    intro T
    by_contra hnone; push Not at hnone
    exact hev (eventually_atTop.mpr ⟨T, hnone⟩)
  -- Case 2: solution hits an equilibrium `(I t₀, δ / β)` with `rhsS = 0` → constant for `t ≥ t₀`!
  by_cases hhit : ∃ t₀ ≥ 0, S t₀ = P.δ / P.β ∧ rhsS P ν I S t₀ = 0
  · obtain ⟨t₀, ht₀, hS0, hrhs0⟩ := hhit
    have hconst := eq_const_of_S_eq_and_deriv_eq_zero h ht₀ hS0 hrhs0
    refine Or.inl ⟨I t₀, fun α => relay I α (ν α) t₀,
      isEndemicEquilibrium_of_S_eq_and_rhsS_eq_zero h ht₀ hS0 hrhs0, ?_, ?_⟩
    · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨t₀, fun t ht => (hconst t ht).1.symm⟩)
    · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨t₀, fun t ht => (hconst t ht).2.symm⟩)
  -- Case 3: infinitely many transverse crossings → `CrossingSeq` + `nested_interval_dichotomy`!
  have hnoeq : ∀ t, 0 ≤ t → S t = P.δ / P.β → rhsS P ν I S t ≠ 0 := fun t ht hS hr =>
    hhit ⟨t, ht, hS, hr⟩
  obtain ⟨c⟩ := exists_crossingSeq h hnoeq hunb
  have hbd_I : ∀ n, 0 ≤ I (c.τ n) ∧ I (c.τ n) ≤ 1 := fun n => by
    have hd := h.mem_domain_of_nonneg (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le n)))
    exact ⟨hd.1.le, by linarith [hd.2.1, hd.2.2]⟩
  have hlim_ex : ∃ m_star M_star,
      Tendsto (fun k => I (c.τ (2 * k))) atTop (𝓝 m_star) ∧
      Tendsto (fun k => I (c.τ (2 * k + 1))) atTop (𝓝 M_star) ∧ m_star ≤ M_star := by
    rcases nested_interval_dichotomy h c with ⟨k₀, hcon⟩ | hexp
    · have hm_mono : Monotone (fun j => I (c.τ (2 * (k₀ + j)))) :=
        monotone_nat_of_le_succ fun j => by
          have h1 := (hcon (k₀ + j) (by omega)).1
          have h2 : 2 * (k₀ + (j + 1)) = 2 * (k₀ + j) + 2 := by omega
          rwa [h2]
      have hM_anti : Antitone (fun j => I (c.τ (2 * (k₀ + j) + 1))) :=
        antitone_nat_of_succ_le fun j => by
          have h1 := (hcon (k₀ + j) (by omega)).2
          have h2 : 2 * (k₀ + (j + 1)) + 1 = 2 * (k₀ + j) + 3 := by omega
          rwa [h2]
      have hm_lim := tendsto_atTop_ciSup hm_mono ⟨1, by rintro _ ⟨j, rfl⟩; exact (hbd_I _).2⟩
      have hM_lim := tendsto_atTop_ciInf hM_anti ⟨0, by rintro _ ⟨j, rfl⟩; exact (hbd_I _).1⟩
      refine ⟨⨆ j, I (c.τ (2 * (k₀ + j))), ⨅ j, I (c.τ (2 * (k₀ + j) + 1)), ?_, ?_, ?_⟩
      · exact (tendsto_add_atTop_iff_nat k₀).mp (hm_lim.congr fun j => by
          congr 2; omega)
      · exact (tendsto_add_atTop_iff_nat k₀).mp (hM_lim.congr fun j => by
          congr 2; omega)
      · exact le_of_tendsto_of_tendsto hm_lim hM_lim (Eventually.of_forall fun j =>
          (strictMonoOn_I_asc h c (k₀ + j)).monotoneOn ⟨le_rfl, (c.strictMono (by omega)).le⟩
            ⟨(c.strictMono (by omega)).le, le_rfl⟩ (c.strictMono (by omega)).le)
    · have hm_anti : Antitone (fun k => I (c.τ (2 * k))) :=
        antitone_nat_of_succ_le fun k => by
          have h1 := (hexp k).1.le; have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
          simpa [h2] using h1
      have hM_mono : Monotone (fun k => I (c.τ (2 * k + 1))) :=
        monotone_nat_of_le_succ fun k => by
          have h1 := (hexp k).2.le; have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
          simpa [h2] using h1
      have hm_lim := tendsto_atTop_ciInf hm_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact (hbd_I _).1⟩
      have hM_lim := tendsto_atTop_ciSup hM_mono ⟨1, by rintro _ ⟨k, rfl⟩; exact (hbd_I _).2⟩
      exact ⟨⨅ k, I (c.τ (2 * k)), ⨆ k, I (c.τ (2 * k + 1)), hm_lim, hM_lim,
        le_of_tendsto_of_tendsto hm_lim hM_lim (Eventually.of_forall fun k =>
          (strictMonoOn_I_asc h c k).monotoneOn ⟨le_rfl, (c.strictMono (by omega)).le⟩
            ⟨(c.strictMono (by omega)).le, le_rfl⟩ (c.strictMono (by omega)).le)⟩
  obtain ⟨m_star, M_star, hm_lim, hM_lim, hm_le_M⟩ := hlim_ex
  have hm_pos : 0 < m_star := by
    rcases nested_interval_dichotomy h c with ⟨k₀, hcon⟩ | hexp
    · have hm_ge : ∀ k ≥ k₀, I (c.τ (2 * k₀)) ≤ I (c.τ (2 * k)) := by
        intro k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction j with
        | zero => exact le_rfl
        | succ j ih =>
          have h1 := (hcon (k₀ + j) (by omega)).1
          have h2 : 2 * (k₀ + (j + 1)) = 2 * (k₀ + j) + 2 := by omega
          exact (ih (by omega)).trans (by simpa [h2] using h1)
      have hpos0 : 0 < I (c.τ (2 * k₀)) :=
        (h.mem_domain_of_nonneg (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _)))).1
      exact hpos0.trans_le (ge_of_tendsto hm_lim (eventually_atTop.mpr ⟨k₀, hm_ge⟩))
    · have hM_ge : ∀ k, I (c.τ 1) ≤ I (c.τ (2 * k + 1)) := by
        intro k; induction k with
        | zero => exact le_rfl
        | succ k ih =>
          have h1 := (hexp k).2.le
          have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
          exact ih.trans (by simpa [h2] using h1)
      obtain ⟨m_pos_lb, hm_pos_lb, hmin_lb⟩ := exists_pos_le_min_of_R0_gt_one hR h c hM_ge
      exact hm_pos_lb.trans_le (ge_of_tendsto' hm_lim hmin_lb)
  -- Subcase 3A: `m_star = M_star` → `I t → m_star` → convergence to endemic equilibrium!
  rcases eq_or_lt_of_le hm_le_M with hmM_eq | hmM_lt
  · have hI_lim : Tendsto I atTop (𝓝 m_star) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hm_lim ε hε
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hmM_eq ▸ hM_lim) ε hε
      set K := max K₁ K₂
      have hK : ∀ k ≥ K, dist (I (c.τ (2 * k))) m_star < ε ∧
          dist (I (c.τ (2 * k + 1))) m_star < ε := fun k hk =>
        ⟨hK₁ k (le_trans (le_max_left _ _) hk), hK₂ k (le_trans (le_max_right _ _) hk)⟩
      refine ⟨c.τ (2 * K), fun t ht => ?_⟩
      -- Find `k ≥ K` with `c.τ (2 * k) ≤ t ≤ c.τ (2 * (k + 1))`:
      have hex : ∃ k, K ≤ k ∧ c.τ (2 * k) ≤ t ∧ t ≤ c.τ (2 * (k + 1)) := by
        have hlt : ∃ n, t < c.τ (2 * n) := by
          have h2n : StrictMono (fun n : ℕ => 2 * n) := fun a b hab =>
            Nat.mul_lt_mul_of_pos_left hab (by norm_num)
          obtain ⟨N, hN⟩ := ((c.tendsto_atTop.comp h2n.tendsto_atTop).eventually
            (Ioi_mem_atTop t)).exists
          exact ⟨N, hN⟩
        classical
        set n := Nat.find hlt
        have hn_gt : t < c.τ (2 * n) := Nat.find_spec hlt
        have hn_pos : K < n := by
          by_contra hle; push Not at hle
          have := c.strictMono.monotone (show 2 * n ≤ 2 * K by omega)
          linarith
        refine ⟨n - 1, by omega, ?_, ?_⟩
        · by_contra hlt2; push Not at hlt2
          exact Nat.find_min hlt (show n - 1 < n by omega) hlt2
        · have : 2 * (n - 1 + 1) = 2 * n := by omega
          rw [this]; exact hn_gt.le
      obtain ⟨k, hkK, hlo, hhi⟩ := hex
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [Real.dist_eq]
      rcases le_or_gt t (c.τ (2 * k + 1)) with hmid | hmid
      · have hIlo : I (c.τ (2 * k)) ≤ I t :=
          (strictMonoOn_I_asc h c k).monotoneOn ⟨le_rfl, (c.strictMono (by omega)).le⟩ ⟨hlo,
            hmid⟩ hlo
        have hIhi : I t ≤ I (c.τ (2 * k + 1)) :=
          (strictMonoOn_I_asc h c k).monotoneOn ⟨hlo, hmid⟩ ⟨(c.strictMono (by omega)).le,
            le_rfl⟩ hmid
        have hd1 : |I (c.τ (2 * k)) - m_star| < ε := by simpa [Real.dist_eq] using (hK k hkK).1
        have hd2 : |I (c.τ (2 * k + 1)) - m_star| < ε := by simpa [Real.dist_eq] using (hK k hkK).2
        rw [abs_lt] at hd1 hd2 ⊢; exact ⟨by linarith, by linarith⟩
      · have hIlo : I (c.τ (2 * (k + 1))) ≤ I t := by
          rw [h2k2]
          exact (strictAntiOn_I_desc h c k).antitoneOn ⟨hmid.le, h2k2 ▸ hhi⟩
            ⟨(c.strictMono (by omega)).le, le_rfl⟩ (h2k2 ▸ hhi)
        have hIhi : I t ≤ I (c.τ (2 * k + 1)) :=
          (strictAntiOn_I_desc h c k).antitoneOn ⟨le_rfl, (c.strictMono (by omega)).le⟩
            ⟨hmid.le, h2k2 ▸ hhi⟩ hmid.le
        have hd1 : |I (c.τ (2 * (k + 1))) - m_star| < ε := by
          simpa [Real.dist_eq] using (hK (k + 1) (by omega)).1
        have hd2 : |I (c.τ (2 * k + 1)) - m_star| < ε := by simpa [Real.dist_eq] using (hK k hkK).2
        rw [abs_lt] at hd1 hd2 ⊢; exact ⟨by linarith, by linarith⟩
    obtain ⟨νe, heq, hI', hS'⟩ := tendsto_endemic_of_tendsto_I h c hm_pos hI_lim
    exact Or.inl ⟨m_star, νe, heq, hI', hS'⟩
  -- Subcase 3B: `0 < m_star < M_star` → limit periodic orbit + full-sequence `infDist → 0`!
  -- Shift `c` to a tail `k₀` where `M_k - m_k ≥ (M_star - m_star) / 2` and `m_k ≥ m_star / 2`:
  set amp := (M_star - m_star) / 2
  have hamp : 0 < amp := by positivity
  have hev_m : ∀ᶠ k in atTop, m_star / 2 ≤ I (c.τ (2 * k)) :=
    hm_lim.eventually (Ici_mem_nhds (by linarith))
  have hev_asc : ∀ᶠ k in atTop, amp ≤ I (c.τ (2 * k + 1)) - I (c.τ (2 * k)) :=
    (hM_lim.sub hm_lim).eventually (Ici_mem_nhds (by dsimp [amp]; linarith))
  have hev_desc : ∀ᶠ k in atTop, amp ≤ I (c.τ (2 * k + 1)) - I (c.τ (2 * k + 2)) := by
    have h1 : Tendsto (fun k => I (c.τ (2 * k + 2))) atTop (𝓝 m_star) := by
      have heq : (fun k => I (c.τ (2 * k + 2))) = fun k => I (c.τ (2 * (k + 1))) := by
        ext k; congr 2
      rw [heq]; exact hm_lim.comp (tendsto_add_atTop_nat 1)
    exact (hM_lim.sub h1).eventually (Ici_mem_nhds (by dsimp [amp]; linarith))
  obtain ⟨K₀, hK₀⟩ := (hev_m.and (hev_asc.and hev_desc)).exists_forall_of_atTop
  -- Build shifted `CrossingSeq` starting at index `2 * K₀` so `half_period_bounds` applies for all
  -- `k`!
  let c' : CrossingSeq P ν I S :=
    { τ := fun n => c.τ (2 * K₀ + n)
      τ0_nonneg := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
      strictMono := fun a b hab => c.strictMono (by omega)
      S_eq := fun n => c.S_eq (2 * K₀ + n)
      S_gt := fun k t ht => by
        have h1 : 2 * K₀ + 2 * k = 2 * (K₀ + k) := by omega
        have h2 : 2 * K₀ + (2 * k + 1) = 2 * (K₀ + k) + 1 := by omega
        rw [h1, h2] at ht; exact c.S_gt (K₀ + k) t ht
      S_lt := fun k t ht => by
        have h1 : 2 * K₀ + (2 * k + 1) = 2 * (K₀ + k) + 1 := by omega
        have h2 : 2 * K₀ + (2 * k + 2) = 2 * (K₀ + k) + 2 := by omega
        rw [h1, h2] at ht; exact c.S_lt (K₀ + k) t ht
      rhs_pos := fun k => by
        have h1 : 2 * K₀ + 2 * k = 2 * (K₀ + k) := by omega
        rw [h1]; exact c.rhs_pos (K₀ + k)
      rhs_neg := fun k => by
        have h1 : 2 * K₀ + (2 * k + 1) = 2 * (K₀ + k) + 1 := by omega
        rw [h1]; exact c.rhs_neg (K₀ + k)
      tendsto_atTop := c.tendsto_atTop.comp
        ((tendsto_add_atTop_nat (2 * K₀)).congr fun n => Nat.add_comm n (2 * K₀)) }
  have hm_lim' : Tendsto (fun k => I (c'.τ (2 * k))) atTop (𝓝 m_star) := by
    have heq : (fun k => I (c'.τ (2 * k))) = fun k => I (c.τ (2 * (k + K₀))) := by
      ext k; dsimp [c']; congr 2; omega
    rw [heq]; exact hm_lim.comp (tendsto_add_atTop_nat K₀)
  have hM_lim' : Tendsto (fun k => I (c'.τ (2 * k + 1))) atTop (𝓝 M_star) := by
    have heq : (fun k => I (c'.τ (2 * k + 1))) = fun k => I (c.τ (2 * (k + K₀) + 1)) := by
      ext k; dsimp [c']; congr 2; omega
    rw [heq]; exact hM_lim.comp (tendsto_add_atTop_nat K₀)
  obtain ⟨cT, hcT, CT, hCT, hT_bd⟩ := half_period_bounds h c' (by positivity : 0 < m_star / 2) hamp
    (fun k => by
      have h1 : c'.τ (2 * k) = c.τ (2 * (K₀ + k)) := by dsimp [c']; congr 1; omega
      rw [h1]; exact (hK₀ (K₀ + k) (by omega)).1)
    (fun k => by
      have h1 : c'.τ (2 * k) = c.τ (2 * (K₀ + k)) := by dsimp [c']; congr 1; omega
      have h2 : c'.τ (2 * k + 1) = c.τ (2 * (K₀ + k) + 1) := by dsimp [c']; congr 1; omega
      rw [h1, h2]; exact (hK₀ (K₀ + k) (by omega)).2.1)
    (fun k => by
      have h1 : c'.τ (2 * k + 1) = c.τ (2 * (K₀ + k) + 1) := by dsimp [c']; congr 1; omega
      have h2 : c'.τ (2 * k + 2) = c.τ (2 * (K₀ + k) + 2) := by dsimp [c']; congr 1; omega
      rw [h1, h2]; exact (hK₀ (K₀ + k) (by omega)).2.2)
  obtain ⟨ν_star, ν_hi, hνs, hνh, hν_hi_eq, hν_lo_eq, _, _, hasc_lim, hdesc_lim, hmatch_M,
    hmatch_m⟩ :=
    relay_limit_of_oscillating h c' hm_pos hmM_lt hm_lim' hM_lim'
  -- Extract the canonical periodic limit `(I₀, S₀, t₁, t₂)` along `ψ = id`:
  obtain ⟨_, t₁, t₂, I₀, S₀, _, ht₁, ht₂, _, _, _, hIc, hSc, hI0, hIt1, hIp, hS0, hSt1, hSp,
    hmono, hanti, hbd, hode_asc, hode_desc⟩ :=
    extract_cycle_limit h c' hm_pos hmM_lt hcT hCT hm_lim' hM_lim' hT_bd hνs hνh hasc_lim hdesc_lim
      id strictMono_id
  have ht₁_pos : 0 < t₁ := hcT.trans_le ht₁.1
  have ht₂_pos : 0 < t₂ := hcT.trans_le ht₂.1
  obtain ⟨hsmono, hsanti, hS_gt, hS_lt, hdom⟩ :=
    cycle_limit_properties hm_pos hmM_lt ht₁_pos ht₂_pos hνs hνh hIc hSc hI0 hIt1 hIp hS0 hSt1 hSp
      hmono hanti hbd hode_asc hode_desc
  obtain ⟨I', S', heq0p, hsol', hsimple'⟩ :=
    periodic_solution_of_cycle_limit ht₁_pos ht₂_pos hνs hνh hν_hi_eq hν_lo_eq hmatch_M hmatch_m
      hIc hSc hI0 hIt1 hIp hS0 hSt1 hSp hsmono hsanti hdom hode_asc hode_desc
  refine Or.inr ⟨ν_star, I', S', hsol', hsimple', ?_⟩
  -- Full-sequence `infDist → 0` by contradiction + `extract_cycle_limit` + `branch_ode_unique`!
  set orb : Set (ℝ × ℝ) := (fun τ => (I' τ, S' τ)) '' Ici 0
  rw [Metric.tendsto_atTop]
  by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  -- Build a sequence `s_n → ∞` with `infDist (I (s_n), S (s_n)) orb ≥ ε` and cycle indices `k_n`
  -- strictly increasing!
  have hstep : ∀ n : ℕ, ∃ k s, n ≤ k ∧ c'.τ (2 * k) ≤ s ∧ s ≤ c'.τ (2 * (k + 1)) ∧
      ε ≤ infDist (I s, S s) orb := by
    intro n
    obtain ⟨s, hs_ge, hs_bad⟩ := hbad (c'.τ (2 * n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at hs_bad
    have hlt : ∃ m, s < c'.τ (2 * m) := by
      have h2m : StrictMono (fun m : ℕ => 2 * m) := fun a b hab =>
        Nat.mul_lt_mul_of_pos_left hab (by norm_num)
      obtain ⟨M, hM⟩ := ((c'.tendsto_atTop.comp h2m.tendsto_atTop).eventually
        (Ioi_mem_atTop s)).exists
      exact ⟨M, hM⟩
    classical
    set m := Nat.find hlt
    have hm_gt : s < c'.τ (2 * m) := Nat.find_spec hlt
    have hm_pos : n < m := by
      by_contra hle; push Not at hle
      have := c'.strictMono.monotone (show 2 * m ≤ 2 * n by omega); linarith
    refine ⟨m - 1, s, by omega, ?_, ?_, hs_bad⟩
    · by_contra hlt2; push Not at hlt2
      exact Nat.find_min hlt (show m - 1 < m by omega) hlt2
    · have : 2 * (m - 1 + 1) = 2 * m := by omega
      rw [this]; exact hm_gt.le
  -- Recursively choose strictly increasing `ψ n` and `s_n ∈ [c'.τ (2 * ψ n), c'.τ (2 * (ψ n +
  -- 1))]`:
  choose f_k f_s hf_ge hf_lo hf_hi hf_bad using hstep
  let ψ : ℕ → ℕ := Nat.rec (f_k 0) (fun _ prev => f_k (prev + 1))
  let s_seq : ℕ → ℝ := fun n => match n with | 0 => f_s 0 | n + 1 => f_s (ψ n + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n => by
    change ψ n < f_k (ψ n + 1); exact Nat.lt_of_succ_le (hf_ge (ψ n + 1))
  have hs_in : ∀ n, c'.τ (2 * ψ n) ≤ s_seq n ∧ s_seq n ≤ c'.τ (2 * (ψ n + 1)) ∧
      ε ≤ infDist (I (s_seq n), S (s_seq n)) orb := fun n => by
    cases n with
    | zero => exact ⟨hf_lo 0, hf_hi 0, hf_bad 0⟩
    | succ n => exact ⟨hf_lo (ψ n + 1), hf_hi (ψ n + 1), hf_bad (ψ n + 1)⟩
  obtain ⟨φ, t₁', t₂', I₁, S₁, hφ, ht₁', ht₂', hT1', hT2', hunif', hIc', hSc', hI0', hIt1', hIp',
    hS0', hSt1', hSp', hmono', hanti', hbd', hode_asc', hode_desc'⟩ :=
    extract_cycle_limit h c' hm_pos hmM_lt hcT hCT hm_lim' hM_lim' hT_bd hνs hνh hasc_lim hdesc_lim
      ψ hψ_mono
  have ht₁'_pos : 0 < t₁' := hcT.trans_le ht₁'.1
  have ht₂'_pos : 0 < t₂' := hcT.trans_le ht₂'.1
  obtain ⟨_, _, hS_gt', hS_lt', _⟩ :=
    cycle_limit_properties hm_pos hmM_lt ht₁'_pos ht₂'_pos hνs hνh hIc' hSc' hI0' hIt1' hIp'
      hS0' hSt1' hSp' hmono' hanti' hbd' hode_asc' hode_desc'
  -- Show `(I₁, S₁) = (I₀, S₀)` on `[0, t₁ + t₂]` and `t₁' = t₁`, `t₂' = t₂` by `branch_ode_unique`!
  have hv_asc_lip : ∀ x y, |ascBranch P ν_star x - ascBranch P ν_star y| ≤ P.qMax * |x - y| := by
    intro x y; rcases le_or_gt y x with hle | hgt
    · have hl := ascBranch_mono_and_lip P hνs.1 (fun α hα => (hνs.2 α hα).1) hle
      rw [abs_of_nonneg (sub_nonneg.mpr hl.1), abs_of_nonneg (sub_nonneg.mpr hle)]; exact hl.2
    · have hl := ascBranch_mono_and_lip P hνs.1 (fun α hα => (hνs.2 α hα).1) hgt.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl.1),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]; exact hl.2
  have hv_desc_lip : ∀ x y, |descBranch P ν_hi x - descBranch P ν_hi y| ≤ P.qMax * |x - y| := by
    intro x y; rcases le_or_gt y x with hle | hgt
    · have hl := descBranch_mono_and_lip P hνh.1 (fun α hα => (hνh.2 α hα).1) hle
      rw [abs_of_nonneg (sub_nonneg.mpr hl.1), abs_of_nonneg (sub_nonneg.mpr hle)]; exact hl.2
    · have hl := descBranch_mono_and_lip P hνh.1 (fun α hα => (hνh.2 α hα).1) hgt.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl.1),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]; exact hl.2
  have hv_asc_bd : ∀ x, 0 ≤ ascBranch P ν_star x ∧ ascBranch P ν_star x ≤ P.vNat + P.qMax :=
    fun x => by
    unfold ascBranch
    have hnn : 0 ≤ ∫ α in plane, P.q α * (if α.2 ≤ x then 1 else ν_star α) :=
      setIntegral_nonneg measurableSet_plane fun α hα => mul_nonneg (P.q_pos α hα).le (by
        split_ifs
        · norm_num
        · rcases (hνs.2 α hα).1 with h0 | h1 <;> linarith)
    have hint := integrableOn_q_mul_ite_asc P hνs.1 (fun α hα => (hνs.2 α hα).1) x
    have hub : ∫ α in plane, P.q α * (if α.2 ≤ x then 1 else ν_star α) ≤ P.qMax := by
      calc _ ≤ ∫ α in plane, P.qMax := by
            refine setIntegral_mono_on hint
              (integrableOn_const (lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top).ne
                (C := P.qMax)) measurableSet_plane fun α hα => ?_
            have hle1 : (if α.2 ≤ x then (1 : ℝ) else ν_star α) ≤ 1 := by
              split_ifs
              · rfl
              · rcases (hνs.2 α hα).1 with h0 | h1 <;> linarith
            calc P.q α * _ ≤ P.q α * 1 := mul_le_mul_of_nonneg_left hle1 (P.q_pos α hα).le
              _ = P.q α := mul_one _
              _ ≤ P.qMax := P.q_le α hα
        _ = (volume plane).toReal * P.qMax := by rw [setIntegral_const, smul_eq_mul,
          measureReal_def]
        _ ≤ 1 * P.qMax := mul_le_mul_of_nonneg_right
            (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top volume_plane_le_one)
            (params_qMax_pos P).le
        _ = P.qMax := one_mul _
    exact ⟨by linarith [P.vNat_nonneg], by linarith⟩
  have hv_desc_bd : ∀ x, 0 ≤ descBranch P ν_hi x ∧ descBranch P ν_hi x ≤ P.vNat + P.qMax :=
    fun x => by
    unfold descBranch
    have hnn : 0 ≤ ∫ α in plane, P.q α * (if x ≤ α.1 then 0 else ν_hi α) :=
      setIntegral_nonneg measurableSet_plane fun α hα => mul_nonneg (P.q_pos α hα).le (by
        split_ifs
        · norm_num
        · rcases (hνh.2 α hα).1 with h0 | h1 <;> linarith)
    have hint := integrableOn_q_mul_ite_desc P hνh.1 (fun α hα => (hνh.2 α hα).1) x
    have hub : ∫ α in plane, P.q α * (if x ≤ α.1 then 0 else ν_hi α) ≤ P.qMax := by
      calc _ ≤ ∫ α in plane, P.qMax := by
            refine setIntegral_mono_on hint
              (integrableOn_const (lt_of_le_of_lt volume_plane_le_one ENNReal.one_lt_top).ne
                (C := P.qMax)) measurableSet_plane fun α hα => ?_
            have hle1 : (if x ≤ α.1 then (0 : ℝ) else ν_hi α) ≤ 1 := by
              split_ifs
              · norm_num
              · rcases (hνh.2 α hα).1 with h0 | h1 <;> linarith
            calc P.q α * _ ≤ P.q α * 1 := mul_le_mul_of_nonneg_left hle1 (P.q_pos α hα).le
              _ = P.q α := mul_one _
              _ ≤ P.qMax := P.q_le α hα
        _ = (volume plane).toReal * P.qMax := by rw [setIntegral_const, smul_eq_mul,
          measureReal_def]
        _ ≤ 1 * P.qMax := mul_le_mul_of_nonneg_right
            (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top volume_plane_le_one)
            (params_qMax_pos P).le
        _ = P.qMax := one_mul _
    exact ⟨by linarith [P.vNat_nonneg], by linarith⟩
  have heq_asc := branch_ode_unique (a := 0) (b := min t₁ t₁') (le_min ht₁_pos.le ht₁'_pos.le)
    hv_asc_lip hv_asc_bd
    ⟨hIc.mono (Icc_subset_Icc_right (le_trans (min_le_left _ _) (by linarith))),
     hSc.mono (Icc_subset_Icc_right (le_trans (min_le_left _ _) (by linarith)))⟩
    ⟨hIc'.mono (Icc_subset_Icc_right (le_trans (min_le_right _ _) (by linarith))),
     hSc'.mono (Icc_subset_Icc_right (le_trans (min_le_right _ _) (by linarith)))⟩
    (fun t ht => let hb := hbd t ⟨ht.1, ht.2.trans (le_trans (min_le_left _ _) (by linarith))⟩
      ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩)
    (fun t ht => let hb := hbd' t ⟨ht.1, ht.2.trans (le_trans (min_le_right _ _) (by linarith))⟩
      ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩)
    (fun t ht => hode_asc t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
    (fun t ht => hode_asc' t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)
    ⟨by rw [hI0, hI0'], by rw [hS0, hS0']⟩
  have ht1_eq : t₁' = t₁ := by
    rcases lt_trichotomy t₁' t₁ with hlt | heq | hgt
    · have h1 := (heq_asc t₁' ⟨ht₁'_pos.le, le_min hlt.le le_rfl⟩).2
      rw [hSt1'] at h1; linarith [hS_gt t₁' ⟨ht₁'_pos, hlt⟩]
    · exact heq
    · have h1 := (heq_asc t₁ ⟨ht₁_pos.le, le_min le_rfl hgt.le⟩).2
      rw [hSt1] at h1; linarith [hS_gt' t₁ ⟨ht₁_pos, hgt⟩]
  subst ht1_eq
  have heq_desc := branch_ode_unique (a := t₁') (b := min (t₁' + t₂) (t₁' + t₂'))
    (le_min (by linarith) (by linarith)) hv_desc_lip hv_desc_bd
    ⟨hIc.mono (Icc_subset_Icc ht₁'_pos.le (min_le_left _ _)),
     hSc.mono (Icc_subset_Icc ht₁'_pos.le (min_le_left _ _))⟩
    ⟨hIc'.mono (Icc_subset_Icc ht₁'_pos.le (min_le_right _ _)),
     hSc'.mono (Icc_subset_Icc ht₁'_pos.le (min_le_right _ _))⟩
    (fun t ht => let hb := hbd t ⟨ht₁'_pos.le.trans ht.1, ht.2.trans (min_le_left _ _)⟩
      ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩)
    (fun t ht => let hb := hbd' t ⟨ht₁'_pos.le.trans ht.1, ht.2.trans (min_le_right _ _)⟩
      ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩)
    (fun t ht => hode_desc t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
    (fun t ht => hode_desc' t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)
    ⟨by rw [hIt1, hIt1'], by rw [hSt1, hSt1']⟩
  have ht2_eq : t₂' = t₂ := by
    rcases lt_trichotomy t₂' t₂ with hlt | heq | hgt
    · have h1 := (heq_desc (t₁' + t₂') ⟨by linarith, le_min (by linarith) le_rfl⟩).2
      rw [hSp'] at h1; linarith [hS_lt (t₁' + t₂') ⟨by linarith, by linarith⟩]
    · exact heq
    · have h1 := (heq_desc (t₁' + t₂) ⟨by linarith, le_min le_rfl (by linarith)⟩).2
      rw [hSp] at h1; linarith [hS_lt' (t₁' + t₂) ⟨by linarith, by linarith⟩]
  subst ht2_eq
  -- Now extract a convergent subsequence of `u_n := s_seq (φ n) - c'.τ (2 * ψ (φ n)) ∈ [0, 2 *
  -- CT]`!
  set u_seq : ℕ → ℝ := fun n => s_seq (φ n) - c'.τ (2 * ψ (φ n))
  have hu_mem : ∀ n, u_seq n ∈ Icc (0 : ℝ) (2 * CT) := fun n => by
    have h1 := hs_in (φ n)
    have h2 := hT_bd (ψ (φ n))
    have h2k : 2 * (ψ (φ n) + 1) = 2 * ψ (φ n) + 2 := by omega
    refine ⟨by dsimp [u_seq]; linarith [h1.1], ?_⟩
    dsimp [u_seq]; rw [h2k] at h1; linarith [h1.2.1, h2.2.1, h2.2.2.2]
  obtain ⟨u_star, hu_star, η, hη, hu_lim⟩ := isCompact_Icc.tendsto_subseq hu_mem
  have hu_le_p : u_star ≤ t₁' + t₂' := by
    refine le_of_tendsto_of_tendsto hu_lim ((hT1'.add hT2').comp hη.tendsto_atTop)
      (Eventually.of_forall fun j => ?_)
    have h1 := hs_in (φ (η j))
    have h2k : 2 * (ψ (φ (η j)) + 1) = 2 * ψ (φ (η j)) + 2 := by omega
    rw [h2k] at h1; dsimp [u_seq]; linarith [h1.2.1]
  -- By uniform convergence `hunif'` + continuity of `(I₁, S₁)` at `u_star`:
  have hmem_orb : (I₁ u_star, S₁ u_star) ∈ orb := by
    have hIeq : I₁ u_star = I₀ u_star ∧ S₁ u_star = S₀ u_star := by
      rcases le_or_gt u_star t₁' with hle | hgt
      · have h1 := heq_asc u_star ⟨hu_star.1, le_min hle hle⟩; exact ⟨h1.1.symm, h1.2.symm⟩
      · have h1 := heq_desc u_star ⟨hgt.le, le_min hu_le_p hu_le_p⟩; exact ⟨h1.1.symm, h1.2.symm⟩
    refine ⟨u_star, hu_star.1, ?_⟩
    dsimp only
    rw [(heq0p u_star ⟨hu_star.1, hu_le_p⟩).1, (heq0p u_star ⟨hu_star.1, hu_le_p⟩).2,
      hIeq.1, hIeq.2]
  -- Pick `j` large enough that `dist (I (s_seq (φ (η j))), S (s_seq (φ (η j)))) (I₁ u_star, S₁
  -- u_star) < ε`!
  have hcont_I1 : ContinuousWithinAt I₁ (Icc 0 (t₁' + t₂')) u_star := hIc' u_star ⟨hu_star.1,
    hu_le_p⟩
  have hcont_S1 : ContinuousWithinAt S₁ (Icc 0 (t₁' + t₂')) u_star := hSc' u_star ⟨hu_star.1,
    hu_le_p⟩
  -- Even simpler: use `hunif'` at `u_seq (η j)` and continuity of `I₁, S₁` (or `hI_lip, hS_lip` at
  -- `u_star`)!
  obtain ⟨N₁, hN₁⟩ := (hunif' (ε / 2) (by positivity)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu_lim
    (ε / (2 * (P.β + P.δ + P.μ + P.vNat + P.qMax + 1)))
    (by have := P.β_pos; have := params_δ_pos P; have := P.μ_pos; have := P.vNat_nonneg
        have := params_qMax_pos P; positivity)
  set j := max N₁ N₂
  have hj1_u := hN₁ (η j) (le_trans (le_max_left _ _) (hη.id_le j)) u_star hu_star
  have hj2 := hN₂ j (le_max_right _ _)
  -- Wait: we need `|I (c'.τ (2 * ψ (φ (η j))) + u_seq (η j)) - I (c'.τ (2 * ψ (φ (η j))) + u_star)|
  -- < ε / 2`:
  set L_all := P.β + P.δ + P.μ + P.vNat + P.qMax + 1
  have hL_all : 0 < L_all := by
    have := P.β_pos; have := params_δ_pos P; have := P.μ_pos; have := P.vNat_nonneg
    have := params_qMax_pos P; positivity
  have ht_nn' : ∀ n, 0 ≤ c'.τ n := fun n =>
    c'.τ0_nonneg.trans (c'.strictMono.monotone (Nat.zero_le n))
  have hdist_I : |I (s_seq (φ (η j))) - I₁ u_star| < ε := by
    have hmvt := (isSolution_lipschitz h (le_trans (ht_nn' (2 * ψ (φ (η j)))) (hs_in (φ (η j))).1)
      (add_nonneg (ht_nn' (2 * ψ (φ (η j)))) hu_star.1)).1
    have hsub : s_seq (φ (η j)) - (c'.τ (2 * ψ (φ (η j))) + u_star) = u_seq (η j) - u_star := by
      dsimp [u_seq]; ring
    rw [hsub] at hmvt
    have hdu : |u_seq (η j) - u_star| < ε / (2 * L_all) := by simpa [Real.dist_eq] using hj2
    have hstep1 : |I (s_seq (φ (η j))) - I (c'.τ (2 * ψ (φ (η j))) + u_star)| < ε / 2 := by
      calc _ ≤ L_all * |u_seq (η j) - u_star| := hmvt
        _ < L_all * (ε / (2 * L_all)) := mul_lt_mul_of_pos_left hdu hL_all
        _ = ε / 2 := by field_simp [hL_all.ne']
    linarith [abs_sub_le (I (s_seq (φ (η j)))) (I (c'.τ (2 * ψ (φ (η j))) + u_star)) (I₁ u_star),
      hj1_u.1]
  have hdist_S : |S (s_seq (φ (η j))) - S₁ u_star| < ε := by
    have hmvt := (isSolution_lipschitz h (le_trans (ht_nn' (2 * ψ (φ (η j)))) (hs_in (φ (η j))).1)
      (add_nonneg (ht_nn' (2 * ψ (φ (η j)))) hu_star.1)).2
    have hsub : s_seq (φ (η j)) - (c'.τ (2 * ψ (φ (η j))) + u_star) = u_seq (η j) - u_star := by
      dsimp [u_seq]; ring
    rw [hsub] at hmvt
    have hdu : |u_seq (η j) - u_star| < ε / (2 * L_all) := by simpa [Real.dist_eq] using hj2
    have hstep1 : |S (s_seq (φ (η j))) - S (c'.τ (2 * ψ (φ (η j))) + u_star)| < ε / 2 := by
      calc _ ≤ L_all * |u_seq (η j) - u_star| := hmvt
        _ < L_all * (ε / (2 * L_all)) := mul_lt_mul_of_pos_left hdu hL_all
        _ = ε / 2 := by field_simp [hL_all.ne']
    linarith [abs_sub_le (S (s_seq (φ (η j)))) (S (c'.τ (2 * ψ (φ (η j))) + u_star)) (S₁ u_star),
      hj1_u.2]
  have hinf_lt : infDist (I (s_seq (φ (η j))), S (s_seq (φ (η j)))) orb < ε := by
    calc infDist (I (s_seq (φ (η j))), S (s_seq (φ (η j)))) orb
        ≤ dist (I (s_seq (φ (η j))), S (s_seq (φ (η j)))) (I₁ u_star, S₁ u_star) :=
          infDist_le_dist_of_mem hmem_orb
      _ < ε := by
          change max (dist (I (s_seq (φ (η j)))) (I₁ u_star))
            (dist (S (s_seq (φ (η j)))) (S₁ u_star)) < ε
          rw [max_lt_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨hdist_I, hdist_S⟩
  linarith [(hs_in (φ (η j))).2.2]

/-! ### Section 4: Global convergence for narrow hysteresis loops (Theorem 2) -/

/-- Explicit positive width threshold used in `tendsto_endemic_of_hasConvexLoops`. -/
private noncomputable def loopWidthThreshold (β γ μ vNat M : ℝ) : ℝ :=
  if 0 < β * μ - (γ + μ) * (μ + vNat) then
    let δ := γ + μ
    let Ss := δ / β
    let cStar := (β * μ - δ * (μ + vNat)) / (δ * (β + M))
    let c1 := min (Ss / 2) (Real.sqrt Ss / 8)
    let K := μ / Ss + (β + M) / c1
    let c0 := min (1 / 64 : ℝ) ((μ / Ss) * c1 ^ 2 / (8 * K))
    let eps := min (cStar / 2) (β * c0 * cStar / (4 * M))
    min (β / 4) (β * eps * c0 / 2)
  else 1

private lemma loopWidthThreshold_pos (β γ μ vNat M : ℝ)
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (_hvNat : 0 ≤ vNat) (hM : 0 < M) :
    0 < loopWidthThreshold β γ μ vNat M := by
  unfold loopWidthThreshold
  split_ifs with hnum
  · have hδ : 0 < γ + μ := by positivity
    have hSs : 0 < (γ + μ) / β := by positivity
    have hcStar : 0 < (β * μ - (γ + μ) * (μ + vNat)) / ((γ + μ) * (β + M)) := by positivity
    have hc1 : 0 < min (((γ + μ) / β) / 2) (Real.sqrt ((γ + μ) / β) / 8) := by positivity
    have hK : 0 < μ / ((γ + μ) / β) + (β + M) /
        min (((γ + μ) / β) / 2) (Real.sqrt ((γ + μ) / β) / 8) := by positivity
    have hc0 : 0 < min (1 / 64 : ℝ) ((μ / ((γ + μ) / β)) *
        min (((γ + μ) / β) / 2) (Real.sqrt ((γ + μ) / β) / 8) ^ 2 /
        (8 * (μ / ((γ + μ) / β) + (β + M) /
          min (((γ + μ) / β) / 2) (Real.sqrt ((γ + μ) / β) / 8)))) := by positivity
    positivity
  · exact one_pos

/-- Upper bounds on the rectangle integral `∬_{I₁ < α₁ < x < α₂ < I₂} q α` in terms of `qMax`
and `loopWidth P.q`. -/
private lemma loopWidth_box_bounds (P : Params) {I₁ I₂ x : ℝ}
    (hI₁ : 0 ≤ I₁) (hI₁₂ : I₁ < I₂) (hI₂ : I₂ ≤ 1) (hx : x ∈ Icc I₁ I₂) :
    (∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂}, P.q α) ≤
        P.qMax * (x - I₁) * (I₂ - x) ∧
      (∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂}, P.q α) ≤
        loopWidth P.q * (I₂ - I₁) := by
  have hbox_le : ∀ (a b y : ℝ), 0 ≤ a → a < b → b ≤ 1 → y ∈ Icc a b →
      (∫ α in {α : ℝ × ℝ | a < α.1 ∧ α.1 < y ∧ y < α.2 ∧ α.2 < b}, P.q α) ≤
        P.qMax * (y - a) * (b - y) := by
    intro a b y ha hab hb hy
    let R : Set (ℝ × ℝ) := Ioo a y ×ˢ Ioo y b
    have hReq : {α : ℝ × ℝ | a < α.1 ∧ α.1 < y ∧ y < α.2 ∧ α.2 < b} = R := by
      ext ⟨u, v⟩; simp [R, mem_Ioo, and_assoc]
    rw [hReq]
    have hRsub : R ⊆ plane := fun α hα =>
      ⟨ha.trans hα.1.1.le, hα.1.2.trans hα.2.1, hα.2.2.le.trans hb⟩
    have hRmeas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
    have hRfin : volume R < ⊤ :=
      (measure_mono hRsub).trans_lt (volume_plane_le_one.trans_lt ENNReal.one_lt_top)
    have hint_q : IntegrableOn P.q R volume :=
      Measure.integrableOn_of_bounded hRfin.ne P.measurable_q.aestronglyMeasurable
        (ae_restrict_of_forall_mem hRmeas fun α hα => by
          rw [Real.norm_eq_abs, abs_of_pos (P.q_pos α (hRsub hα))]
          exact P.q_le α (hRsub hα))
    have hint_c : IntegrableOn (fun _ : ℝ × ℝ => P.qMax) R volume :=
      integrableOn_const hRfin.ne
    have hvol : (volume R).toReal = (y - a) * (b - y) := by
      simp only [R, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hy.1),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hy.2)]
    calc ∫ α in R, P.q α ≤ ∫ _ in R, P.qMax :=
          setIntegral_mono_on hint_q hint_c hRmeas fun α hα => P.q_le α (hRsub hα)
      _ = (volume R).toReal * P.qMax := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ = P.qMax * (y - a) * (b - y) := by rw [hvol]; ring
  have h1 := hbox_le I₁ I₂ x hI₁ hI₁₂ hI₂ hx
  refine ⟨h1, ?_⟩
  have hD : 0 < I₂ - I₁ := sub_pos.mpr hI₁₂
  have hbdd_in : ∀ p : {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1},
      BddAbove (range fun y : Icc p.1.1 p.1.2 =>
        ∫ α in {α : ℝ × ℝ | p.1.1 < α.1 ∧ α.1 < (y : ℝ) ∧ (y : ℝ) < α.2 ∧ α.2 < p.1.2},
          P.q α) := by
    intro p
    refine ⟨P.qMax * (p.1.2 - p.1.1), ?_⟩
    rintro _ ⟨y, rfl⟩
    have hle := hbox_le p.1.1 p.1.2 y.1 p.2.1 p.2.2.1 p.2.2.2 y.2
    have hqM : 0 ≤ P.qMax := (params_qMax_pos P).le
    have h1y : y.1 - p.1.1 ≤ 1 := by linarith [p.2.1, p.2.2.2, y.2.2]
    have h2y : p.1.2 - y.1 ≤ p.1.2 - p.1.1 := by linarith [y.2.1]
    have hprod : (y.1 - p.1.1) * (p.1.2 - y.1) ≤ 1 * (p.1.2 - p.1.1) :=
      mul_le_mul h1y h2y (sub_nonneg.mpr y.2.2) zero_le_one
    calc ∫ α in {α : ℝ × ℝ | p.1.1 < α.1 ∧ α.1 < (y : ℝ) ∧ (y : ℝ) < α.2 ∧ α.2 < p.1.2}, P.q α
        ≤ P.qMax * ((y.1 - p.1.1) * (p.1.2 - y.1)) := by linarith
      _ ≤ P.qMax * (1 * (p.1.2 - p.1.1)) := mul_le_mul_of_nonneg_left hprod hqM
      _ = P.qMax * (p.1.2 - p.1.1) := by ring
  have hbdd_out : BddAbove (range fun p : {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1} =>
      (⨆ y : Icc p.1.1 p.1.2,
        ∫ α in {α : ℝ × ℝ | p.1.1 < α.1 ∧ α.1 < (y : ℝ) ∧ (y : ℝ) < α.2 ∧ α.2 < p.1.2},
          P.q α) / (p.1.2 - p.1.1)) := by
    refine ⟨P.qMax, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hpD : 0 < p.1.2 - p.1.1 := sub_pos.mpr p.2.2.1
    rw [div_le_iff₀ hpD]
    have hne : Nonempty (Icc p.1.1 p.1.2) := ⟨⟨p.1.1, left_mem_Icc.mpr p.2.2.1.le⟩⟩
    refine ciSup_le fun y => ?_
    have hle := hbox_le p.1.1 p.1.2 y.1 p.2.1 p.2.2.1 p.2.2.2 y.2
    have hqM : 0 ≤ P.qMax := (params_qMax_pos P).le
    have h1y : y.1 - p.1.1 ≤ 1 := by linarith [p.2.1, p.2.2.2, y.2.2]
    have h2y : p.1.2 - y.1 ≤ p.1.2 - p.1.1 := by linarith [y.2.1]
    have hprod : (y.1 - p.1.1) * (p.1.2 - y.1) ≤ 1 * (p.1.2 - p.1.1) :=
      mul_le_mul h1y h2y (sub_nonneg.mpr y.2.2) zero_le_one
    calc ∫ α in {α : ℝ × ℝ | p.1.1 < α.1 ∧ α.1 < (y : ℝ) ∧ (y : ℝ) < α.2 ∧ α.2 < p.1.2}, P.q α
        ≤ P.qMax * ((y.1 - p.1.1) * (p.1.2 - y.1)) := by linarith
      _ ≤ P.qMax * (1 * (p.1.2 - p.1.1)) := mul_le_mul_of_nonneg_left hprod hqM
      _ = P.qMax * (p.1.2 - p.1.1) := by ring
  let p₀ : {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1} := ⟨(I₁, I₂), hI₁, hI₁₂, hI₂⟩
  have hstep1 :
      (∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂}, P.q α) ≤
        ⨆ y : Icc p₀.1.1 p₀.1.2,
          ∫ α in {α : ℝ × ℝ | p₀.1.1 < α.1 ∧ α.1 < (y : ℝ) ∧ (y : ℝ) < α.2 ∧ α.2 < p₀.1.2},
            P.q α :=
    le_ciSup (hbdd_in p₀) ⟨x, hx⟩
  have hstep2 :
      (⨆ y : Icc p₀.1.1 p₀.1.2,
        ∫ α in {α : ℝ × ℝ | p₀.1.1 < α.1 ∧ α.1 < (y : ℝ) ∧ (y : ℝ) < α.2 ∧ α.2 < p₀.1.2},
          P.q α) / (I₂ - I₁) ≤ loopWidth P.q :=
    le_ciSup hbdd_out p₀
  have hstep3 :
      (⨆ y : Icc p₀.1.1 p₀.1.2,
        ∫ α in {α : ℝ × ℝ | p₀.1.1 < α.1 ∧ α.1 < (y : ℝ) ∧ (y : ℝ) < α.2 ∧ α.2 < p₀.1.2},
          P.q α) ≤ loopWidth P.q * (I₂ - I₁) :=
    (div_le_iff₀ hD).mp hstep2
  exact hstep1.trans hstep3

/-- Exact gap between the descending and ascending branches on a constant-amplitude cycle:
`descBranch P ν₁ x - ascBranch P ν₀ x = ∬_{I₁ < α₁ < x < α₂ < I₂} q α`. -/
private lemma branch_gap_eq_box_integral {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) {t_prev t₀ t₁ I₁ I₂ : ℝ}
    (ht_prev : 0 ≤ t_prev) (htp0 : t_prev ≤ t₀) (ht01 : t₀ ≤ t₁)
    (hIp : I t_prev = I₂) (hI0 : I t₀ = I₁) (hI1 : I t₁ = I₂)
    (hanti : AntitoneOn I (Icc t_prev t₀)) (hmono : MonotoneOn I (Icc t₀ t₁))
    {x : ℝ} (hx : x ∈ Icc I₁ I₂) :
    descBranch P (fun α => relay I α (ν α) t₁) x -
        ascBranch P (fun α => relay I α (ν α) t₀) x =
      ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂}, P.q α := by
  let ν₀ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t₀
  let ν₁ : ℝ × ℝ → ℝ := fun α => relay I α (ν α) t₁
  have hν₀_m : AEMeasurable ν₀ (volume.restrict plane) :=
    aemeasurable_relay (I := I) h.initialState.1 t₀
  have hν₁_m : AEMeasurable ν₁ (volume.restrict plane) :=
    aemeasurable_relay (I := I) h.initialState.1 t₁
  have hν₀_01 : ∀ α ∈ plane, ν₀ α = 0 ∨ ν₀ α = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  have hν₁_01 : ∀ α ∈ plane, ν₁ α = 0 ∨ ν₁ α = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  have hint_desc := integrableOn_q_mul_ite_desc P hν₁_m hν₁_01 x
  have hint_asc := integrableOn_q_mul_ite_asc P hν₀_m hν₀_01 x
  have hsub : descBranch P ν₁ x - ascBranch P ν₀ x =
      ∫ α in plane,
        (P.q α * (if x ≤ α.1 then 0 else ν₁ α) - P.q α * (if α.2 ≤ x then 1 else ν₀ α)) := by
    unfold descBranch ascBranch
    rw [add_sub_add_left_eq_sub, ← integral_sub hint_desc hint_asc]
  rw [hsub]
  let B : Set (ℝ × ℝ) := {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂}
  have hI₁_nn : 0 ≤ I₁ := by
    rw [← hI0]; exact (h.mem_domain_of_nonneg (ht_prev.trans htp0)).1.le
  have hI₂_le : I₂ ≤ 1 := by
    rw [← hI1]
    have hd := h.mem_domain_of_nonneg ((ht_prev.trans htp0).trans ht01)
    linarith [hd.2.1, hd.2.2]
  have hBsub : B ⊆ plane := fun α hα =>
    ⟨hI₁_nn.trans hα.1.le, hα.2.1.trans hα.2.2.1, hα.2.2.2.le.trans hI₂_le⟩
  have hBmeas : MeasurableSet B := by
    have hBeq : B = Ioo I₁ x ×ˢ Ioo x I₂ := by
      ext ⟨u, v⟩; simp [B, mem_Ioo, and_assoc]
    rw [hBeq]; exact measurableSet_Ioo.prod measurableSet_Ioo
  have hBind : (∫ α in B, P.q α) = ∫ α in plane, B.indicator P.q α := by
    symm
    rw [setIntegral_indicator hBmeas, Set.inter_eq_right.mpr hBsub]
  change (∫ α in plane, _) = ∫ α in B, P.q α
  rw [hBind]
  refine setIntegral_congr_ae measurableSet_plane ?_
  have hnull1 : volume {α : ℝ × ℝ | α.1 = I₁} = 0 := volume_fst_eq_zero I₁
  have hnull2 : volume {α : ℝ × ℝ | α.2 = I₂} = 0 := volume_snd_eq_zero I₂
  have hnull : volume ({α : ℝ × ℝ | α.1 = I₁} ∪ {α : ℝ × ℝ | α.2 = I₂}) = 0 :=
    measure_union_null hnull1 hnull2
  filter_upwards [compl_mem_ae_iff.mpr hnull] with α hα_not hα
  have hne1 : α.1 ≠ I₁ := fun heq => hα_not (Or.inl heq)
  have hne2 : α.2 ≠ I₂ := fun heq => hα_not (Or.inr heq)
  have hν₁_eq : ν₁ α = if α.2 ≤ I₂ then 1 else ν₀ α := by
    have hr := relay_of_monotoneOn (I := I) (α := α) (ν₀ := ν α)
      hα.2.1 (ht_prev.trans htp0) ht01 hmono
    simpa [ν₁, ν₀, hI1] using hr
  have hν₀_zero : I₁ ≤ α.1 → ν₀ α = 0 := fun hle =>
    relay_eq_zero_of_le (ht_prev.trans htp0) (by rwa [hI0])
  have hν₀_one : α.1 < I₁ → α.2 ≤ I₂ → ν₀ α = 1 := by
    intro hlt1 hle2
    have hr := relay_of_antitoneOn (I := I) (α := α) (ν₀ := ν α)
      hα.2.1 ht_prev htp0 hanti
    have hnot : ¬ I t₀ ≤ α.1 := by rw [hI0]; linarith
    have hp1 : relay I α (ν α) t_prev = 1 :=
      relay_eq_one_of_le hα.2.1 ht_prev (by rwa [hIp])
    simpa [ν₀, hnot, hp1] using hr
  by_cases hαB : α ∈ B
  · rw [Set.indicator_of_mem hαB]
    have h1 : ¬ x ≤ α.1 := not_le.mpr hαB.2.1
    have h2 : ¬ α.2 ≤ x := not_le.mpr hαB.2.2.1
    have h3 : ν₁ α = 1 := by rw [hν₁_eq, ite_eq_left hαB.2.2.2.le]
    have h4 : ν₀ α = 0 := hν₀_zero hαB.1.le
    simp [h1, h2, h3, h4]
  · rw [Set.indicator_of_notMem hαB]
    by_cases hx1 : x ≤ α.1
    · have h2 : ¬ α.2 ≤ x := not_le.mpr (hx1.trans_lt hα.2.1)
      have h4 : ν₀ α = 0 := hν₀_zero (hx.1.trans hx1)
      simp [hx1, h2, h4]
    · push Not at hx1
      by_cases h2x : α.2 ≤ x
      · have h3 : ν₁ α = 1 := by rw [hν₁_eq, ite_eq_left (h2x.trans hx.2)]
        simp [not_le.mpr hx1, h2x, h3]
      · push Not at h2x
        rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
        · by_cases hle2 : α.2 ≤ I₂
          · have h3 : ν₁ α = 1 := by rw [hν₁_eq, ite_eq_left hle2]
            have h4 : ν₀ α = 1 := hν₀_one hlt1 hle2
            simp [not_le.mpr hx1, not_le.mpr h2x, h3, h4]
          · have h3 : ν₁ α = ν₀ α := by rw [hν₁_eq, ite_eq_right hle2]
            simp [not_le.mpr hx1, not_le.mpr h2x, h3]
        · have hgt2 : I₂ < α.2 := by
            rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
            · exact absurd ⟨hgt1, hx1, h2x, hlt2⟩ hαB
            · exact hgt2
          have h3 : ν₁ α = ν₀ α := by rw [hν₁_eq, ite_eq_right (not_le.mpr hgt2)]
          simp [not_le.mpr hx1, not_le.mpr h2x, h3]

/-- Exact energy balance over one full constant-amplitude cycle `[t₀, t₂]`:
`(μ / S*) ∫_{t₀}^{t₂} (S - S*)² / S = (1 / β) ∫_{I₁}^{I₂} (v⁻(x) - v⁺(x)) / x`. -/
private lemma cycle_energy_identity {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) {t₀ t₁ t₂ I₁ I₂ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht12 : t₁ ≤ t₂)
    (hI0 : I t₀ = I₁) (hI1 : I t₁ = I₂) (hI2 : I t₂ = I₁)
    (hS0 : S t₀ = P.δ / P.β) (hS2 : S t₂ = P.δ / P.β)
    (hmono : MonotoneOn I (Icc t₀ t₁)) (hanti : AntitoneOn I (Icc t₁ t₂)) :
    (P.μ / (P.δ / P.β)) * (∫ t in t₀..t₂, (S t - P.δ / P.β) ^ 2 / S t) =
      (1 / P.β) * (∫ x in I₁..I₂,
        (descBranch P (fun α => relay I α (ν α) t₁) x -
          ascBranch P (fun α => relay I α (ν α) t₀) x) / x) := by
  set Ss := P.δ / P.β
  have hβ := P.β_pos
  have hμ := P.μ_pos
  have hδ : 0 < P.δ := add_pos P.γ_pos P.μ_pos
  have hSs : 0 < Ss := div_pos hδ hβ
  let vP := ascBranch P (fun α => relay I α (ν α) t₀)
  let vM := descBranch P (fun α => relay I α (ν α) t₁)
  have hν₀_m := aemeasurable_relay (I := I) h.initialState.1 t₀
  have hν₁_m := aemeasurable_relay (I := I) h.initialState.1 t₁
  have hν₀_01 : ∀ α ∈ plane, relay I α (ν α) t₀ = 0 ∨ relay I α (ν α) t₀ = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  have hν₁_01 : ∀ α ∈ plane, relay I α (ν α) t₁ = 0 ∨ relay I α (ν α) t₁ = 1 :=
    fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  have hvP_cont : Continuous vP := ascBranch_continuous P hν₀_m hν₀_01
  have hvM_cont : Continuous vM := descBranch_continuous P hν₁_m hν₁_01
  have hpr_asc : ∀ t ∈ Icc t₀ t₁, preisach P.q P.vNat ν I t = vP (I t) := by
    intro t ht
    unfold preisach vP ascBranch
    congr 1
    refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
    rw [relay_of_monotoneOn hα.2.1 ht₀ ht.1 (hmono.mono (Icc_subset_Icc_right ht.2))]
  have hpr_desc : ∀ t ∈ Icc t₁ t₂, preisach P.q P.vNat ν I t = vM (I t) := by
    intro t ht
    unfold preisach vM descBranch
    congr 1
    refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
    rw [relay_of_antitoneOn hα.2.1 (ht₀.trans ht01) ht.1 (hanti.mono (Icc_subset_Icc_right ht.2))]
  let H : ℝ → ℝ := fun t =>
    S t - Ss * Real.log (S t) + I t - (P.μ * (1 - Ss) / (Ss * P.β)) * Real.log (I t)
  have hH_deriv : ∀ t ∈ Icc t₀ t₂, HasDerivWithinAt H
      (-(P.μ / Ss) * (S t - Ss) ^ 2 / S t -
        (preisach P.q P.vNat ν I t / (P.β * I t)) * (P.β * I t * S t - P.δ * I t))
      (Ici 0) t := by
    intro t ht
    have ht_nn : 0 ≤ t := ht₀.trans ht.1
    have hd := h.mem_domain_of_nonneg ht_nn
    have hIt_ne : I t ≠ 0 := hd.1.ne'
    have hSt_ne : S t ≠ 0 := hd.2.1.ne'
    have hdI := h.hasDerivWithinAt_I t ht_nn
    have hdS := h.hasDerivWithinAt_S t ht_nn
    have hlogS : HasDerivWithinAt (fun u => Real.log (S u))
        ((-(P.β * I t * S t) - preisach P.q P.vNat ν I t * S t - P.μ * S t + P.μ) / S t)
        (Ici 0) t := by
      have h1 := (Real.hasDerivAt_log hSt_ne).comp_hasDerivWithinAt t hdS
      exact h1.congr_deriv (by ring)
    have hlogI : HasDerivWithinAt (fun u => Real.log (I u))
        ((P.β * I t * S t - P.δ * I t) / I t) (Ici 0) t := by
      have h1 := (Real.hasDerivAt_log hIt_ne).comp_hasDerivWithinAt t hdI
      exact h1.congr_deriv (by ring)
    have hcomb := ((hdS.sub (hlogS.const_mul Ss)).add hdI).sub
      (hlogI.const_mul (P.μ * (1 - Ss) / (Ss * P.β)))
    refine hcomb.congr_deriv ?_
    have hSs_eq : P.δ = P.β * Ss := by dsimp [Ss]; field_simp [hβ.ne']
    rw [hSs_eq]
    field_simp [hβ.ne', hSs.ne', hIt_ne, hSt_ne]
    ring
  have hIc : ContinuousOn I (Icc t₀ t₂) :=
    (continuousOn_I_of_isSolution h).mono (fun t ht => ht₀.trans ht.1)
  have hSc : ContinuousOn S (Icc t₀ t₂) :=
    (continuousOn_S_of_isSolution h).mono (fun t ht => ht₀.trans ht.1)
  have hI_pos_on : ∀ t ∈ Icc t₀ t₂, 0 < I t := fun t ht => (h.mem_domain_of_nonneg
    (ht₀.trans ht.1)).1
  have hS_pos_on : ∀ t ∈ Icc t₀ t₂, 0 < S t := fun t ht =>
    (h.mem_domain_of_nonneg (ht₀.trans ht.1)).2.1
  have hpr_cont_asc : ContinuousOn (preisach P.q P.vNat ν I) (Icc t₀ t₁) :=
    (hvP_cont.continuousOn.comp (hIc.mono (Icc_subset_Icc_right ht12)) (mapsTo_univ _ _)).congr
      fun t ht => hpr_asc t ht
  have hpr_cont_desc : ContinuousOn (preisach P.q P.vNat ν I) (Icc t₁ t₂) :=
    (hvM_cont.continuousOn.comp (hIc.mono (Icc_subset_Icc_left ht01)) (mapsTo_univ _ _)).congr
      fun t ht => hpr_desc t ht
  have hH_ftc : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ t₂ →
      ContinuousOn (preisach P.q P.vNat ν I) (Icc a b) →
      (∫ t in a..b, (-(P.μ / Ss) * (S t - Ss) ^ 2 / S t -
        (preisach P.q P.vNat ν I t / (P.β * I t)) * (P.β * I t * S t - P.δ * I t))) =
        H b - H a := by
    intro a b ha hab hb hprc
    have hHc : ContinuousOn H (Icc a b) := by
      have hIc' := hIc.mono (Icc_subset_Icc ha hb)
      have hSc' := hSc.mono (Icc_subset_Icc ha hb)
      exact ((hSc'.sub (continuousOn_const.mul
        (hSc'.log fun t ht => (hS_pos_on t ⟨ha.trans ht.1, ht.2.trans hb⟩).ne'))).add hIc').sub
        (continuousOn_const.mul
          (hIc'.log fun t ht => (hI_pos_on t ⟨ha.trans ht.1, ht.2.trans hb⟩).ne'))
    have hderiv_int : ∀ t ∈ Ioo a b, HasDerivAt H
        (-(P.μ / Ss) * (S t - Ss) ^ 2 / S t -
          (preisach P.q P.vNat ν I t / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt (ht₀.trans ha) ht.1
      exact (hH_deriv t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩).hasDerivAt
        (Ici_mem_nhds ht_pos)
    have hint : IntervalIntegrable (fun t => -(P.μ / Ss) * (S t - Ss) ^ 2 / S t -
        (preisach P.q P.vNat ν I t / (P.β * I t)) * (P.β * I t * S t - P.δ * I t))
        volume a b := by
      have hIc' := hIc.mono (Icc_subset_Icc ha hb)
      have hSc' := hSc.mono (Icc_subset_Icc ha hb)
      have hcont : ContinuousOn (fun t => -(P.μ / Ss) * (S t - Ss) ^ 2 / S t -
          (preisach P.q P.vNat ν I t / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) (Icc a b) := by
        refine (((continuousOn_const.mul ((hSc'.sub continuousOn_const).pow 2)).div hSc'
          fun t ht => (hS_pos_on t ⟨ha.trans ht.1, ht.2.trans hb⟩).ne').sub ?_)
        refine (hprc.div (continuousOn_const.mul hIc') fun t ht =>
          mul_ne_zero hβ.ne' (hI_pos_on t ⟨ha.trans ht.1, ht.2.trans hb⟩).ne').mul ?_
        exact ((continuousOn_const.mul hIc').mul hSc').sub (continuousOn_const.mul hIc')
      exact hcont.intervalIntegrable_of_Icc hab
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hHc hderiv_int hint
  have hH02 : H t₂ = H t₀ := by simp only [H, hI0, hI2, hS0, hS2]
  have hftc1 := hH_ftc t₀ t₁ le_rfl ht01 ht12 hpr_cont_asc
  have hftc2 := hH_ftc t₁ t₂ ht01 ht12 le_rfl hpr_cont_desc
  have hint_S1 : IntervalIntegrable (fun t => -(P.μ / Ss) * (S t - Ss) ^ 2 / S t) volume t₀ t₁ :=
    ((continuousOn_const.mul (((hSc.mono (Icc_subset_Icc_right ht12)).sub
      continuousOn_const).pow 2)).div (hSc.mono (Icc_subset_Icc_right ht12))
      fun t ht => (hS_pos_on t ⟨ht.1, ht.2.trans ht12⟩).ne').intervalIntegrable_of_Icc ht01
  have hint_S2 : IntervalIntegrable (fun t => -(P.μ / Ss) * (S t - Ss) ^ 2 / S t) volume t₁ t₂ :=
    ((continuousOn_const.mul (((hSc.mono (Icc_subset_Icc_left ht01)).sub
      continuousOn_const).pow 2)).div (hSc.mono (Icc_subset_Icc_left ht01))
      fun t ht => (hS_pos_on t ⟨ht01.trans ht.1, ht.2⟩).ne').intervalIntegrable_of_Icc ht12
  have hint_P1 : IntervalIntegrable (fun t =>
      (preisach P.q P.vNat ν I t / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) volume t₀ t₁ := by
    have hIc1 := hIc.mono (Icc_subset_Icc_right ht12)
    have hSc1 := hSc.mono (Icc_subset_Icc_right ht12)
    exact ((hpr_cont_asc.div (continuousOn_const.mul hIc1) fun t ht =>
      mul_ne_zero hβ.ne' (hI_pos_on t ⟨ht.1, ht.2.trans ht12⟩).ne').mul
      (((continuousOn_const.mul hIc1).mul hSc1).sub
        (continuousOn_const.mul hIc1))).intervalIntegrable_of_Icc ht01
  have hint_P2 : IntervalIntegrable (fun t =>
      (preisach P.q P.vNat ν I t / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) volume t₁ t₂ := by
    have hIc2 := hIc.mono (Icc_subset_Icc_left ht01)
    have hSc2 := hSc.mono (Icc_subset_Icc_left ht01)
    exact ((hpr_cont_desc.div (continuousOn_const.mul hIc2) fun t ht =>
      mul_ne_zero hβ.ne' (hI_pos_on t ⟨ht01.trans ht.1, ht.2⟩).ne').mul
      (((continuousOn_const.mul hIc2).mul hSc2).sub
        (continuousOn_const.mul hIc2))).intervalIntegrable_of_Icc ht12
  have hsum_zero :
      (∫ t in t₀..t₂, -(P.μ / Ss) * (S t - Ss) ^ 2 / S t) =
        (∫ t in t₀..t₁, (vP (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) +
        (∫ t in t₁..t₂, (vM (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) := by
    have hsplit1 : (∫ t in t₀..t₁, -(P.μ / Ss) * (S t - Ss) ^ 2 / S t) -
        (∫ t in t₀..t₁, (preisach P.q P.vNat ν I t / (P.β * I t)) *
          (P.β * I t * S t - P.δ * I t)) = H t₁ - H t₀ := by
      rw [← intervalIntegral.integral_sub hint_S1 hint_P1]; exact hftc1
    have hsplit2 : (∫ t in t₁..t₂, -(P.μ / Ss) * (S t - Ss) ^ 2 / S t) -
        (∫ t in t₁..t₂, (preisach P.q P.vNat ν I t / (P.β * I t)) *
          (P.β * I t * S t - P.δ * I t)) = H t₂ - H t₁ := by
      rw [← intervalIntegral.integral_sub hint_S2 hint_P2]; exact hftc2
    have hS_add := intervalIntegral.integral_add_adjacent_intervals hint_S1 hint_S2
    have hP1_eq : (∫ t in t₀..t₁, (preisach P.q P.vNat ν I t / (P.β * I t)) *
          (P.β * I t * S t - P.δ * I t)) =
        (∫ t in t₀..t₁, (vP (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le ht01] at ht; rw [hpr_asc t ht]
    have hP2_eq : (∫ t in t₁..t₂, (preisach P.q P.vNat ν I t / (P.β * I t)) *
          (P.β * I t * S t - P.δ * I t)) =
        (∫ t in t₁..t₂, (vM (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le ht12] at ht; rw [hpr_desc t ht]
    linarith
  have hI₁_pos : 0 < I₁ := hI0 ▸ hI_pos_on t₀ ⟨le_rfl, ht01.trans ht12⟩
  have hI₁₂ : I₁ ≤ I₂ := by rw [← hI0, ← hI1]; exact hmono ⟨le_rfl, ht01⟩ ⟨ht01, le_rfl⟩ ht01
  have hsub_asc : (∫ t in t₀..t₁, (vP (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) =
      ∫ x in I₁..I₂, vP x / (P.β * x) := by
    let FP : ℝ → ℝ := fun y => ∫ x in I₁..y, vP x / (P.β * x)
    have hfv : ContinuousOn (fun x => vP x / (P.β * x)) (Ioi 0) :=
      hvP_cont.continuousOn.div (continuousOn_const.mul continuousOn_id)
        fun x hx => mul_ne_zero hβ.ne' hx.ne'
    have hFP_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt FP (vP y / (P.β * y)) y := by
      intro y hy
      have hint : IntervalIntegrable (fun x => vP x / (P.β * x)) volume I₁ y :=
        (hfv.mono fun z (hz : z ∈ uIcc I₁ y) =>
          lt_of_lt_of_le (lt_min hI₁_pos hy) hz.1).intervalIntegrable
      exact intervalIntegral.integral_hasDerivAt_right hint
        (hfv.stronglyMeasurableAtFilter isOpen_Ioi y hy)
        (hfv.continuousAt (Ioi_mem_nhds hy))
    have hcomp_cont : ContinuousOn (fun t => FP (I t)) (Icc t₀ t₁) :=
      ContinuousOn.comp (fun y hy => (hFP_deriv y hy).continuousAt.continuousWithinAt)
        (hIc.mono (Icc_subset_Icc_right ht12))
        (fun t ht => hI_pos_on t ⟨ht.1, ht.2.trans ht12⟩)
    have hcomp_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (fun u => FP (I u))
        ((vP (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht.1
      have hdI : HasDerivAt I (P.β * I t * S t - P.δ * I t) t :=
        (h.hasDerivWithinAt_I t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
      exact (hFP_deriv (I t) (hI_pos_on t ⟨ht.1.le, ht.2.le.trans ht12⟩)).comp t hdI
    have hint_c : IntervalIntegrable (fun t =>
        (vP (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) volume t₀ t₁ :=
      hint_P1.congr fun t ht => by
        rw [uIoc_of_le ht01] at ht; rw [hpr_asc t ⟨ht.1.le, ht.2⟩]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht01 hcomp_cont
      hcomp_deriv hint_c
    simpa [FP, hI0, hI1] using hftc
  have hsub_desc : (∫ t in t₁..t₂, (vM (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) =
      -(∫ x in I₁..I₂, vM x / (P.β * x)) := by
    let FM : ℝ → ℝ := fun y => ∫ x in I₂..y, vM x / (P.β * x)
    have hI₂_pos : 0 < I₂ := hI₁_pos.trans_le hI₁₂
    have hfv : ContinuousOn (fun x => vM x / (P.β * x)) (Ioi 0) :=
      hvM_cont.continuousOn.div (continuousOn_const.mul continuousOn_id)
        fun x hx => mul_ne_zero hβ.ne' hx.ne'
    have hFM_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt FM (vM y / (P.β * y)) y := by
      intro y hy
      have hint : IntervalIntegrable (fun x => vM x / (P.β * x)) volume I₂ y :=
        (hfv.mono fun z (hz : z ∈ uIcc I₂ y) =>
          lt_of_lt_of_le (lt_min hI₂_pos hy) hz.1).intervalIntegrable
      exact intervalIntegral.integral_hasDerivAt_right hint
        (hfv.stronglyMeasurableAtFilter isOpen_Ioi y hy)
        (hfv.continuousAt (Ioi_mem_nhds hy))
    have hcomp_cont : ContinuousOn (fun t => FM (I t)) (Icc t₁ t₂) :=
      ContinuousOn.comp (fun y hy => (hFM_deriv y hy).continuousAt.continuousWithinAt)
        (hIc.mono (Icc_subset_Icc_left ht01))
        (fun t ht => hI_pos_on t ⟨ht01.trans ht.1, ht.2⟩)
    have hcomp_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt (fun u => FM (I u))
        ((vM (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt (ht₀.trans ht01) ht.1
      have hdI : HasDerivAt I (P.β * I t * S t - P.δ * I t) t :=
        (h.hasDerivWithinAt_I t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
      exact (hFM_deriv (I t) (hI_pos_on t ⟨ht01.trans ht.1.le, ht.2.le⟩)).comp t hdI
    have hint_c : IntervalIntegrable (fun t =>
        (vM (I t) / (P.β * I t)) * (P.β * I t * S t - P.δ * I t)) volume t₁ t₂ :=
      hint_P2.congr fun t ht => by
        rw [uIoc_of_le ht12] at ht; rw [hpr_desc t ⟨ht.1.le, ht.2⟩]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht12 hcomp_cont
      hcomp_deriv hint_c
    rw [hftc]; dsimp [FM]; rw [hI1, hI2, intervalIntegral.integral_same, sub_zero,
      intervalIntegral.integral_symm]
  have hLHS_rew : (∫ t in t₀..t₂, -(P.μ / Ss) * (S t - Ss) ^ 2 / S t) =
      -((P.μ / Ss) * ∫ t in t₀..t₂, (S t - Ss) ^ 2 / S t) := by
    have hrew : (fun t => -(P.μ / Ss) * (S t - Ss) ^ 2 / S t) =
        (fun t => (-(P.μ / Ss)) * ((S t - Ss) ^ 2 / S t)) := by ext t; ring
    rw [hrew, intervalIntegral.integral_const_mul]; ring
  have hint_vP : IntervalIntegrable (fun x => vP x / (P.β * x)) volume I₁ I₂ :=
    ((hvP_cont.continuousOn (s := Icc I₁ I₂)).div
      (continuousOn_const.mul continuousOn_id)
      fun x hx => mul_ne_zero hβ.ne' (hI₁_pos.trans_le hx.1).ne').intervalIntegrable_of_Icc hI₁₂
  have hint_vM : IntervalIntegrable (fun x => vM x / (P.β * x)) volume I₁ I₂ :=
    ((hvM_cont.continuousOn (s := Icc I₁ I₂)).div
      (continuousOn_const.mul continuousOn_id)
      fun x hx => mul_ne_zero hβ.ne' (hI₁_pos.trans_le hx.1).ne').intervalIntegrable_of_Icc hI₁₂
  have hRHS_rew : (∫ x in I₁..I₂, vM x / (P.β * x)) - (∫ x in I₁..I₂, vP x / (P.β * x)) =
      (1 / P.β) * ∫ x in I₁..I₂, (vM x - vP x) / x := by
    rw [← intervalIntegral.integral_sub hint_vM hint_vP, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  linarith

private lemma sub_log_one_add_le_half_sq {u : ℝ} (hu : 0 ≤ u) :
    u - Real.log (1 + u) ≤ u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => x - Real.log (1 + x) - x ^ 2 / 2
  have hanti : AntitoneOn f (Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
    · refine ((continuousOn_id.sub
        ((continuousOn_const.add continuousOn_id).log fun x hx =>
          ne_of_gt (by dsimp; linarith [hx.1]))).sub
        ((continuousOn_id.pow 2).div_const 2))
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : 1 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
      exact (((hasDerivAt_id x).sub (((hasDerivAt_id x).const_add 1).log hx1)).sub
        (((hasDerivAt_pow 2 x).div_const 2))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hd : HasDerivAt f (1 - 1 / (1 + x) - x) x := by
        have h1 := ((hasDerivAt_id x).sub (((hasDerivAt_id x).const_add 1).log hx1.ne')).sub
          ((hasDerivAt_pow 2 x).div_const 2)
        refine h1.congr_deriv ?_
        simp only [id_eq]; field_simp [hx1.ne']; ring
      rw [hd.deriv]
      have hsub : 1 - 1 / (1 + x) - x = -(x ^ 2 / (1 + x)) := by field_simp [hx1.ne']; ring
      rw [hsub]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg x) hx1.le)
  have hle := hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp [f] at hle
  simp only [add_zero, Real.log_one, zero_pow (two_ne_zero)] at hle
  linarith

private lemma neg_sub_log_one_sub_le_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - Real.log (1 - u) ≤ u ^ 2 := by
  let f : ℝ → ℝ := fun x => -x - Real.log (1 - x) - x ^ 2
  have hanti : AntitoneOn f (Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
    · refine ((continuousOn_id.neg.sub
        ((continuousOn_const.sub continuousOn_id).log fun x hx =>
          ne_of_gt (by dsimp; linarith [hx.2, hu1]))).sub
        (continuousOn_id.pow 2))
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2, hu1])
      exact (((hasDerivAt_id x).neg.sub (((hasDerivAt_id x).const_sub 1).log hx1)).sub
        (hasDerivAt_pow 2 x)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : 0 < 1 - x := by linarith [hx.2, hu1]
      have hd : HasDerivAt f (-1 + 1 / (1 - x) - 2 * x) x := by
        have h1 := ((hasDerivAt_id x).neg.sub (((hasDerivAt_id x).const_sub 1).log hx1.ne')).sub
          (hasDerivAt_pow 2 x)
        refine h1.congr_deriv ?_
        simp only [id_eq]; field_simp [hx1.ne']; ring
      rw [hd.deriv]
      have hsub : -1 + 1 / (1 - x) - 2 * x = x * (2 * x - 1) / (1 - x) := by
        field_simp [hx1.ne']; ring
      rw [hsub]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hx.1.le (by linarith [hx.2, hu1])) hx1.le
  have hle := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp [f] at hle
  simp only [sub_zero, Real.log_one, zero_pow (two_ne_zero)] at hle
  linarith

/-- Given `|S t_x - S*| ≥ c₁ (I₂ - I₁)` on a branch half-cycle `[a, b]` with `S a = S*`,
the dissipation integral satisfies `(μ / S*) ∫_a^b (S - S*)² / S ≥ ((μ / S*) c₁² / (8 K)) (I₂ -
  I₁)²`. -/
private lemma energy_lower_of_S_dev {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) {a b t_x I₁ I₂ x_star : ℝ} {v : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (htx_mem : t_x ∈ Icc a b)
    (hI₁₂ : I₁ < I₂)
    (hI_in : ∀ t ∈ Icc a b, I t ∈ Icc I₁ I₂)
    (hSa : S a = P.δ / P.β)
    (hv_eq : ∀ t ∈ Icc a b, preisach P.q P.vNat ν I t = v (I t))
    (hv_mono : ∀ x y, x ≤ y → v x ≤ v y ∧ v y - v x ≤ P.qMax * (y - x))
    (hx_mem : x_star ∈ Icc I₁ I₂)
    (hx_eq : P.β * x_star + v x_star = P.μ * (1 - P.δ / P.β) / (P.δ / P.β))
    (hA_lb : min ((P.δ / P.β) / 2) (Real.sqrt (P.δ / P.β) / 8) * (I₂ - I₁) ≤
      |S t_x - P.δ / P.β|) :
    let Ss := P.δ / P.β
    let c1 := min (Ss / 2) (Real.sqrt Ss / 8)
    let K := P.μ / Ss + (P.β + P.qMax) / c1
    ((P.μ / Ss) * c1 ^ 2 / (8 * K)) * (I₂ - I₁) ^ 2 ≤
      (P.μ / Ss) * ∫ t in a..b, (S t - Ss) ^ 2 / S t := by
  intro Ss c1 K
  have hβ := P.β_pos
  have hμ := P.μ_pos
  have hδ : 0 < P.δ := add_pos P.γ_pos P.μ_pos
  have hSs : 0 < Ss := div_pos hδ hβ
  have hqM := params_qMax_pos P
  have hD : 0 < I₂ - I₁ := sub_pos.mpr hI₁₂
  have hc1_pos : 0 < c1 := by positivity
  have hK_pos : 0 < K := by positivity
  set A := |S t_x - Ss|
  have hA_pos : 0 < A := lt_of_lt_of_le (mul_pos hc1_pos hD) hA_lb
  have hSc : ContinuousOn S (Icc a b) :=
    (continuousOn_S_of_isSolution h).mono fun t ht => ha.trans ht.1
  have hS_pos_on : ∀ t ∈ Icc a b, 0 < S t := fun t ht => (h.mem_domain_of_nonneg
    (ha.trans ht.1)).2.1
  have hint_full : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume a b :=
    (((hSc.sub continuousOn_const).pow 2).div hSc
      fun t ht => (hS_pos_on t ht).ne').intervalIntegrable_of_Icc hab.le
  let g : ℝ → ℝ := fun t => |S t - Ss|
  have hg_cont : ContinuousOn g (Icc a t_x) :=
    ((hSc.mono (Icc_subset_Icc_right htx_mem.2)).sub continuousOn_const).abs
  have hga : g a = 0 := by dsimp [g]; rw [hSa, sub_self, abs_zero]
  have hgtx : g t_x = A := rfl
  let E1 : Set ℝ := {t ∈ Icc a t_x | g t ≤ A / 2}
  have hE1_ne : E1.Nonempty := ⟨a, ⟨le_rfl, htx_mem.1⟩, by linarith⟩
  have hE1_bdd : BddAbove E1 := ⟨t_x, fun t ht => ht.1.2⟩
  set t_l := sSup E1
  have htl_mem : t_l ∈ Icc a t_x :=
    ⟨le_csSup hE1_bdd ⟨⟨le_rfl, htx_mem.1⟩, by linarith⟩, csSup_le hE1_ne fun t ht => ht.1.2⟩
  have hE1_closed : IsClosed E1 :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have htl_in : t_l ∈ E1 := hE1_closed.csSup_mem hE1_ne hE1_bdd
  have htl_lt : t_l < t_x := lt_of_le_of_ne htl_mem.2 fun heq => by
    have := htl_in.2; rw [heq, hgtx] at this; linarith
  have hgt_after : ∀ t ∈ Ioc t_l t_x, A / 2 < g t := by
    intro t ht
    by_contra hle; push Not at hle
    have hmem : t ∈ E1 := ⟨⟨htl_mem.1.trans ht.1.le, ht.2⟩, hle⟩
    exact not_lt.mpr (le_csSup hE1_bdd hmem) ht.1
  have hgtl : g t_l = A / 2 := by
    refine le_antisymm htl_in.2 ?_
    have : NeBot (𝓝[Ioo t_l t_x] t_l) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo htl_lt.ne]; exact left_mem_Icc.mpr htl_lt.le)
    have hev : ∀ᶠ t in 𝓝[Ioo t_l t_x] t_l, A / 2 ≤ g t :=
      eventually_nhdsWithin_of_forall fun t ht => (hgt_after t ⟨ht.1, ht.2.le⟩).le
    exact ge_of_tendsto ((hg_cont t_l htl_mem).mono_left
      (nhdsWithin_mono t_l fun t (ht : t ∈ Ioo t_l t_x) => ⟨htl_mem.1.trans ht.1.le, ht.2.le⟩)) hev
  let E2 : Set ℝ := {t ∈ Icc t_l t_x | A ≤ g t}
  have hE2_ne : E2.Nonempty := ⟨t_x, ⟨htl_lt.le, le_rfl⟩, le_rfl⟩
  have hE2_bdd : BddBelow E2 := ⟨t_l, fun t ht => ht.1.1⟩
  set t_r := sInf E2
  have htr_mem : t_r ∈ Icc t_l t_x :=
    ⟨le_csInf hE2_ne fun t ht => ht.1.1, csInf_le hE2_bdd ⟨⟨htl_lt.le, le_rfl⟩, le_rfl⟩⟩
  have hE2_closed : IsClosed E2 :=
    (hg_cont.mono (Icc_subset_Icc_left htl_mem.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have htr_in : t_r ∈ E2 := hE2_closed.csInf_mem hE2_ne hE2_bdd
  have htl_lt_tr : t_l < t_r := lt_of_le_of_ne htr_mem.1 fun heq => by
    have := htr_in.2; rw [← heq, hgtl] at this; linarith
  have hg_le_A : ∀ t ∈ Ico t_l t_r, g t < A := by
    intro t ht
    by_contra hge; push Not at hge
    have hmem : t ∈ E2 := ⟨⟨ht.1, ht.2.le.trans htr_mem.2⟩, hge⟩
    exact not_lt.mpr (csInf_le hE2_bdd hmem) ht.2
  have hgtr : g t_r = A := by
    refine le_antisymm ?_ htr_in.2
    have : NeBot (𝓝[Ioo t_l t_r] t_r) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo htl_lt_tr.ne]; exact right_mem_Icc.mpr htl_lt_tr.le)
    have hev : ∀ᶠ t in 𝓝[Ioo t_l t_r] t_r, g t ≤ A :=
      eventually_nhdsWithin_of_forall fun t ht => (hg_le_A t ⟨ht.1.le, ht.2⟩).le
    exact le_of_tendsto ((hg_cont t_r ⟨htl_mem.1.trans htr_mem.1, htr_mem.2⟩).mono_left
      (nhdsWithin_mono t_r fun t (ht : t ∈ Ioo t_l t_r) =>
        ⟨htl_mem.1.trans ht.1.le, ht.2.le.trans htr_mem.2⟩)) hev
  have hg_bounds : ∀ t ∈ Icc t_l t_r, A / 2 ≤ g t ∧ g t ≤ A := by
    intro t ht
    constructor
    · rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact hgtl.ge
      · exact (hgt_after t ⟨hlt, ht.2.trans htr_mem.2⟩).le
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hgtr.le
      · exact (hg_le_A t ⟨ht.1, hlt⟩).le
  have ha_lt_tl : a < t_l := lt_of_le_of_ne htl_mem.1 fun heq => by
    have := hgtl; rw [← heq, hga] at this; linarith
  have hS'_bd : ∀ t ∈ Icc t_l t_r, ‖deriv S t‖ ≤ K * A := by
    intro t ht
    have ht_ab : t ∈ Icc a b :=
      ⟨htl_mem.1.trans ht.1, (ht.2.trans htr_mem.2).trans htx_mem.2⟩
    have ht_pos : 0 < t := lt_of_le_of_lt ha (ha_lt_tl.trans_le ht.1)
    have hdS : HasDerivAt S (-(P.β * I t * S t) - v (I t) * S t - P.μ * S t + P.μ) t := by
      rw [← hv_eq t ht_ab]
      exact (h.hasDerivWithinAt_S t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
    rw [hdS.deriv, Real.norm_eq_abs]
    have hrew : -(P.β * I t * S t) - v (I t) * S t - P.μ * S t + P.μ =
        -(P.μ / Ss) * (S t - Ss) -
          (P.β * (I t - x_star) + (v (I t) - v x_star)) * S t := by
      have h1 : (P.β * x_star + v x_star) * S t = P.μ * (1 - Ss) / Ss * S t :=
        congrArg (· * S t) hx_eq
      have h2 : P.μ * (1 - Ss) / Ss * S t + P.μ * S t = P.μ / Ss * S t := by
        field_simp [hSs.ne']; ring
      have h3 : -(P.μ / Ss) * (S t - Ss) = -(P.μ / Ss * S t) + P.μ := by
        field_simp [hSs.ne']; ring
      linarith
    rw [hrew]
    have hI_diff : |I t - x_star| ≤ I₂ - I₁ := by
      have h1 := hI_in t ht_ab
      rw [abs_le]; exact ⟨by linarith [h1.1, hx_mem.2], by linarith [h1.2, hx_mem.1]⟩
    have hv_diff : |v (I t) - v x_star| ≤ P.qMax * (I₂ - I₁) := by
      rcases le_or_gt (I t) x_star with hle | hgt
      · have hl := hv_mono (I t) x_star hle
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl.1)]
        exact hl.2.trans (mul_le_mul_of_nonneg_left
          (by linarith [hx_mem.2, (hI_in t ht_ab).1]) hqM.le)
      · have hl := hv_mono x_star (I t) hgt.le
        rw [abs_of_nonneg (sub_nonneg.mpr hl.1)]
        exact hl.2.trans (mul_le_mul_of_nonneg_left
          (by linarith [hx_mem.1, (hI_in t ht_ab).2]) hqM.le)
    have hSt_pos := hS_pos_on t ht_ab
    have hSt_le1 : S t ≤ 1 := by
      have hd := h.mem_domain_of_nonneg ht_pos.le; linarith [hd.1, hd.2.2]
    have hg_le := (hg_bounds t ht).2
    have hD_le_A : I₂ - I₁ ≤ A / c1 := (le_div_iff₀ hc1_pos).mpr (by linarith)
    calc |-(P.μ / Ss) * (S t - Ss) - (P.β * (I t - x_star) + (v (I t) - v x_star)) * S t|
        ≤ |-(P.μ / Ss) * (S t - Ss)| +
          |(P.β * (I t - x_star) + (v (I t) - v x_star)) * S t| := abs_sub _ _
      _ = (P.μ / Ss) * g t + |P.β * (I t - x_star) + (v (I t) - v x_star)| * S t := by
          rw [abs_mul, abs_neg, abs_of_pos (div_pos hμ hSs), abs_mul, abs_of_pos hSt_pos]
      _ ≤ (P.μ / Ss) * A + (P.β * |I t - x_star| + |v (I t) - v x_star|) * 1 := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hβ])
      _ ≤ (P.μ / Ss) * A + (P.β + P.qMax) * (I₂ - I₁) := by
          nlinarith [hβ, hqM, hI_diff, hv_diff]
      _ ≤ (P.μ / Ss) * A + (P.β + P.qMax) * (A / c1) := by gcongr
      _ = K * A := by dsimp [K]; ring
  have hdiff_S : A / 2 ≤ |S t_r - S t_l| := by
    have h1 : g t_r - g t_l ≤ |S t_r - S t_l| := by
      have := abs_sub_abs_le_abs_sub (S t_r - Ss) (S t_l - Ss)
      have heq : (S t_r - Ss) - (S t_l - Ss) = S t_r - S t_l := by ring
      rw [heq] at this
      exact this
    linarith
  have hmvt : ‖S t_r - S t_l‖ ≤ (K * A) * ‖t_r - t_l‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (f := S) (s := Icc t_l t_r)
      (fun t ht => ?_) (fun t ht => ?_) (convex_Icc t_l t_r)
      ⟨le_rfl, htl_lt_tr.le⟩ ⟨htl_lt_tr.le, le_rfl⟩
    · have ht_pos : 0 < t := lt_of_le_of_lt ha (ha_lt_tl.trans_le ht.1)
      exact ((h.hasDerivWithinAt_S t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)).differentiableAt
    · exact hS'_bd t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr htl_lt_tr)] at hmvt
  have hdt : 1 / (2 * K) ≤ t_r - t_l := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : A / 2 ≤ K * A * (t_r - t_l) := hdiff_S.trans hmvt
    have h2 : A * (1 / 2) ≤ A * (K * (t_r - t_l)) := by linarith
    have h3 : 1 / 2 ≤ K * (t_r - t_l) := le_of_mul_le_mul_left h2 hA_pos
    linarith
  have hInt_lr : (A / 2) ^ 2 * (t_r - t_l) ≤ ∫ t in t_l..t_r, (S t - Ss) ^ 2 / S t := by
    have hint_lr : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume t_l t_r :=
      hint_full.mono_set (by
        rw [uIcc_of_le htl_lt_tr.le, uIcc_of_le hab.le]
        exact Icc_subset_Icc htl_mem.1 (htr_mem.2.trans htx_mem.2))
    have hmono_int := intervalIntegral.integral_mono_on htl_lt_tr.le intervalIntegrable_const
      hint_lr fun t ht => by
        have ht_ab : t ∈ Icc a b :=
          ⟨htl_mem.1.trans ht.1, (ht.2.trans htr_mem.2).trans htx_mem.2⟩
        have hSt_pos := hS_pos_on t ht_ab
        have hSt_le1 : S t ≤ 1 := by
          have hd := h.mem_domain_of_nonneg (ha.trans ht_ab.1); linarith [hd.1, hd.2.2]
        have hsq : (A / 2) ^ 2 ≤ (S t - Ss) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) (hg_bounds t ht).1 2
          simpa [g, sq_abs] using this
        exact hsq.trans (le_div_self (sq_nonneg _) hSt_pos hSt_le1)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono_int
  have hInt_sub : ∫ t in t_l..t_r, (S t - Ss) ^ 2 / S t ≤
      ∫ t in a..b, (S t - Ss) ^ 2 / S t := by
    have ha_tl : a ≤ t_l := htl_mem.1
    have htr_b : t_r ≤ b := htr_mem.2.trans htx_mem.2
    have h1 : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume a t_l :=
      hint_full.mono_set (by
        rw [uIcc_of_le ha_tl, uIcc_of_le hab.le]
        exact Icc_subset_Icc le_rfl (htl_lt_tr.le.trans htr_b))
    have h2 : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume t_l t_r :=
      hint_full.mono_set (by
        rw [uIcc_of_le htl_lt_tr.le, uIcc_of_le hab.le]
        exact Icc_subset_Icc ha_tl htr_b)
    have h3 : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume t_r b :=
      hint_full.mono_set (by
        rw [uIcc_of_le htr_b, uIcc_of_le hab.le]
        exact Icc_subset_Icc (ha_tl.trans htl_lt_tr.le) le_rfl)
    have h12 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    have hnn1 : 0 ≤ ∫ t in a..t_l, (S t - Ss) ^ 2 / S t :=
      intervalIntegral.integral_nonneg ha_tl fun t ht =>
        div_nonneg (sq_nonneg _) (hS_pos_on t ⟨ht.1, ht.2.trans (htl_lt_tr.le.trans htr_b)⟩).le
    have hnn3 : 0 ≤ ∫ t in t_r..b, (S t - Ss) ^ 2 / S t :=
      intervalIntegral.integral_nonneg htr_b fun t ht =>
        div_nonneg (sq_nonneg _) (hS_pos_on t ⟨(ha_tl.trans htl_lt_tr.le).trans ht.1, ht.2⟩).le
    linarith
  have hA2 : (c1 * (I₂ - I₁)) ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA_lb 2
  calc ((P.μ / Ss) * c1 ^ 2 / (8 * K)) * (I₂ - I₁) ^ 2
      = (P.μ / Ss) * ((c1 * (I₂ - I₁)) ^ 2 / 4 * (1 / (2 * K))) := by ring
    _ ≤ (P.μ / Ss) * (A ^ 2 / 4 * (t_r - t_l)) := by gcongr
    _ = (P.μ / Ss) * ((A / 2) ^ 2 * (t_r - t_l)) := by ring
    _ ≤ (P.μ / Ss) * ∫ t in t_l..t_r, (S t - Ss) ^ 2 / S t :=
        mul_le_mul_of_nonneg_left hInt_lr (div_pos hμ hSs).le
    _ ≤ (P.μ / Ss) * ∫ t in a..b, (S t - Ss) ^ 2 / S t :=
        mul_le_mul_of_nonneg_left hInt_sub (div_pos hμ hSs).le

/-- Lower bound on the dissipation integral `(μ / S*) ∫_{t₀}^{t₂} (S - S*)² / S ≥ c₀ (I₂ - I₁)²`
for a branch half-cycle `[a, b]` whose equilibrium `x_*` satisfies `|I a - x_*| ≥ (I₂ - I₁) / 4`. -/
private lemma half_cycle_energy_lower {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) {a b I₁ I₂ x_star : ℝ} {v : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hI₁_nn : 0 ≤ I₁) (hI₁₂ : I₁ < I₂) (hI₂_le : I₂ ≤ 1)
    (hI_in : ∀ t ∈ Icc a b, I t ∈ Icc I₁ I₂)
    (hSa : S a = P.δ / P.β)
    (hv_eq : ∀ t ∈ Icc a b, preisach P.q P.vNat ν I t = v (I t))
    (hv_mono : ∀ x y, x ≤ y → v x ≤ v y ∧ v y - v x ≤ P.qMax * (y - x))
    (hv_cont : Continuous v)
    (hx_mem : x_star ∈ Icc I₁ I₂)
    (hx_eq : P.β * x_star + v x_star = P.μ * (1 - P.δ / P.β) / (P.δ / P.β))
    (htx : ∃ t_x ∈ Icc a b, I t_x = x_star)
    (hsep : (I₂ - I₁) / 4 ≤ |I a - x_star|) :
    let Ss := P.δ / P.β
    let c1 := min (Ss / 2) (Real.sqrt Ss / 8)
    let K := P.μ / Ss + (P.β + P.qMax) / c1
    let c0 := min (1 / 64 : ℝ) ((P.μ / Ss) * c1 ^ 2 / (8 * K))
    c0 * (I₂ - I₁) ^ 2 ≤ (P.μ / Ss) * ∫ t in a..b, (S t - Ss) ^ 2 / S t := by
  intro Ss c1 K c0
  have hβ := P.β_pos
  have hμ := P.μ_pos
  have hδ : 0 < P.δ := add_pos P.γ_pos P.μ_pos
  have hSs : 0 < Ss := div_pos hδ hβ
  have hD : 0 < I₂ - I₁ := sub_pos.mpr hI₁₂
  obtain ⟨t_x, htx_mem, hItx⟩ := htx
  have hx_pos : 0 < x_star := by rw [← hItx]; exact (h.mem_domain_of_nonneg (ha.trans htx_mem.1)).1
  have hIa_pos : 0 < I a := (h.mem_domain_of_nonneg ha).1
  have hIa_le : I a ≤ 1 := by
    have hd := h.mem_domain_of_nonneg ha; linarith [hd.2.1, hd.2.2]
  have hx_le : x_star ≤ 1 := by
    rw [← hItx]
    have hd := h.mem_domain_of_nonneg (ha.trans htx_mem.1); linarith [hd.2.1, hd.2.2]
  let V : ℝ → ℝ := fun t => lyapunov P.β x_star Ss v (I t) (S t)
  have hIc : ContinuousOn I (Icc a b) :=
    (continuousOn_I_of_isSolution h).mono fun t ht => ha.trans ht.1
  have hSc : ContinuousOn S (Icc a b) :=
    (continuousOn_S_of_isSolution h).mono fun t ht => ha.trans ht.1
  have hS_pos_on : ∀ t ∈ Icc a b, 0 < S t := fun t ht => (h.mem_domain_of_nonneg
    (ha.trans ht.1)).2.1
  have hI_pos_on : ∀ t ∈ Icc a b, 0 < I t := fun t ht => (h.mem_domain_of_nonneg (ha.trans ht.1)).1
  have hint_full : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume a b :=
    (((hSc.sub continuousOn_const).pow 2).div hSc
      fun t ht => (hS_pos_on t ht).ne').intervalIntegrable_of_Icc hab.le
  have hint_sub : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume a t_x :=
    hint_full.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab.le]; exact htx_mem))
  have hint_sub2 : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume t_x b :=
    hint_full.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hab.le]; exact htx_mem))
  have hInt_mono : (P.μ / Ss) * ∫ t in a..t_x, (S t - Ss) ^ 2 / S t ≤
      (P.μ / Ss) * ∫ t in a..b, (S t - Ss) ^ 2 / S t := by
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hμ hSs).le
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_sub hint_sub2]
    have hnn : 0 ≤ ∫ t in t_x..b, (S t - Ss) ^ 2 / S t :=
      intervalIntegral.integral_nonneg htx_mem.2 fun t ht =>
        div_nonneg (sq_nonneg _) (hS_pos_on t ⟨htx_mem.1.trans ht.1, ht.2⟩).le
    linarith
  have hV_drop : V a - V t_x = (P.μ / Ss) * ∫ t in a..t_x, (S t - Ss) ^ 2 / S t := by
    have hVc : ContinuousOn V (Icc a t_x) := by
      have hIc1 := hIc.mono (Icc_subset_Icc_right htx_mem.2)
      have hSc1 := hSc.mono (Icc_subset_Icc_right htx_mem.2)
      have hF_cont : ContinuousOn (fun y => ∫ u in x_star..y, (v u - v x_star) / u) (Ioi 0) := by
        intro y hy
        have hfv : ContinuousOn (fun u => (v u - v x_star) / u) (Ioi 0) :=
          (hv_cont.continuousOn.sub continuousOn_const).div continuousOn_id fun u hu => hu.ne'
        have hint : IntervalIntegrable (fun u => (v u - v x_star) / u) volume x_star y :=
          (hfv.mono fun z (hz : z ∈ uIcc x_star y) =>
            lt_of_lt_of_le (lt_min hx_pos hy) hz.1).intervalIntegrable
        have hd : HasDerivAt (fun z => ∫ u in x_star..z, (v u - v x_star) / u)
            ((v y - v x_star) / y) y :=
          intervalIntegral.integral_hasDerivAt_right hint
            (hfv.stronglyMeasurableAtFilter isOpen_Ioi y hy)
            (hfv.continuousAt (Ioi_mem_nhds hy))
        exact hd.continuousAt.continuousWithinAt
      unfold V lyapunov
      refine (((hSc1.sub (continuousOn_const.mul
        ((hSc1.div_const Ss).log fun t ht =>
          (div_pos (hS_pos_on t ⟨ht.1, ht.2.trans htx_mem.2⟩) hSs).ne'))).add hIc1).sub
        (continuousOn_const.mul ((hIc1.div_const x_star).log fun t ht =>
          (div_pos (hI_pos_on t ⟨ht.1, ht.2.trans htx_mem.2⟩) hx_pos).ne'))).add
        (continuousOn_const.mul (hF_cont.comp hIc1 fun t ht =>
          hI_pos_on t ⟨ht.1, ht.2.trans htx_mem.2⟩))
    have hV_deriv : ∀ t ∈ Ioo a t_x,
        HasDerivAt V (-(P.μ * (S t - Ss) ^ 2 / (Ss * S t))) t := by
      intro t ht
      have ht_mem : t ∈ Icc a b := ⟨ht.1.le, ht.2.le.trans htx_mem.2⟩
      have ht_pos : 0 < t := lt_of_le_of_lt ha ht.1
      have hdI : HasDerivAt I (P.β * I t * S t - P.δ * I t) t :=
        (h.hasDerivWithinAt_I t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
      have hdS : HasDerivAt S (-(P.β * I t * S t) - v (I t) * S t - P.μ * S t + P.μ) t := by
        rw [← hv_eq t ht_mem]
        exact (h.hasDerivWithinAt_S t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
      have hbal : P.μ * (1 - P.δ / P.β) - P.β * (P.δ / P.β) * x_star = (P.δ / P.β) * v x_star := by
        have h1 := congrArg (· * Ss) hx_eq
        have h2 : P.μ * (1 - Ss) / Ss * Ss = P.μ * (1 - Ss) := div_mul_cancel₀ _ hSs.ne'
        rw [h2] at h1
        dsimp [Ss] at h1
        linarith
      exact hasDerivAt_lyapunov hβ hδ hx_pos hv_cont.continuousOn hbal
        (hI_pos_on t ht_mem) (hS_pos_on t ht_mem) hdI hdS
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htx_mem.1 hVc hV_deriv
      (by
        have hrew : (fun t => -(P.μ * (S t - Ss) ^ 2 / (Ss * S t))) =
            (fun t => -(P.μ / Ss) * ((S t - Ss) ^ 2 / S t)) := by ext t; ring
        rw [hrew]; exact hint_sub.const_mul _)
    have hrew : (∫ t in a..t_x, -(P.μ * (S t - Ss) ^ 2 / (Ss * S t))) =
        -((P.μ / Ss) * ∫ t in a..t_x, (S t - Ss) ^ 2 / S t) := by
      have h1 : (fun t => -(P.μ * (S t - Ss) ^ 2 / (Ss * S t))) =
          (fun t => -(P.μ / Ss) * ((S t - Ss) ^ 2 / S t)) := by ext t; ring
      rw [h1, intervalIntegral.integral_const_mul]; ring
    linarith
  have hVa_lb : (I₂ - I₁) ^ 2 / 32 ≤ V a - (Ss + x_star) := by
    have hI_part : (I a - x_star) ^ 2 / 2 ≤ I a - x_star * Real.log (I a / x_star) - x_star := by
      rcases le_or_gt (I a) x_star with hle | hgt
      · have h1 := log_sub_div_ge_sq_left hIa_pos hle hx_le
        have hsq : (x_star - I a) ^ 2 = (I a - x_star) ^ 2 := by ring
        linarith
      · exact log_sub_div_ge_sq_right hx_pos hgt.le hIa_le
    have hint_v_nn : 0 ≤ (1 / P.β) * ∫ u in x_star..I a, (v u - v x_star) / u := by
      refine mul_nonneg (by positivity) ?_
      rcases le_or_gt x_star (I a) with hle | hgt
      · exact intervalIntegral.integral_nonneg hle fun u hu =>
          div_nonneg (sub_nonneg.mpr (hv_mono x_star u hu.1).1) (hx_pos.trans_le hu.1).le
      · rw [intervalIntegral.integral_symm]
        have hnn : 0 ≤ ∫ u in I a..x_star, (v x_star - v u) / u :=
          intervalIntegral.integral_nonneg hgt.le fun u hu =>
            div_nonneg (sub_nonneg.mpr (hv_mono u x_star hu.2).1) (hIa_pos.trans_le hu.1).le
        have hneg : (∫ u in I a..x_star, (v u - v x_star) / u) =
            -(∫ u in I a..x_star, (v x_star - v u) / u) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun u _ => by ring
        linarith
    have hsq : (I₂ - I₁) ^ 2 / 32 ≤ (I a - x_star) ^ 2 / 2 := by
      have : ((I₂ - I₁) / 4) ^ 2 ≤ |I a - x_star| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsep 2
      rw [sq_abs] at this; linarith
    have hVa_eq : V a - (Ss + x_star) =
        (I a - x_star * Real.log (I a / x_star) - x_star) +
          (1 / P.β) * ∫ u in x_star..I a, (v u - v x_star) / u := by
      unfold V lyapunov; rw [hSa, div_self hSs.ne', Real.log_one]; ring
    linarith
  by_cases hA : (I₂ - I₁) ^ 2 / 64 ≤ V a - V t_x
  · have hc0_le : c0 ≤ 1 / 64 := min_le_left _ _
    calc c0 * (I₂ - I₁) ^ 2 ≤ (1 / 64) * (I₂ - I₁) ^ 2 :=
          mul_le_mul_of_nonneg_right hc0_le (sq_nonneg _)
      _ = (I₂ - I₁) ^ 2 / 64 := by ring
      _ ≤ V a - V t_x := hA
      _ = (P.μ / Ss) * ∫ t in a..t_x, (S t - Ss) ^ 2 / S t := hV_drop
      _ ≤ (P.μ / Ss) * ∫ t in a..b, (S t - Ss) ^ 2 / S t := hInt_mono
  · push Not at hA
    have hVt_lb : (I₂ - I₁) ^ 2 / 64 ≤ V t_x - (Ss + x_star) := by linarith
    have hVt_eq : V t_x - (Ss + x_star) = S t_x - Ss - Ss * Real.log (S t_x / Ss) := by
      unfold V lyapunov
      rw [hItx, div_self hx_pos.ne', Real.log_one, intervalIntegral.integral_same]
      ring
    rw [hVt_eq] at hVt_lb
    have hA_lb : c1 * (I₂ - I₁) ≤ |S t_x - Ss| := by
      have hD_le1 : I₂ - I₁ ≤ 1 := by linarith
      rcases le_or_gt Ss (S t_x) with hge | hlt
      · have hu_nn : 0 ≤ (S t_x - Ss) / Ss := div_nonneg (sub_nonneg.mpr hge) hSs.le
        have hlog := sub_log_one_add_le_half_sq hu_nn
        have h1u : 1 + (S t_x - Ss) / Ss = S t_x / Ss := by field_simp [hSs.ne']; ring
        rw [h1u] at hlog
        have hphi : S t_x - Ss - Ss * Real.log (S t_x / Ss) ≤ (S t_x - Ss) ^ 2 / (2 * Ss) := by
          have := mul_le_mul_of_nonneg_left hlog hSs.le
          have hL : Ss * ((S t_x - Ss) / Ss - Real.log (S t_x / Ss)) =
              S t_x - Ss - Ss * Real.log (S t_x / Ss) := by field_simp [hSs.ne']
          have hR : Ss * (((S t_x - Ss) / Ss) ^ 2 / 2) = (S t_x - Ss) ^ 2 / (2 * Ss) := by
            field_simp [hSs.ne']
          linarith
        have hsqA : (Real.sqrt Ss / 8 * (I₂ - I₁)) ^ 2 ≤ |S t_x - Ss| ^ 2 := by
          rw [sq_abs]
          have h1 : (I₂ - I₁) ^ 2 / 64 ≤ (S t_x - Ss) ^ 2 / (2 * Ss) := hVt_lb.trans hphi
          have h2 : (I₂ - I₁) ^ 2 / 64 * (2 * Ss) ≤ (S t_x - Ss) ^ 2 :=
            (le_div_iff₀ (by positivity)).mp h1
          have hsq : (Real.sqrt Ss / 8 * (I₂ - I₁)) ^ 2 = Ss / 64 * (I₂ - I₁) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt hSs.le]; ring
          nlinarith [hSs, sq_nonneg (I₂ - I₁)]
        have hA_ge : Real.sqrt Ss / 8 * (I₂ - I₁) ≤ |S t_x - Ss| := by
          have hpos : 0 ≤ Real.sqrt Ss / 8 * (I₂ - I₁) :=
            mul_nonneg (by positivity) hD.le
          nlinarith only [hsqA, abs_nonneg (S t_x - Ss), hpos]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le).trans hA_ge
      · by_cases hhalf : S t_x ≤ Ss / 2
        · have hA_ge : Ss / 2 ≤ |S t_x - Ss| := by
            rw [abs_of_neg (sub_neg.mpr hlt)]; linarith
          calc c1 * (I₂ - I₁) ≤ (Ss / 2) * (I₂ - I₁) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hD.le
            _ ≤ (Ss / 2) * 1 := mul_le_mul_of_nonneg_left hD_le1 (by positivity)
            _ = Ss / 2 := mul_one _
            _ ≤ |S t_x - Ss| := hA_ge
        · push Not at hhalf
          have hu0 : 0 ≤ (Ss - S t_x) / Ss := div_nonneg (sub_nonneg.mpr hlt.le) hSs.le
          have hu1 : (Ss - S t_x) / Ss ≤ 1 / 2 := by
            rw [div_le_iff₀ hSs]; linarith
          have hlog := neg_sub_log_one_sub_le_sq hu0 hu1
          have h1u : 1 - (Ss - S t_x) / Ss = S t_x / Ss := by field_simp [hSs.ne']; ring
          rw [h1u] at hlog
          have hphi : S t_x - Ss - Ss * Real.log (S t_x / Ss) ≤ (S t_x - Ss) ^ 2 / Ss := by
            have := mul_le_mul_of_nonneg_left hlog hSs.le
            have hL : Ss * (-((Ss - S t_x) / Ss) - Real.log (S t_x / Ss)) =
                S t_x - Ss - Ss * Real.log (S t_x / Ss) := by field_simp [hSs.ne']; ring
            have hR : Ss * ((Ss - S t_x) / Ss) ^ 2 = (S t_x - Ss) ^ 2 / Ss := by
              field_simp [hSs.ne']; ring
            linarith
          have hsqA : (Real.sqrt Ss / 8 * (I₂ - I₁)) ^ 2 ≤ |S t_x - Ss| ^ 2 := by
            rw [sq_abs]
            have h1 : (I₂ - I₁) ^ 2 / 64 ≤ (S t_x - Ss) ^ 2 / Ss := hVt_lb.trans hphi
            have h2 : (I₂ - I₁) ^ 2 / 64 * Ss ≤ (S t_x - Ss) ^ 2 := (le_div_iff₀ hSs).mp h1
            have hsq : (Real.sqrt Ss / 8 * (I₂ - I₁)) ^ 2 = Ss / 64 * (I₂ - I₁) ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt hSs.le]; ring
            linarith
          have hA_ge : Real.sqrt Ss / 8 * (I₂ - I₁) ≤ |S t_x - Ss| := by
            have hpos : 0 ≤ Real.sqrt Ss / 8 * (I₂ - I₁) :=
              mul_nonneg (by positivity) hD.le
            nlinarith only [hsqA, abs_nonneg (S t_x - Ss), hpos]
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le).trans hA_ge
    have hc0_le : c0 ≤ (P.μ / Ss) * c1 ^ 2 / (8 * K) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hc0_le (sq_nonneg _)).trans
      (energy_lower_of_S_dev h ha hab htx_mem hI₁₂ hI_in hSa hv_eq hv_mono hx_mem hx_eq hA_lb)

/-- Upper bound on `(1 / β) ∫_{I₁}^{I₂} (v⁻(x) - v⁺(x)) / x < c₀ (I₂ - I₁)²` when
`loopWidth P.q < loopWidthThreshold P.β P.γ P.μ P.vNat P.qMax`. -/
private lemma cycle_energy_upper_bound {P : Params} {I₁ I₂ : ℝ} {vP vM : ℝ → ℝ}
    (hR : 1 < P.R0)
    (hI₁_pos : 0 < I₁) (hI₁₂ : I₁ < I₂) (hI₂_le : I₂ ≤ 1)
    (hcStar_le : (P.β * P.μ - P.δ * (P.μ + P.vNat)) / (P.δ * (P.β + P.qMax)) ≤ I₂)
    (hv_cont : ContinuousOn (fun x => (vM x - vP x) / x) (Icc I₁ I₂))
    (hv_gap : ∀ x ∈ Icc I₁ I₂,
      vM x - vP x = ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂}, P.q α)
    (hL : loopWidth P.q < loopWidthThreshold P.β P.γ P.μ P.vNat P.qMax) :
    let Ss := P.δ / P.β
    let c1 := min (Ss / 2) (Real.sqrt Ss / 8)
    let K := P.μ / Ss + (P.β + P.qMax) / c1
    let c0 := min (1 / 64 : ℝ) ((P.μ / Ss) * c1 ^ 2 / (8 * K))
    (1 / P.β) * (∫ x in I₁..I₂, (vM x - vP x) / x) < c0 * (I₂ - I₁) ^ 2 := by
  intro Ss c1 K c0
  have hβ := P.β_pos
  have hγ := P.γ_pos
  have hμ := P.μ_pos
  have hδ : 0 < P.δ := add_pos hγ hμ
  have hSs : 0 < Ss := div_pos hδ hβ
  have hqM := params_qMax_pos P
  have hD : 0 < I₂ - I₁ := sub_pos.mpr hI₁₂
  have hnum : 0 < P.β * P.μ - P.δ * (P.μ + P.vNat) := by
    have hden : 0 < P.δ * (P.μ + P.vNat) := mul_pos hδ (by linarith [P.vNat_nonneg])
    have h1 := (one_lt_div hden).mp hR
    linarith
  set cStar := (P.β * P.μ - P.δ * (P.μ + P.vNat)) / (P.δ * (P.β + P.qMax))
  have hcStar_pos : 0 < cStar := by positivity
  have hc1_pos : 0 < c1 := by positivity
  have hK_pos : 0 < K := by positivity
  have hc0_pos : 0 < c0 := by positivity
  set eps := min (cStar / 2) (P.β * c0 * cStar / (4 * P.qMax))
  have heps_pos : 0 < eps := by positivity
  have hL_lt : loopWidth P.q < min (P.β / 4) (P.β * eps * c0 / 2) := by
    have hnum' : 0 < P.β * P.μ - (P.γ + P.μ) * (P.μ + P.vNat) := hnum
    simpa [loopWidthThreshold, hnum', Params.δ, Ss, cStar, c1, K, c0, eps] using hL
  have hL_eps : loopWidth P.q < P.β * eps * c0 / 2 := lt_of_lt_of_le hL_lt (min_le_right _ _)
  have hint_full : IntervalIntegrable (fun x => (vM x - vP x) / x) volume I₁ I₂ :=
    hv_cont.intervalIntegrable_of_Icc hI₁₂.le
  by_cases hD_sm : I₂ - I₁ ≤ cStar / 2
  · have hI₁_ge : cStar / 2 ≤ I₁ := by linarith
    have hpt : ∀ x ∈ Icc I₁ I₂, (vM x - vP x) / x ≤ loopWidth P.q * (I₂ - I₁) / (cStar / 2) := by
      intro x hx
      have hbd := (loopWidth_box_bounds P hI₁_pos.le hI₁₂ hI₂_le hx).2
      rw [← hv_gap x hx] at hbd
      have hnn : 0 ≤ vM x - vP x := by
        rw [hv_gap x hx]
        have hBeq : {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂} =
            Ioo I₁ x ×ˢ Ioo x I₂ := by ext ⟨u, v⟩; simp [mem_Ioo, and_assoc]
        have hBmeas : MeasurableSet {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂} := by
          rw [hBeq]; exact measurableSet_Ioo.prod measurableSet_Ioo
        exact setIntegral_nonneg hBmeas fun α hα =>
          (P.q_pos α ⟨hI₁_pos.le.trans hα.1.le, hα.2.1.trans hα.2.2.1, hα.2.2.2.le.trans hI₂_le⟩).le
      calc (vM x - vP x) / x
          ≤ (vM x - vP x) / (cStar / 2) :=
            div_le_div_of_nonneg_left hnn (by positivity) (hI₁_ge.trans hx.1)
        _ ≤ loopWidth P.q * (I₂ - I₁) / (cStar / 2) :=
            div_le_div_of_nonneg_right hbd (by positivity)
    have hint_le := intervalIntegral.integral_mono_on hI₁₂.le hint_full
      intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hL_cStar : loopWidth P.q < P.β * (cStar / 2) * c0 / 2 :=
      hL_eps.trans_le (by
        have he1 : eps ≤ cStar / 2 := min_le_left _ _
        gcongr)
    calc (1 / P.β) * (∫ x in I₁..I₂, (vM x - vP x) / x)
        ≤ (1 / P.β) * ((I₂ - I₁) * (loopWidth P.q * (I₂ - I₁) / (cStar / 2))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (loopWidth P.q / (P.β * (cStar / 2))) * (I₂ - I₁) ^ 2 := by
          field_simp [hβ.ne', hcStar_pos.ne']
      _ < (c0 / 2) * (I₂ - I₁) ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mpr (by linarith))
            (sq_pos_of_pos hD)
      _ < c0 * (I₂ - I₁) ^ 2 := by nlinarith [hc0_pos, sq_pos_of_pos hD]
  · push Not at hD_sm
    have heps_le_I₂ : eps ≤ I₂ := (min_le_left _ _).trans (by linarith)
    set r := max I₁ eps
    have hI₁_le_r : I₁ ≤ r := le_max_left _ _
    have hr_le_I₂ : r ≤ I₂ := max_le hI₁₂.le heps_le_I₂
    have hr_sub_le : r - I₁ ≤ eps := by
      dsimp [r]
      rcases le_or_gt eps I₁ with hle | hgt
      · rw [max_eq_left hle]; linarith
      · rw [max_eq_right hgt.le]; linarith
    have hint1 : IntervalIntegrable (fun x => (vM x - vP x) / x) volume I₁ r :=
      hint_full.mono_set (by rw [uIcc_of_le hI₁_le_r,
        uIcc_of_le hI₁₂.le]; exact Icc_subset_Icc_right hr_le_I₂)
    have hint2 : IntervalIntegrable (fun x => (vM x - vP x) / x) volume r I₂ :=
      hint_full.mono_set (by rw [uIcc_of_le hr_le_I₂,
        uIcc_of_le hI₁₂.le]; exact Icc_subset_Icc_left hI₁_le_r)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    -- Part 1: `[I₁, r]`, integrand `≤ qMax * (I₂ - I₁)`.
    have hpart1 : (1 / P.β) * (∫ x in I₁..r, (vM x - vP x) / x) < c0 / 2 * (I₂ - I₁) ^ 2 := by
      have hpt1 : ∀ x ∈ Icc I₁ r, (vM x - vP x) / x ≤ P.qMax * (I₂ - I₁) := by
        intro x hx
        have hx_full : x ∈ Icc I₁ I₂ := ⟨hx.1, hx.2.trans hr_le_I₂⟩
        have hbd := (loopWidth_box_bounds P hI₁_pos.le hI₁₂ hI₂_le hx_full).1
        rw [← hv_gap x hx_full] at hbd
        have hx_pos : 0 < x := hI₁_pos.trans_le hx.1
        rw [div_le_iff₀ hx_pos]
        have h1 : x - I₁ ≤ x := by linarith
        have h2 : I₂ - x ≤ I₂ - I₁ := by linarith [hx.1]
        have h3 : P.qMax * (x - I₁) * (I₂ - x) ≤ P.qMax * x * (I₂ - I₁) := by
          have : (x - I₁) * (I₂ - x) ≤ x * (I₂ - I₁) :=
            mul_le_mul h1 h2 (sub_nonneg.mpr hx_full.2) hx_pos.le
          nlinarith [hqM]
        linarith
      have hle := intervalIntegral.integral_mono_on hI₁_le_r hint1 intervalIntegrable_const hpt1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have heps_le2 : eps ≤ P.β * c0 * cStar / (4 * P.qMax) := min_le_right _ _
      calc (1 / P.β) * (∫ x in I₁..r, (vM x - vP x) / x)
          ≤ (1 / P.β) * ((r - I₁) * (P.qMax * (I₂ - I₁))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (1 / P.β) * (eps * (P.qMax * (I₂ - I₁))) := by gcongr
        _ ≤ (1 / P.β) * ((P.β * c0 * cStar / (4 * P.qMax)) * (P.qMax * (I₂ - I₁))) := by gcongr
        _ = (c0 / 2) * (cStar / 2) * (I₂ - I₁) := by field_simp [hβ.ne', hqM.ne']; ring
        _ < (c0 / 2) * (I₂ - I₁) * (I₂ - I₁) := by gcongr
        _ = c0 / 2 * (I₂ - I₁) ^ 2 := by ring
    -- Part 2: `[r, I₂]`, integrand `≤ loopWidth P.q * (I₂ - I₁) / eps`.
    have hpart2 : (1 / P.β) * (∫ x in r..I₂, (vM x - vP x) / x) < c0 / 2 * (I₂ - I₁) ^ 2 := by
      have hpt2 : ∀ x ∈ Icc r I₂, (vM x - vP x) / x ≤ loopWidth P.q * (I₂ - I₁) / eps := by
        intro x hx
        have hx_full : x ∈ Icc I₁ I₂ := ⟨hI₁_le_r.trans hx.1, hx.2⟩
        have hbd := (loopWidth_box_bounds P hI₁_pos.le hI₁₂ hI₂_le hx_full).2
        rw [← hv_gap x hx_full] at hbd
        have hnn : 0 ≤ vM x - vP x := by
          rw [hv_gap x hx_full]
          have hBeq : {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂} =
              Ioo I₁ x ×ˢ Ioo x I₂ := by ext ⟨u, v⟩; simp [mem_Ioo, and_assoc]
          have hBmeas : MeasurableSet {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂} := by
            rw [hBeq]; exact measurableSet_Ioo.prod measurableSet_Ioo
          exact setIntegral_nonneg hBmeas fun α hα =>
            (P.q_pos α ⟨hI₁_pos.le.trans hα.1.le, hα.2.1.trans hα.2.2.1,
              hα.2.2.2.le.trans hI₂_le⟩).le
        calc (vM x - vP x) / x
            ≤ (vM x - vP x) / eps :=
              div_le_div_of_nonneg_left hnn heps_pos ((le_max_right I₁ eps).trans hx.1)
          _ ≤ loopWidth P.q * (I₂ - I₁) / eps :=
              div_le_div_of_nonneg_right hbd heps_pos.le
      have hle := intervalIntegral.integral_mono_on hr_le_I₂ hint2 intervalIntegrable_const hpt2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hL_nn : 0 ≤ loopWidth P.q := by
        have hx0 : (I₁ + I₂) / 2 ∈ Icc I₁ I₂ := ⟨by linarith, by linarith⟩
        have hbd := (loopWidth_box_bounds P hI₁_pos.le hI₁₂ hI₂_le hx0).2
        have hBeq : {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < (I₁ + I₂) / 2 ∧
            (I₁ + I₂) / 2 < α.2 ∧ α.2 < I₂} =
            Ioo I₁ ((I₁ + I₂) / 2) ×ˢ Ioo ((I₁ + I₂) / 2) I₂ := by
          ext ⟨u, v⟩; simp [mem_Ioo, and_assoc]
        have hBmeas : MeasurableSet {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < (I₁ + I₂) / 2 ∧
            (I₁ + I₂) / 2 < α.2 ∧ α.2 < I₂} := by
          rw [hBeq]; exact measurableSet_Ioo.prod measurableSet_Ioo
        have hnn : 0 ≤ ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < (I₁ + I₂) / 2 ∧
            (I₁ + I₂) / 2 < α.2 ∧ α.2 < I₂}, P.q α :=
          setIntegral_nonneg hBmeas fun α hα =>
            (P.q_pos α ⟨hI₁_pos.le.trans hα.1.le, hα.2.1.trans hα.2.2.1,
              hα.2.2.2.le.trans hI₂_le⟩).le
        exact nonneg_of_mul_nonneg_left (hnn.trans hbd) hD
      calc (1 / P.β) * (∫ x in r..I₂, (vM x - vP x) / x)
          ≤ (1 / P.β) * ((I₂ - r) * (loopWidth P.q * (I₂ - I₁) / eps)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (1 / P.β) * ((I₂ - I₁) * (loopWidth P.q * (I₂ - I₁) / eps)) := by
            have h1 : I₂ - r ≤ I₂ - I₁ := by linarith
            gcongr
        _ = (loopWidth P.q / (P.β * eps)) * (I₂ - I₁) ^ 2 := by
            field_simp [hβ.ne', heps_pos.ne']
        _ < (c0 / 2) * (I₂ - I₁) ^ 2 :=
            mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mpr (by linarith))
              (sq_pos_of_pos hD)
    rw [← hsplit, mul_add]
    linarith

/-- Any non-constant `p`-periodic solution (with `p > 0`, `R₀ > 1`) admits a crossing sequence
whose minima and maxima are eventually constant. -/
private lemma periodic_crossingSeq_const_extrema {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (hR : 1 < P.R0) (h : IsSolution P ν I S) {p : ℝ} (hp : 0 < p)
    (hper : ∀ t, 0 ≤ t → I (t + p) = I t ∧ S (t + p) = S t)
    (hnc : ¬ ∀ t, 0 ≤ t → I t = I 0 ∧ S t = S 0) :
    ∃ (c : CrossingSeq P ν I S) (k₀ : ℕ),
      ∀ k ≥ k₀, I (c.τ (2 * (k + 1))) = I (c.τ (2 * k)) ∧
        I (c.τ (2 * (k + 1) + 1)) = I (c.τ (2 * k + 1)) := by
  set Ss := P.δ / P.β
  have hper_nat : ∀ n : ℕ, ∀ t, 0 ≤ t → I (t + (n : ℝ) * p) = I t ∧ S (t + (n : ℝ) * p) = S t := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      have heq : t + ((n + 1 : ℕ) : ℝ) * p = (t + (n : ℝ) * p) + p := by push_cast; ring
      rw [heq]
      have h1 := hper (t + (n : ℝ) * p) (by positivity)
      exact ⟨h1.1.trans (ih t ht).1, h1.2.trans (ih t ht).2⟩
  have hnot_conv : ∀ x y, ¬ (Tendsto I atTop (𝓝 x) ∧ Tendsto S atTop (𝓝 y)) := by
    rintro x y ⟨hIx, hSy⟩
    have hconst : ∀ t, 0 ≤ t → I t = x ∧ S t = y := by
      intro t ht
      have hlim : Tendsto (fun n : ℕ => t + (n : ℝ) * p) atTop atTop :=
        tendsto_atTop_add_const_left atTop t
          (Tendsto.atTop_mul_const hp tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun _ : ℕ => I t) atTop (𝓝 x) :=
        (hIx.comp hlim).congr fun n => (hper_nat n t ht).1
      have h2 : Tendsto (fun _ : ℕ => S t) atTop (𝓝 y) :=
        (hSy.comp hlim).congr fun n => (hper_nat n t ht).2
      exact ⟨tendsto_nhds_unique tendsto_const_nhds h1, tendsto_nhds_unique tendsto_const_nhds h2⟩
    apply hnc; intro t ht
    exact ⟨(hconst t ht).1.trans (hconst 0 le_rfl).1.symm,
      (hconst t ht).2.trans (hconst 0 le_rfl).2.symm⟩
  have hnot_ev : ¬ ∃ T ≥ 0, ∀ t ≥ T, S t ≠ Ss := by
    rintro ⟨T, _, hne⟩
    obtain ⟨x, _, _, hIx, hSs⟩ := h.tendsto_endemic_of_eventually_ne hR hne
    exact hnot_conv x Ss ⟨hIx, hSs.1⟩
  have hnot_eq : ∀ t₀, 0 ≤ t₀ → S t₀ = Ss → rhsS P ν I S t₀ ≠ 0 := by
    intro t₀ ht₀ hS0 hr0
    have hconst := eq_const_of_S_eq_and_deriv_eq_zero h ht₀ hS0 hr0
    have hIx : Tendsto I atTop (𝓝 (I t₀)) :=
      (tendsto_const_nhds (x := I t₀)).congr'
        (eventually_atTop.mpr ⟨t₀, fun t ht => (hconst t ht).1.symm⟩)
    have hSy : Tendsto S atTop (𝓝 Ss) :=
      (tendsto_const_nhds (x := Ss)).congr'
        (eventually_atTop.mpr ⟨t₀, fun t ht => (hconst t ht).2.symm⟩)
    exact hnot_conv (I t₀) Ss ⟨hIx, hSy⟩
  have hunb : ∀ T, ∃ t, T ≤ t ∧ S t = Ss := by
    intro T
    by_contra hall; push Not at hall
    apply hnot_ev
    refine ⟨max T 0, le_max_right _ _, fun t ht => hall t ((le_max_left _ _).trans ht)⟩
  obtain ⟨c⟩ := exists_crossingSeq h hnot_eq hunb
  have hτ_unbdd : ∀ M : ℝ, ∃ n : ℕ, M < c.τ n := by
    intro M
    obtain ⟨N, hN⟩ := eventually_atTop.mp (c.tendsto_atTop.eventually (eventually_gt_atTop M))
    exact ⟨N, hN N le_rfl⟩
  have hhit : ∀ t ≥ c.τ 0, S t = Ss → ∃ m : ℕ, t = c.τ m := by
    intro t ht hSt
    obtain ⟨N, hN⟩ := hτ_unbdd t
    have hex : ∃ m : ℕ, t < c.τ m := ⟨N, hN⟩
    set m := Nat.find hex
    have hm_gt : t < c.τ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmp
      · rw [hm0] at hm_gt; linarith
      · exact hmp
    have hprev : c.τ (m - 1) ≤ t := by
      have := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
      linarith
    rcases eq_or_lt_of_le hprev with heq | hlt
    · exact ⟨m - 1, heq.symm⟩
    · exfalso
      rcases Nat.even_or_odd (m - 1) with ⟨j, hj⟩ | ⟨j, hj⟩
      · have h2j : m - 1 = 2 * j := by omega
        have h2j1 : m = 2 * j + 1 := by omega
        have := c.S_gt j t ⟨h2j ▸ hlt, h2j1 ▸ hm_gt⟩
        linarith
      · have h2j1 : m - 1 = 2 * j + 1 := by omega
        have h2j2 : m = 2 * j + 2 := by omega
        have := c.S_lt j t ⟨h2j1 ▸ hlt, h2j2 ▸ hm_gt⟩
        linarith
  have hshift_even : ∀ k : ℕ, ∃ j : ℕ, k < j ∧ c.τ (2 * k) + p = c.τ (2 * j) := by
    intro k
    have ht_ge : c.τ 0 ≤ c.τ (2 * k) + p := by
      linarith [c.strictMono.monotone (Nat.zero_le (2 * k))]
    have hS_hit : S (c.τ (2 * k) + p) = Ss := by
      rw [(hper (c.τ (2 * k)) (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _)))).2]
      exact c.S_eq (2 * k)
    obtain ⟨m, hm⟩ := hhit (c.τ (2 * k) + p) ht_ge hS_hit
    have hm_gt : 2 * k < m := c.strictMono.lt_iff_lt.mp (by linarith)
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨j, by omega, by rwa [show m = 2 * j by omega] at hm⟩
    · exfalso
      have hj_eq : m = 2 * j + 1 := by omega
      have h1 := strictMonoOn_I_asc h c k
      have h2 := strictAntiOn_I_desc h c j
      set δ₀ := min (c.τ (2 * k + 1) - c.τ (2 * k)) (c.τ (2 * j + 2) - c.τ (2 * j + 1)) / 2
      have hδ₀ : 0 < δ₀ := by
        have ha : 0 < c.τ (2 * k + 1) - c.τ (2 * k) :=
          sub_pos.mpr (c.strictMono (Nat.lt_succ_self _))
        have hb : 0 < c.τ (2 * j + 2) - c.τ (2 * j + 1) :=
          sub_pos.mpr (c.strictMono (Nat.lt_succ_self _))
        positivity
      have hminL := min_le_left (c.τ (2 * k + 1) - c.τ (2 * k)) (c.τ (2 * j + 2) - c.τ (2 * j + 1))
      have hminR := min_le_right (c.τ (2 * k + 1) - c.τ (2 * k)) (c.τ (2 * j + 2) - c.τ (2 * j + 1))
      have hinc_pt : I (c.τ (2 * k)) < I (c.τ (2 * k) + δ₀) :=
        h1 ⟨le_rfl, (c.strictMono (Nat.lt_succ_self _)).le⟩
          ⟨by linarith, by dsimp [δ₀] at hδ₀ ⊢; linarith⟩ (by linarith)
      have hdec_pt : I (c.τ (2 * j + 1) + δ₀) < I (c.τ (2 * j + 1)) :=
        h2 ⟨le_rfl, (c.strictMono (Nat.lt_succ_self _)).le⟩
          ⟨by linarith, by dsimp [δ₀] at hδ₀ ⊢; linarith⟩ (by linarith)
      have heq1 : I (c.τ (2 * j + 1)) = I (c.τ (2 * k)) := by
        rw [← hj_eq, ← hm]
        exact (hper (c.τ (2 * k)) (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _)))).1
      have heq2 : I (c.τ (2 * j + 1) + δ₀) = I (c.τ (2 * k) + δ₀) := by
        have hsum : c.τ (2 * j + 1) + δ₀ = (c.τ (2 * k) + δ₀) + p := by
          rw [← hj_eq, ← hm]; ring
        rw [hsum]
        exact (hper (c.τ (2 * k) + δ₀)
          (add_nonneg (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))) hδ₀.le)).1
      linarith
  have hshift_odd : ∀ k : ℕ, ∃ j : ℕ, k < j ∧ c.τ (2 * k + 1) + p = c.τ (2 * j + 1) := by
    intro k
    have ht_ge : c.τ 0 ≤ c.τ (2 * k + 1) + p := by
      linarith [c.strictMono.monotone (Nat.zero_le (2 * k + 1))]
    have hS_hit : S (c.τ (2 * k + 1) + p) = Ss := by
      rw [(hper (c.τ (2 * k + 1)) (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _)))).2]
      exact c.S_eq (2 * k + 1)
    obtain ⟨m, hm⟩ := hhit (c.τ (2 * k + 1) + p) ht_ge hS_hit
    have hm_gt : 2 * k + 1 < m := c.strictMono.lt_iff_lt.mp (by linarith)
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
    · exfalso
      have hj_eq : m = 2 * j := by omega
      have h1 := strictAntiOn_I_desc h c k
      have h2 := strictMonoOn_I_asc h c j
      set δ₀ := min (c.τ (2 * k + 2) - c.τ (2 * k + 1)) (c.τ (2 * j + 1) - c.τ (2 * j)) / 2
      have hδ₀ : 0 < δ₀ := by
        have ha : 0 < c.τ (2 * k + 2) - c.τ (2 * k + 1) :=
          sub_pos.mpr (c.strictMono (Nat.lt_succ_self _))
        have hb : 0 < c.τ (2 * j + 1) - c.τ (2 * j) :=
          sub_pos.mpr (c.strictMono (Nat.lt_succ_self _))
        positivity
      have hminL := min_le_left (c.τ (2 * k + 2) - c.τ (2 * k + 1)) (c.τ (2 * j + 1) - c.τ (2 * j))
      have hminR := min_le_right (c.τ (2 * k + 2) - c.τ (2 * k + 1)) (c.τ (2 * j + 1) - c.τ (2 * j))
      have hdec_pt : I (c.τ (2 * k + 1) + δ₀) < I (c.τ (2 * k + 1)) :=
        h1 ⟨le_rfl, (c.strictMono (Nat.lt_succ_self _)).le⟩
          ⟨by linarith, by dsimp [δ₀] at hδ₀ ⊢; linarith⟩ (by linarith)
      have hinc_pt : I (c.τ (2 * j)) < I (c.τ (2 * j) + δ₀) :=
        h2 ⟨le_rfl, (c.strictMono (Nat.lt_succ_self _)).le⟩
          ⟨by linarith, by dsimp [δ₀] at hδ₀ ⊢; linarith⟩ (by linarith)
      have heq1 : I (c.τ (2 * j)) = I (c.τ (2 * k + 1)) := by
        rw [← hj_eq, ← hm]
        exact (hper (c.τ (2 * k + 1)) (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _)))).1
      have heq2 : I (c.τ (2 * j) + δ₀) = I (c.τ (2 * k + 1) + δ₀) := by
        have hsum : c.τ (2 * j) + δ₀ = (c.τ (2 * k + 1) + δ₀) + p := by
          rw [← hj_eq, ← hm]; ring
        rw [hsum]
        exact (hper (c.τ (2 * k + 1) + δ₀)
          (add_nonneg (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))) hδ₀.le)).1
      linarith
    · exact ⟨j, by omega, by rwa [show m = 2 * j + 1 by omega] at hm⟩
  rcases nested_interval_dichotomy h c with ⟨k₀, hmono⟩ | hdec
  · refine ⟨c, k₀, fun k hk => ?_⟩
    have hstep_min : ∀ a b, k₀ ≤ a → a ≤ b → I (c.τ (2 * a)) ≤ I (c.τ (2 * b)) := by
      intro a b ha hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have h1 := (hmono (a + d) (by omega)).1
        have h2 : 2 * (a + d) + 2 = 2 * (a + (d + 1)) := by omega
        rw [h2] at h1
        exact (ih (by omega)).trans h1
    have hstep_max : ∀ a b, k₀ ≤ a → a ≤ b → I (c.τ (2 * b + 1)) ≤ I (c.τ (2 * a + 1)) := by
      intro a b ha hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have h1 := (hmono (a + d) (by omega)).2
        have h2 : 2 * (a + d) + 3 = 2 * (a + (d + 1)) + 1 := by omega
        rw [h2] at h1
        exact h1.trans (ih (by omega))
    obtain ⟨j1, hj1_gt, hj1_eq⟩ := hshift_even k
    have hm1 : I (c.τ (2 * k)) ≤ I (c.τ (2 * (k + 1))) := hstep_min k (k + 1) hk (Nat.le_succ k)
    have hm2 : I (c.τ (2 * (k + 1))) ≤ I (c.τ (2 * j1)) :=
      hstep_min (k + 1) j1 (by omega) (by omega)
    have hm3 : I (c.τ (2 * j1)) = I (c.τ (2 * k)) := by
      rw [← hj1_eq]
      exact (hper (c.τ (2 * k)) (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _)))).1
    obtain ⟨j2, hj2_gt, hj2_eq⟩ := hshift_odd k
    have hM1 : I (c.τ (2 * (k + 1) + 1)) ≤ I (c.τ (2 * k + 1)) :=
      hstep_max k (k + 1) hk (Nat.le_succ k)
    have hM2 : I (c.τ (2 * j2 + 1)) ≤ I (c.τ (2 * (k + 1) + 1)) :=
      hstep_max (k + 1) j2 (by omega) (by omega)
    have hM3 : I (c.τ (2 * j2 + 1)) = I (c.τ (2 * k + 1)) := by
      rw [← hj2_eq]
      exact (hper (c.τ (2 * k + 1)) (c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _)))).1
    exact ⟨by linarith, by linarith⟩
  · exfalso
    obtain ⟨j, hj_gt, hj_eq⟩ := hshift_even 0
    have hlt_I : I (c.τ (2 * j)) < I (c.τ 0) := by
      have hstep : ∀ d : ℕ, I (c.τ (2 * (d + 1))) < I (c.τ 0) := by
        intro d
        induction d with
        | zero => simpa using (hdec 0).1
        | succ d ih =>
          have h1 := (hdec (d + 1)).1
          have h2 : 2 * (d + 1) + 2 = 2 * (d + 1 + 1) := by omega
          rw [h2] at h1
          exact h1.trans ih
      have hjeq : j = (j - 1) + 1 := by omega
      rw [hjeq]; exact hstep (j - 1)
    have heq_I : I (c.τ (2 * j)) = I (c.τ 0) := by
      rw [← hj_eq]
      exact (hper (c.τ 0) c.τ0_nonneg).1
    linarith

/-- **Global convergence for convex, narrow hysteresis loops.** There is a function `L₀` of
`(β, γ, μ, vNat, M)`, positive whenever `β, γ, μ, M > 0` and `vNat ≥ 0`, with the following
property. If `R₀ > 1`, the hysteresis loops are convex (`HasConvexLoops`) and
`loopWidth q < L₀ β γ μ vNat qMax`, then every solution whose densities `I` and `S` are periodic on
`[0, ∞)` with some period `p > 0` is constant on `[0, ∞)`, and every solution converges to an
endemic equilibrium (`I → x` and `S → δ / β` for an endemic equilibrium `(x, νₑ)`).

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, Theorem 2 and its proof, eqs. (65), (70) and (71). -/
theorem tendsto_endemic_of_hasConvexLoops :
    ∃ L₀ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ β γ μ vNat M : ℝ, 0 < β → 0 < γ → 0 < μ → 0 ≤ vNat → 0 < M →
        0 < L₀ β γ μ vNat M) ∧
      ∀ P : Params, 1 < P.R0 → HasConvexLoops P.q →
        loopWidth P.q < L₀ P.β P.γ P.μ P.vNat P.qMax →
        (∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S → ∀ p > 0,
          (∀ t, 0 ≤ t → I (t + p) = I t ∧ S (t + p) = S t) →
          ∀ t, 0 ≤ t → I t = I 0 ∧ S t = S 0) ∧
        ∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S →
          ∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
            Tendsto S atTop (𝓝 (P.δ / P.β)) := by
  refine ⟨loopWidthThreshold, loopWidthThreshold_pos, fun P hR _ hL => ?_⟩
  have hper_const : ∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S → ∀ p > 0,
      (∀ t, 0 ≤ t → I (t + p) = I t ∧ S (t + p) = S t) →
      ∀ t, 0 ≤ t → I t = I 0 ∧ S t = S 0 := by
    intro ν I S h p hp hper
    by_contra hnc
    obtain ⟨c, k₀, hconst⟩ := periodic_crossingSeq_const_extrema hR h hp hper hnc
    set Ss := P.δ / P.β
    have hβ := P.β_pos
    have hγ := P.γ_pos
    have hμ := P.μ_pos
    have hδ : 0 < P.δ := add_pos hγ hμ
    have hSs : 0 < Ss := div_pos hδ hβ
    have hqM := params_qMax_pos P
    -- Take the cycle starting at `k := k₀ + 1` so the preceding descending branch already ran.
    set t_prev := c.τ (2 * k₀ + 1)
    set t₀ := c.τ (2 * (k₀ + 1))
    set t₁ := c.τ (2 * (k₀ + 1) + 1)
    set t₂ := c.τ (2 * (k₀ + 1) + 2)
    set I₁ := I t₀
    set I₂ := I t₁
    have htp_nn : 0 ≤ t_prev := c.τ0_nonneg.trans (c.strictMono.monotone (Nat.zero_le _))
    have htp0 : t_prev < t₀ := c.strictMono (by omega)
    have ht01 : t₀ < t₁ := c.strictMono (by omega)
    have ht12 : t₁ < t₂ := c.strictMono (by omega)
    have ht₀_nn : 0 ≤ t₀ := htp_nn.trans htp0.le
    have ht₁_nn : 0 ≤ t₁ := ht₀_nn.trans ht01.le
    have hIp : I t_prev = I₂ := (hconst k₀ le_rfl).2.symm
    have hI2 : I t₂ = I₁ := (hconst (k₀ + 1) (Nat.le_succ k₀)).1
    have hS0 : S t₀ = Ss := c.S_eq (2 * (k₀ + 1))
    have hS1 : S t₁ = Ss := c.S_eq (2 * (k₀ + 1) + 1)
    have hS2 : S t₂ = Ss := c.S_eq (2 * (k₀ + 1) + 2)
    have hanti_prev : AntitoneOn I (Icc t_prev t₀) :=
      (strictAntiOn_I_desc h c k₀).antitoneOn
    have hmono_asc : StrictMonoOn I (Icc t₀ t₁) := strictMonoOn_I_asc h c (k₀ + 1)
    have hanti_desc : StrictAntiOn I (Icc t₁ t₂) := strictAntiOn_I_desc h c (k₀ + 1)
    have hI₁_pos : 0 < I₁ := (h.mem_domain_of_nonneg ht₀_nn).1
    have hI₁₂ : I₁ < I₂ := hmono_asc ⟨le_rfl, ht01.le⟩ ⟨ht01.le, le_rfl⟩ ht01
    have hI₂_le : I₂ ≤ 1 := by
      have hd := h.mem_domain_of_nonneg ht₁_nn; linarith [hd.2.1, hd.2.2]
    let vP := ascBranch P (fun α => relay I α (ν α) t₀)
    let vM := descBranch P (fun α => relay I α (ν α) t₁)
    have hν₀_m := aemeasurable_relay (I := I) h.initialState.1 t₀
    have hν₁_m := aemeasurable_relay (I := I) h.initialState.1 t₁
    have hν₀_01 : ∀ α ∈ plane, relay I α (ν α) t₀ = 0 ∨ relay I α (ν α) t₀ = 1 :=
      fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
    have hν₁_01 : ∀ α ∈ plane, relay I α (ν α) t₁ = 0 ∨ relay I α (ν α) t₁ = 1 :=
      fun α hα => relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
    have hvP_cont : Continuous vP := ascBranch_continuous P hν₀_m hν₀_01
    have hvM_cont : Continuous vM := descBranch_continuous P hν₁_m hν₁_01
    have hvP_mono : ∀ x y, x ≤ y → vP x ≤ vP y ∧ vP y - vP x ≤ P.qMax * (y - x) :=
      fun x y hxy => ascBranch_mono_and_lip P hν₀_m hν₀_01 hxy
    have hvM_mono : ∀ x y, x ≤ y → vM x ≤ vM y ∧ vM y - vM x ≤ P.qMax * (y - x) :=
      fun x y hxy => descBranch_mono_and_lip P hν₁_m hν₁_01 hxy
    have hpr_asc : ∀ t ∈ Icc t₀ t₁, preisach P.q P.vNat ν I t = vP (I t) := by
      intro t ht; unfold preisach vP ascBranch; congr 1
      refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
      rw [relay_of_monotoneOn hα.2.1 ht₀_nn ht.1 (hmono_asc.monotoneOn.mono
        (Icc_subset_Icc_right ht.2))]
    have hpr_desc : ∀ t ∈ Icc t₁ t₂, preisach P.q P.vNat ν I t = vM (I t) := by
      intro t ht; unfold preisach vM descBranch; congr 1
      refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
      rw [relay_of_antitoneOn hα.2.1 ht₁_nn ht.1 (hanti_desc.antitoneOn.mono
        (Icc_subset_Icc_right ht.2))]
    have hgap : ∀ x ∈ Icc I₁ I₂,
        vM x - vP x = ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < I₂}, P.q α :=
      fun x hx => branch_gap_eq_box_integral h htp_nn htp0.le ht01.le hIp rfl rfl
        hanti_prev hmono_asc.monotoneOn hx
    -- Find equilibria `xP, xM ∈ [I₁, I₂]` of `vP` and `vM`.
    have hS'_t0 : 0 ≤ -(P.β * I₁ * Ss) - vP I₁ * Ss - P.μ * Ss + P.μ := by
      have hr : rhsS P ν I S t₀ = -(P.β * I₁ * Ss) - vP I₁ * Ss - P.μ * Ss + P.μ := by
        unfold rhsS; rw [hS0, hpr_asc t₀ ⟨le_rfl, ht01.le⟩]
      rw [← hr]; exact (c.rhs_pos (k₀ + 1)).le
    have hS'_t1_asc : -(P.β * I₂ * Ss) - vP I₂ * Ss - P.μ * Ss + P.μ ≤ 0 := by
      have hr : rhsS P ν I S t₁ = -(P.β * I₂ * Ss) - vP I₂ * Ss - P.μ * Ss + P.μ := by
        unfold rhsS; rw [hS1, hpr_asc t₁ ⟨ht01.le, le_rfl⟩]
      rw [← hr]; exact (c.rhs_neg (k₀ + 1)).le
    have hS'_t1_desc : -(P.β * I₂ * Ss) - vM I₂ * Ss - P.μ * Ss + P.μ ≤ 0 := by
      have hr : rhsS P ν I S t₁ = -(P.β * I₂ * Ss) - vM I₂ * Ss - P.μ * Ss + P.μ := by
        unfold rhsS; rw [hS1, hpr_desc t₁ ⟨le_rfl, ht12.le⟩]
      rw [← hr]; exact (c.rhs_neg (k₀ + 1)).le
    have hS'_t2 : 0 ≤ -(P.β * I₁ * Ss) - vM I₁ * Ss - P.μ * Ss + P.μ := by
      have hr : rhsS P ν I S t₂ = -(P.β * I₁ * Ss) - vM I₁ * Ss - P.μ * Ss + P.μ := by
        unfold rhsS; rw [hS2, hpr_desc t₂ ⟨ht12.le, le_rfl⟩, hI2]
      rw [← hr]; exact (c.rhs_pos (k₀ + 2)).le
    have htarget_asc : P.μ * (1 - Ss) / Ss ∈
        Icc (P.β * I₁ + vP I₁) (P.β * I₂ + vP I₂) := by
      constructor
      · rw [le_div_iff₀ hSs]; linarith
      · rw [div_le_iff₀ hSs]; linarith
    have htarget_desc : P.μ * (1 - Ss) / Ss ∈
        Icc (P.β * I₁ + vM I₁) (P.β * I₂ + vM I₂) := by
      constructor
      · rw [le_div_iff₀ hSs]; linarith
      · rw [div_le_iff₀ hSs]; linarith
    obtain ⟨xP, hxP_mem, hxP_eq⟩ := intermediate_value_Icc hI₁₂.le
      ((continuous_const.mul continuous_id).add hvP_cont).continuousOn htarget_asc
    obtain ⟨xM, hxM_mem, hxM_eq⟩ := intermediate_value_Icc hI₁₂.le
      ((continuous_const.mul continuous_id).add hvM_cont).continuousOn htarget_desc
    change P.β * xP + vP xP = P.μ * (1 - Ss) / Ss at hxP_eq
    change P.β * xM + vM xM = P.μ * (1 - Ss) / Ss at hxM_eq
    have hcStar_le : (P.β * P.μ - P.δ * (P.μ + P.vNat)) / (P.δ * (P.β + P.qMax)) ≤ I₂ := by
      obtain ⟨tP, htP_mem, hItP⟩ := intermediate_value_Icc ht01.le
        ((continuousOn_I_of_isSolution h).mono fun t ht => ht₀_nn.trans ht.1) hxP_mem
      have hvP_le : vP xP ≤ P.vNat + P.qMax * xP := by
        rw [← hItP, ← hpr_asc tP htP_mem]
        exact preisach_le (fun α hα => ⟨(P.q_pos α hα).le, P.q_le α hα⟩)
          (fun α hα => (h.initialState.2 α hα).1)
          (ht₀_nn.trans htP_mem.1) (h.mem_domain_of_nonneg (ht₀_nn.trans htP_mem.1)).1.le
      have h1 : (P.β + P.qMax) * xP ≥ P.μ * (1 - Ss) / Ss - P.vNat := by linarith
      have h2 : P.μ * (1 - Ss) / Ss - P.vNat =
          (P.β * P.μ - P.δ * (P.μ + P.vNat)) / P.δ := by
        dsimp [Ss]; field_simp [hβ.ne', hδ.ne']; ring
      have h3 : (P.β * P.μ - P.δ * (P.μ + P.vNat)) / (P.δ * (P.β + P.qMax)) ≤ xP := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h1 hδ.le
        rw [h2] at this
        have hmul : P.δ * ((P.β * P.μ - P.δ * (P.μ + P.vNat)) / P.δ) =
            P.β * P.μ - P.δ * (P.μ + P.vNat) := mul_div_cancel₀ _ hδ.ne'
        linarith
      exact h3.trans hxP_mem.2
    have hxM_le_xP : xM ≤ xP := by
      by_contra hlt; push Not at hlt
      have h1 : vP xP ≤ vP xM := (hvP_mono xP xM hlt.le).1
      have h2 : 0 ≤ vM xM - vP xM := by
        rw [hgap xM hxM_mem]
        have hBeq : {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < xM ∧ xM < α.2 ∧ α.2 < I₂} =
            Ioo I₁ xM ×ˢ Ioo xM I₂ := by ext ⟨u, v⟩; simp [mem_Ioo, and_assoc]
        have hBmeas : MeasurableSet {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < xM ∧ xM < α.2 ∧ α.2 < I₂} := by
          rw [hBeq]; exact measurableSet_Ioo.prod measurableSet_Ioo
        exact setIntegral_nonneg hBmeas fun α hα =>
          (P.q_pos α ⟨hI₁_pos.le.trans hα.1.le, hα.2.1.trans hα.2.2.1, hα.2.2.2.le.trans hI₂_le⟩).le
      nlinarith [hβ]
    set c1 := min (Ss / 2) (Real.sqrt Ss / 8)
    set K := P.μ / Ss + (P.β + P.qMax) / c1
    set c0 := min (1 / 64 : ℝ) ((P.μ / Ss) * c1 ^ 2 / (8 * K))
    have hS_pos_full : ∀ t ∈ Icc t₀ t₂, 0 < S t := fun t ht =>
      (h.mem_domain_of_nonneg (ht₀_nn.trans ht.1)).2.1
    have hSc_full : ContinuousOn S (Icc t₀ t₂) :=
      (continuousOn_S_of_isSolution h).mono fun t ht => ht₀_nn.trans ht.1
    have hint_01 : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume t₀ t₁ :=
      ((((hSc_full.mono (Icc_subset_Icc_right ht12.le)).sub continuousOn_const).pow 2).div
        (hSc_full.mono (Icc_subset_Icc_right ht12.le))
        fun t ht => (hS_pos_full t ⟨ht.1,
          ht.2.trans ht12.le⟩).ne').intervalIntegrable_of_Icc ht01.le
    have hint_12 : IntervalIntegrable (fun t => (S t - Ss) ^ 2 / S t) volume t₁ t₂ :=
      ((((hSc_full.mono (Icc_subset_Icc_left ht01.le)).sub continuousOn_const).pow 2).div
        (hSc_full.mono (Icc_subset_Icc_left ht01.le))
        fun t ht => (hS_pos_full t ⟨ht01.le.trans ht.1,
          ht.2⟩).ne').intervalIntegrable_of_Icc ht12.le
    have hLHS_lb : c0 * (I₂ - I₁) ^ 2 ≤ (P.μ / Ss) * ∫ t in t₀..t₂, (S t - Ss) ^ 2 / S t := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12
      have hnn01 : 0 ≤ ∫ t in t₀..t₁, (S t - Ss) ^ 2 / S t :=
        intervalIntegral.integral_nonneg ht01.le fun t ht =>
          div_nonneg (sq_nonneg _) (hS_pos_full t ⟨ht.1, ht.2.trans ht12.le⟩).le
      have hnn12 : 0 ≤ ∫ t in t₁..t₂, (S t - Ss) ^ 2 / S t :=
        intervalIntegral.integral_nonneg ht12.le fun t ht =>
          div_nonneg (sq_nonneg _) (hS_pos_full t ⟨ht01.le.trans ht.1, ht.2⟩).le
      by_cases hcase : (I₂ - I₁) / 4 ≤ xP - I₁
      · have hI_in : ∀ t ∈ Icc t₀ t₁, I t ∈ Icc I₁ I₂ := fun t ht =>
          ⟨hmono_asc.monotoneOn ⟨le_rfl, ht01.le⟩ ht ht.1,
           hmono_asc.monotoneOn ht ⟨ht01.le, le_rfl⟩ ht.2⟩
        have htx : ∃ t_x ∈ Icc t₀ t₁, I t_x = xP :=
          intermediate_value_Icc ht01.le
            ((continuousOn_I_of_isSolution h).mono fun t ht => ht₀_nn.trans ht.1) hxP_mem
        have hsep : (I₂ - I₁) / 4 ≤ |I t₀ - xP| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxP_mem.1)]; exact hcase
        have hlb := half_cycle_energy_lower h ht₀_nn ht01 hI₁_pos.le hI₁₂ hI₂_le hI_in hS0
          hpr_asc hvP_mono hvP_cont hxP_mem hxP_eq htx hsep
        have hle_full : (P.μ / Ss) * ∫ t in t₀..t₁, (S t - Ss) ^ 2 / S t ≤
            (P.μ / Ss) * ∫ t in t₀..t₂, (S t - Ss) ^ 2 / S t := by
          rw [← hsplit]; exact mul_le_mul_of_nonneg_left (by linarith) (div_pos hμ hSs).le
        exact hlb.trans hle_full
      · have hcase2 : (I₂ - I₁) / 4 ≤ I₂ - xM := by linarith
        have hI_in : ∀ t ∈ Icc t₁ t₂, I t ∈ Icc I₁ I₂ := fun t ht =>
          ⟨hI2 ▸ hanti_desc.antitoneOn ht ⟨ht12.le, le_rfl⟩ ht.2,
           hanti_desc.antitoneOn ⟨le_rfl, ht12.le⟩ ht ht.1⟩
        have htx : ∃ t_x ∈ Icc t₁ t₂, I t_x = xM :=
          intermediate_value_Icc' ht12.le
            ((continuousOn_I_of_isSolution h).mono fun t ht => ht₁_nn.trans ht.1)
            (by rw [hI2]; exact hxM_mem)
        have hsep : (I₂ - I₁) / 4 ≤ |I t₁ - xM| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hxM_mem.2)]; exact hcase2
        have hlb := half_cycle_energy_lower h ht₁_nn ht12 hI₁_pos.le hI₁₂ hI₂_le hI_in hS1
          hpr_desc hvM_mono hvM_cont hxM_mem hxM_eq htx hsep
        have hle_full : (P.μ / Ss) * ∫ t in t₁..t₂, (S t - Ss) ^ 2 / S t ≤
            (P.μ / Ss) * ∫ t in t₀..t₂, (S t - Ss) ^ 2 / S t := by
          rw [← hsplit]; exact mul_le_mul_of_nonneg_left (by linarith) (div_pos hμ hSs).le
        exact hlb.trans hle_full
    have hRHS_ub : (1 / P.β) * (∫ x in I₁..I₂, (vM x - vP x) / x) < c0 * (I₂ - I₁) ^ 2 :=
      cycle_energy_upper_bound hR hI₁_pos hI₁₂ hI₂_le hcStar_le
        ((hvM_cont.sub hvP_cont).continuousOn.div continuousOn_id fun x hx =>
          (hI₁_pos.trans_le hx.1).ne') hgap hL
    have heq_en := cycle_energy_identity h ht₀_nn ht01.le ht12.le rfl rfl hI2 hS0 hS2
      hmono_asc.monotoneOn hanti_desc.antitoneOn
    change (P.μ / Ss) * (∫ t in t₀..t₂, (S t - Ss) ^ 2 / S t) =
      (1 / P.β) * (∫ x in I₁..I₂, (vM x - vP x) / x) at heq_en
    linarith
  refine ⟨hper_const, fun ν I S h => ?_⟩
  rcases tendsto_endemic_or_periodicOrbit hR h with hend | ⟨ν', I', S', hsol', hsimp', _⟩
  · exact hend
  · exfalso
    obtain ⟨p, hp, hper', t₀, ht₀, t₁, ht₁, hmono', _⟩ := hsimp'
    have hconst' := hper_const ν' I' S' hsol' p hp hper'
    have hlt := hmono' ⟨le_rfl, ht₁.1.le⟩ ⟨ht₁.1.le, le_rfl⟩ ht₁.1
    have heq0 := (hconst' t₀ ht₀).1
    have heq1 := (hconst' t₁ (ht₀.trans ht₁.1.le)).1
    linarith

end WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted
