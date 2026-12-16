/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SchistosomiasisCycle
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Threshold of the human–snail schistosomiasis cycle

Stability of the disease-free equilibrium and sensitivity of the threshold to treatment.

A positive weighted sum of the four infected and larval compartments balances the links
of the transmission cycle. Below threshold the sum decays exponentially on a slightly
enlarged feasible region; the two host totals then converge by scalar comparison. Above
threshold the same sum grows near equilibrium, contradicting stability for feasible
perturbations. Polyhedral invariance supplies forward solutions, including on the boundary.
-/

namespace WantedExt.Biology.SchistosomiasisThresholdWanted

open Domains.Biology.Epidemiology.SchistosomiasisCycle

-- At zero infection, only recruitment and natural mortality enter the equilibrium equations.
private theorem field_diseaseFree (p : Params) (hp : p.Positive) : field p (diseaseFree p) = 0 := by
  have hH := hp.2.2.1.ne'
  have hS := hp.2.2.2.1.ne'
  funext i
  fin_cases i <;> simp [field, diseaseFree, lambdaP, lambdaM] <;> field_simp <;> ring

-- Differentiate the human denominator; the snail factor stays constant under treatment.
private theorem treatment (p : Params) (hp : p.Positive) :
    HasDerivAt (fun ω : ℝ => RB {p with ω := ω})
      (-(RB p) / (2 * (p.μH + p.ω + p.dB))) p.ω ∧
    p.ω / RB p * deriv (fun ω : ℝ => RB {p with ω := ω}) p.ω =
      -(p.ω / (2 * (p.μH + p.ω + p.dB))) ∧
    -(p.ω / (2 * (p.μH + p.ω + p.dB))) < 0 := by
  obtain ⟨hΛH, hΛS, hμH, hμS, hμM, hμP, hdB, hdS, hω, hβP, hβM, hP₀, hM₀,
    _, hNE, hγ, hθ⟩ := hp
  let a := p.βP * p.NE * p.γ * p.ΛH
  let b := p.μM * p.μH * p.P₀
  let d := p.μH + p.ω + p.dB
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : 0 < RS p := by unfold RS; positivity
  have hsq : 0 < a / (b * d) * RS p := by positivity
  have hr : 0 < RB p := Real.sqrt_pos.2 hsq
  have hid : RB p ^ 2 * (b * d) = a * RS p := by
    rw [show RB p ^ 2 = a / (b * d) * RS p from Real.sq_sqrt hsq.le]
    field_simp
  have hd' : HasDerivAt (fun w : ℝ => p.μH + w + p.dB) 1 p.ω :=
    ((hasDerivAt_id' p.ω).const_add p.μH).add_const p.dB
  have hden := hd'.const_mul b
  have hder : HasDerivAt (fun ω : ℝ => RB {p with ω := ω}) (-(RB p) / (2 * d)) p.ω := by
    apply (((((hasDerivAt_const p.ω a).div hden (mul_pos hb hd).ne').mul_const (RS p)).sqrt
      hsq.ne')).congr_deriv
    change (0 * (b * d) - a * (b * 1)) / (b * d) ^ 2 * RS p / (2 * RB p) = -RB p / (2 * d)
    field_simp
    linear_combination hid
  refine ⟨hder, ?_, neg_lt_zero.mpr (div_pos hω (mul_pos (by norm_num) hd))⟩
  rw [hder.deriv]
  change p.ω / RB p * (-RB p / (2 * d)) = -(p.ω / (2 * d))
  field_simp

-- At nonnegative states both rational denominators are strictly positive.
private theorem field_smooth (p : Params) (hp : p.Positive) {x : State} (hx : x ∈ nonnegative) :
    ContDiffAt ℝ 1 (field p) x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hP, hM, he, _⟩ := hp
  have hP' : p.P₀ + p.ε * x 5 ≠ 0 := (add_pos_of_pos_of_nonneg hP (mul_nonneg he.le (hx 5))).ne'
  have hM' : p.M₀ + p.ε * x 2 ≠ 0 := (add_pos_of_pos_of_nonneg hM (mul_nonneg he.le (hx 2))).ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> dsimp [field, lambdaP, lambdaM] <;> fun_prop (disch := assumption)

-- Reflecting coordinates into the orthant gives an extension with no poles.
private theorem reflected_lipschitz (p : Params) (hp : p.Positive) :
    LocallyLipschitz (fun x : State => field p (fun i => |x i|)) := by
  let r (x : State) : State := fun i => |x i|
  have hr : LipschitzWith 1 r := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    exact (abs_abs_sub_abs_le_abs_sub (x i) (y i)).trans (dist_le_pi_dist x y i)
  intro x
  obtain ⟨K, s, hs, hK⟩ :=
    (field_smooth p hp (x := r x) (fun i => abs_nonneg _)).exists_lipschitzOnWith
  refine ⟨K * 1, r ⁻¹' s, hr.continuous.continuousAt hs, ?_⟩
  exact hK.comp hr.lipschitzOnWith (fun _ h => h)

open MathlibExt.Analysis.ODE Set

-- The six lower faces and the four upper faces are fixed linear functionals.
private noncomputable def face : Fin 6 ⊕ Fin 4 → State →L[ℝ] ℝ :=
  let coord (i : Fin 6) : State →L[ℝ] ℝ := ContinuousLinearMap.proj i
  Sum.elim (fun i => -coord i) ![coord 0 + coord 1, coord 3 + coord 4, coord 2, coord 5]

-- A bounded trapping region can use any four compatible population caps.
private noncomputable def capped (C : Fin 4 → ℝ) : Set State :=
  polyhedron face (Sum.elim (fun _ => 0) C)

-- Membership spells out the four bounds and the nonnegative coordinates.
private theorem mem_capped {C : Fin 4 → ℝ} {x : State} :
    x ∈ capped C ↔ x ∈ nonnegative ∧ x 0 + x 1 ≤ C 0 ∧ x 3 + x 4 ≤ C 1 ∧
      x 2 ≤ C 2 ∧ x 5 ≤ C 3 := by
  constructor
  · intro h
    exact ⟨fun i => neg_nonpos.mp (h (.inl i)), h (.inr 0), h (.inr 1), h (.inr 2), h (.inr 3)⟩
  · rintro ⟨hx, hH, hS, hM, hP⟩ (i | j)
    · exact neg_nonpos.mpr (hx i)
    · fin_cases j <;> assumption

-- Each summand of a capped nonnegative total is bounded by the same cap.
private theorem capped_bounded (C : Fin 4 → ℝ) : Bornology.IsBounded (capped C) := by
  let upper : State := ![C 0, C 0, C 2, C 1, C 1, C 3]
  apply (isCompact_Icc (a := (0 : State)) (b := upper)).isBounded.subset
  intro x hx
  obtain ⟨hn, hH, hS, hM, hP⟩ := mem_capped.mp hx
  refine ⟨hn, fun i => ?_⟩
  fin_cases i <;> simp [upper] <;> linarith [hn 0, hn 1, hn 3, hn 4]

-- On each zero face recruitment or transfer is nonnegative. On the population caps,
-- transfer cancels in the two host totals, and larval output is bounded by its host total.
private theorem capped_inward (p : Params) (hp : p.Positive) {C : Fin 4 → ℝ}
    (hH : p.ΛH ≤ p.μH * C 0) (hS : p.ΛS ≤ p.μS * C 1)
    (hM : p.NE * p.γ * C 0 ≤ p.μM * C 2) (hP : p.θ * C 1 ≤ p.μP * C 3)
    (x : State) (hx : x ∈ capped C) (k : Fin 6 ⊕ Fin 4) :
    face k x = Sum.elim (fun _ => 0) C k → face k (field p x) ≤ 0 := by
  obtain ⟨hn, hcH, hcS, _, _⟩ := mem_capped.mp hx
  obtain ⟨hΛH, hΛS, _, _, _, _, hdB, hdS, hω, hβP, hβM, hP₀, hM₀, hε, hNE, hγ, hθ⟩ := hp
  rcases k with i | j
  · intro hi
    have hz : x i = 0 := neg_eq_zero.mp hi
    change -(field p x i) ≤ 0
    apply neg_nonpos.mpr
    have hForceP : 0 ≤ lambdaP p (x 5) := div_nonneg (mul_nonneg hβP.le (hn 5))
      (add_nonneg hP₀.le (mul_nonneg hε.le (hn 5)))
    have hForceM : 0 ≤ lambdaM p (x 2) := div_nonneg (mul_nonneg hβM.le (hn 2))
      (add_nonneg hM₀.le (mul_nonneg hε.le (hn 2)))
    have h0 := hn 0
    have h1 := hn 1
    have h3 := hn 3
    have h4 := hn 4
    fin_cases i <;> dsimp at hz <;> dsimp [field] <;> rw [hz] <;> simp only [mul_zero, sub_zero] <;>
      positivity
  · fin_cases j
    · change x 0 + x 1 = C 0 → field p x 0 + field p x 1 ≤ 0
      intro heq
      rw [← heq] at hH
      dsimp [field]
      nlinarith only [hH, mul_nonneg hdB.le (hn 1)]
    · change x 3 + x 4 = C 1 → field p x 3 + field p x 4 ≤ 0
      intro heq
      rw [← heq] at hS
      dsimp [field]
      nlinarith only [hS, mul_nonneg hdS.le (hn 4)]
    · change x 2 = C 2 → field p x 2 ≤ 0
      intro heq
      change p.NE * p.γ * x 1 - p.μM * x 2 ≤ 0
      rw [heq]
      exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (by linarith [hn 0] : x 1 ≤ C 0)
        (mul_pos hNE hγ).le).trans hM)
    · change x 5 = C 3 → field p x 5 ≤ 0
      intro heq
      change p.θ * x 4 - p.μP * x 5 ≤ 0
      rw [heq]
      exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (by linarith [hn 3] : x 4 ≤ C 1)
        hθ.le).trans hP)

-- A bounded inward-pointing polyhedron supplies a solution through each of its points.
private theorem exists_capped (p : Params) (hp : p.Positive) {C : Fin 4 → ℝ}
    (hH : p.ΛH ≤ p.μH * C 0) (hS : p.ΛS ≤ p.μS * C 1)
    (hM : p.NE * p.γ * C 0 ≤ p.μM * C 2) (hP : p.θ * C 1 ≤ p.μP * C 3)
    {x₀ : State} (h₀ : x₀ ∈ capped C) :
    ∃ x, ForwardSolution p x ∧ x 0 = x₀ ∧ ∀ t, 0 ≤ t → x t ∈ capped C := by
  have hid {y : State} (hy : y ∈ capped C) : (fun i => |y i|) = y :=
    funext fun i => abs_of_nonneg ((mem_capped.mp hy).1 i)
  obtain ⟨x, hx₀, hx⟩ := exists_forward_solution_polyhedron (reflected_lipschitz p hp)
    (capped_bounded C) (fun y hy => by rw [hid hy]; exact capped_inward p hp hH hS hM hP y hy) 0 h₀
  refine ⟨x, fun t ht => ?_, hx₀, fun t ht => (hx t ht).1⟩
  simpa only [hid (hx t ht).1] using (hx t ht).2.hasDerivWithinAt (s := Ici 0)

-- All four upper bounds of the feasible region balance the corresponding source rates.
private theorem feasible_forward (p : Params) (hp : p.Positive) {x₀ : State}
    (h₀ : x₀ ∈ feasibleRegion p) :
    ∃ x, ForwardSolution p x ∧ x 0 = x₀ ∧ ∀ t, 0 ≤ t → x t ∈ feasibleRegion p := by
  let C : Fin 4 → ℝ := ![p.ΛH / p.μH, p.ΛS / p.μS,
    p.NE * p.γ * p.ΛH / (p.μM * p.μH), p.θ * p.ΛS / (p.μP * p.μS)]
  have hreg : capped C = feasibleRegion p := Set.ext fun _ => mem_capped
  rw [← hreg] at h₀ ⊢
  apply exists_capped p hp (C := C) _ _ _ _ h₀ <;> apply le_of_eq
  all_goals
    obtain ⟨_, _, hμH, hμS, hμM, hμP, _⟩ := hp
    dsimp [C]
    field_simp

open Filter Topology

-- Local uniqueness along a nonnegative reference solution propagates coincidence forward.
private theorem eq_forward (p : Params) (hp : p.Positive) {x y : ℝ → State}
    (hx : ForwardSolution p x) (hy : ForwardSolution p y) (hxy : x 0 = y 0)
    (hn : ∀ t, 0 ≤ t → y t ∈ nonnegative) : EqOn x y (Ici 0) := by
  have cx : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousWithinAt
  have cy : ContinuousOn y (Ici 0) := fun t ht => (hy t ht).continuousWithinAt
  intro T hT
  let S := {t | x t = y t}
  have hT' : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq (cx.mono hT') (cy.mono hT')
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin hxy _ (right_mem_Icc.mpr hT)
  rintro t ⟨heq, ht, _⟩
  obtain ⟨K, s, hs, hK⟩ := (field_smooth p hp (hn t ht)).exists_lipschitzOnWith
  have hsub : Ici t ⊆ Ici 0 := Ici_subset_Ici.mpr ht
  have hxs := (cx t ht).mono hsub
  have hys := (cy t ht).mono hsub
  have hxys : x ⁻¹' s ∩ y ⁻¹' s ∈ 𝓝[≥] t := inter_mem (hxs (heq ▸ hs)) (hys hs)
  obtain ⟨b, hb, hbox⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hxys
  have he := ODE_solution_unique_of_mem_Icc_right (v := fun _ => field p) (s := fun _ => s)
    (fun _ _ => hK) (cx.mono (Icc_subset_Ici_self.trans hsub))
    (fun z hz => (hx z (ht.trans hz.1)).mono (Ici_subset_Ici.mpr (ht.trans hz.1)))
    (fun _ hz => (hbox (Ico_subset_Icc_self hz)).1) (cy.mono (Icc_subset_Ici_self.trans hsub))
    (fun z hz => (hy z (ht.trans hz.1)).mono (Ici_subset_Ici.mpr (ht.trans hz.1)))
    (fun _ hz => (hbox (Ico_subset_Icc_self hz)).2) heq
  exact mem_of_superset (Ioo_mem_nhdsGT hb) (fun z hz => he (Ioo_subset_Icc_self hz))

-- Linear coefficients of infected humans, miracidia, infected snails and cercariae.
private noncomputable def coeff (p : Params) (w : Fin 4 → ℝ) (a b : ℝ) : Fin 4 → ℝ :=
  ![w 1 * (p.NE * p.γ) - w 0 * (p.μH + p.ω + p.dB), w 2 * b - w 1 * p.μM,
    w 3 * p.θ - w 2 * (p.μS + p.dS), w 0 * a - w 3 * p.μP]

-- Per-larva coefficients in the two transmission terms.
private noncomputable def gainH (p : Params) (x : State) := p.βP * x 0 / (p.P₀ + p.ε * x 5)
private noncomputable def gainS (p : Params) (x : State) := p.βM * x 3 / (p.M₀ + p.ε * x 2)
-- Removal rates in the same order as the four infected coordinates.
private noncomputable def loss (p : Params) : Fin 4 → ℝ :=
  ![p.μH + p.ω + p.dB, p.μM, p.μS + p.dS, p.μP]

-- Choose weights so that all four links have the same multiplier at equilibrium.
private theorem balanced (p : Params) (hp : p.Positive) :
    ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ ∀ i,
      coeff p w (gainH p (diseaseFree p)) (gainS p (diseaseFree p)) i =
        (Real.sqrt (RB p) - 1) * (w i * loss p i) := by
  obtain ⟨hΛH, hΛS, hμH, hμS, hμM, hμP, hdB, hdS, hω, hβP, hβM, hP₀, hM₀, _, hNE, hγ, hθ⟩ := hp
  let e := diseaseFree p
  let q := Real.sqrt (RB p)
  let B := gainS p e
  have hB : 0 < B := by
    simp only [B, e, gainS, diseaseFree, Matrix.cons_val, mul_zero, add_zero]
    positivity
  have hprod : 0 < RH p * RS p := by unfold RH RS; positivity
  have hq : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hprod)
  let m := q * (p.μH + p.ω + p.dB) / (p.NE * p.γ)
  let s := q * m * p.μM / B
  let v := q * s * (p.μS + p.dS) / p.θ
  have hm : 0 < m := by dsimp [m]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hq4 : q ^ 4 = RH p * RS p := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    change ((√(√(RH p * RS p))) ^ 2) ^ 2 = _
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hprod.le]
  refine ⟨![1, m, s, v], fun i => by fin_cases i <;> dsimp <;> positivity, fun i => ?_⟩
  fin_cases i
  · change m * (p.NE * p.γ) - 1 * (p.μH + p.ω + p.dB) = (q - 1) * (1 * (p.μH + p.ω + p.dB))
    dsimp [m]; field_simp
  · change s * B - m * p.μM = (q - 1) * (m * p.μM)
    dsimp [s]; field_simp
  · change v * p.θ - s * (p.μS + p.dS) = (q - 1) * (s * (p.μS + p.dS))
    dsimp [v]; field_simp
  · change 1 * gainH p e - v * p.μP = (q - 1) * (v * p.μP)
    suffices h : gainH p e = q * v * p.μP by rw [h]; ring
    dsimp [v, s, m, B, e, gainH, gainS, diseaseFree, RH, RS] at hq4 ⊢
    simp only [mul_zero, add_zero] at *
    field_simp at hq4 ⊢
    linear_combination -hq4

-- Evaluation of the weighted infected compartments commutes with differentiation.
private def infectedIndex : Fin 4 → Fin 6 := ![1, 2, 4, 5]

-- The weighted sum is a continuous linear functional on the whole state space.
private noncomputable def burden (w : Fin 4 → ℝ) : State →L[ℝ] ℝ :=
  ∑ i, w i • ContinuousLinearMap.proj (infectedIndex i)

-- Express the functional in coordinates for termwise comparisons.
private theorem burden_apply (w : Fin 4 → ℝ) (x : State) :
    burden w x = ∑ i, w i * x (infectedIndex i) := by simp [burden]

-- Group the four fluxes by their source compartments.
private theorem burden_field (p : Params) (w : Fin 4 → ℝ) (x : State) :
    burden w (field p x) = ∑ i, coeff p w (gainH p x) (gainS p x) i * x (infectedIndex i) := by
  simp [burden_apply, coeff, gainH, gainS, field, lambdaP, lambdaM, Fin.sum_univ_four,
    infectedIndex, div_eq_mul_inv]
  ring

-- The integrating factor works with the one-sided derivative at time zero.
private theorem scalar_bound {u v : ℝ → ℝ} (c : ℝ)
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt u (v t) (Ici 0) t)
    (hle : ∀ t ∈ Ici 0, v t ≤ c * u t) {t : ℝ} (ht : 0 ≤ t) :
    u t ≤ u 0 * Real.exp (c * t) := by
  let f := fun t => u t * Real.exp (-(c * t))
  have hf (s : ℝ) (hs : s ∈ Ici 0) : HasDerivWithinAt f
      ((v s - c * u s) * Real.exp (-(c * s))) (Ici 0) s := by
    apply ((hd s hs).mul (((hasDerivAt_id' s).const_mul c).neg.exp.hasDerivWithinAt)).congr_deriv
    dsimp only [Pi.neg_apply]
    ring
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (fun s hs => (hf s hs).continuousWithinAt)
    (fun s hs => (hf s (interior_subset hs)).mono interior_subset)
    (fun s hs => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s (interior_subset hs)))
      (Real.exp_nonneg _))
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simpa [f, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] using h

-- All removal rates are strictly positive.
private theorem loss_pos (p : Params) (hp : p.Positive) (i : Fin 4) : 0 < loss p i := by
  obtain ⟨_, _, hμH, hμS, hμM, hμP, hdB, hdS, hω, _⟩ := hp
  fin_cases i <;> dsimp [loss] <;> positivity

-- Continuity is needed only at equilibrium, away from both rational poles.
private theorem coeff_cont (p : Params) (hp : p.Positive) (w : Fin 4 → ℝ) (i : Fin 4) :
    ContinuousAt (fun x => coeff p w (gainH p x) (gainS p x) i) (diseaseFree p) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hP, hM, _⟩ := hp
  fin_cases i <;> dsimp [coeff, gainH, gainS] <;>
    fun_prop (disch := simp [diseaseFree, hP.ne', hM.ne'])

-- Above threshold there is a whole ball on which the weighted burden increases.
private theorem growth_certificate (p : Params) (hp : p.Positive) (h : 1 < RB p) :
    ∃ (w : Fin 4 → ℝ) (c ε : ℝ), (∀ i, 0 < w i) ∧ 0 < c ∧ 0 < ε ∧
      ∀ x ∈ Metric.ball (diseaseFree p) ε, x ∈ nonnegative →
        c * burden w x ≤ burden w (field p x) := by
  obtain ⟨w, hw, hbal⟩ := balanced p hp
  let e := diseaseFree p
  have hq : 1 < Real.sqrt (RB p) := by simpa using (Real.sqrt_lt_sqrt (by norm_num) h)
  have hpos (i) : 0 < coeff p w (gainH p e) (gainS p e) i := by
    rw [hbal i]; exact mul_pos (sub_pos.mpr hq) (mul_pos (hw i) (loss_pos p hp i))
  have hn : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, a * w i < coeff p w (gainH p e) (gainS p e) i := by
    apply eventually_all.mpr
    intro i
    exact (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using hpos i)
  have hgt : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨c, hc, hci⟩ := (hgt.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  have he : ∀ᶠ x in 𝓝 e, ∀ i, c * w i < coeff p w (gainH p x) (gainS p x) i :=
    eventually_all.mpr fun i => continuousAt_const.eventually_lt (coeff_cont p hp w i) (hci i)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨w, c, ε, hw, hc, hε, fun x hx hx₀ => ?_⟩
  rw [burden_field, burden_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((hball hx i).le) (hx₀ _)

-- Feasible boundary data arbitrarily close to equilibrium can have positive burden.
private theorem nearby (p : Params) (hp : p.Positive) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    {δ : ℝ} (hδ : 0 < δ) : ∃ y ∈ feasibleRegion p, dist y (diseaseFree p) < δ ∧ 0 < burden w y := by
  obtain ⟨hΛH, hΛS, hμH, hμS, hμM, hμP, _, _, _, _, _, _, _, _, hNE, hγ, hθ⟩ := hp
  have hM : 0 < p.NE * p.γ * p.ΛH / (p.μM * p.μH) := by positivity
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hδ hM)
  let y : State := ![p.ΛH / p.μH, 0, a, p.ΛS / p.μS, 0, 0]
  refine ⟨y, ⟨fun i => ?_, ?_, ?_, (lt_min_iff.mp ha').2.le, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> dsimp [y] <;> positivity
  · simp [y]
  · simp [y]
  · dsimp [y]; positivity
  · apply (dist_pi_lt_iff hδ).2
    intro i
    fin_cases i <;> simpa [y, diseaseFree, Real.dist_eq, abs_of_pos ha] using
      (by first | exact (lt_min_iff.mp ha').1 | exact hδ)
  · simpa [burden_apply, Fin.sum_univ_four, infectedIndex, y] using mul_pos (hw 1) ha

-- Stability would keep positive, exponentially growing burden bounded for all time.
private theorem unstable (p : Params) (hp : p.Positive) (h : 1 < RB p) :
    ¬ LyapunovStable p nonnegative (diseaseFree p) := by
  obtain ⟨w, c, ε, hw, hc, hε, grow⟩ := growth_certificate p hp h
  intro hstable
  obtain ⟨δ, hδ, hstay⟩ := hstable ε hε
  obtain ⟨y, hy, hyδ, hypos⟩ := nearby p hp w hw hδ
  obtain ⟨x, hx, hx₀, hxreg⟩ := feasible_forward p hp hy
  have hs := hstay x hx (hx₀ ▸ hy.1) (hx₀ ▸ hyδ)
  have hlow (t : ℝ) (ht : 0 ≤ t) : burden w y * Real.exp (c * t) ≤ burden w (x t) := by
    have hd (r : ℝ) (hr : r ∈ Ici 0) := (burden w).hasFDerivAt.comp_hasDerivWithinAt r (hx r hr)
    have hb := scalar_bound c (fun r hr => (hd r hr).neg) (fun r hr => show
      -(burden w (field p (x r))) ≤ c * (-(burden w (x r))) by
        rw [mul_neg, neg_le_neg_iff]; exact grow _ (hs r hr) (hxreg r hr).1) ht
    simpa [Function.comp_def, hx₀] using hb
  let M := ‖burden w‖ * (ε + ‖diseaseFree p‖)
  have hupper (t : ℝ) (ht : 0 ≤ t) : burden w (x t) ≤ M := by
    refine (le_abs_self _).trans (((burden w).le_opNorm _).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_le_insert' (x t) (diseaseFree p)).trans
      (by linarith [show ‖x t - diseaseFree p‖ < ε from hs t ht])
  have hlim :=
    (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hc)).const_mul_atTop hypos
  obtain ⟨t, ht, hM⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually_gt_atTop M)).exists
  exact (not_lt_of_ge (hupper t ht)) (lt_of_lt_of_le hM (hlow t ht))

-- A linearly damped coordinate tracks exponentially decaying forcing at any slower rate.
private theorem track {u g : ℝ → ℝ} {μ k F : ℝ} (hk : k < μ) (hF : 0 ≤ F)
    (hu : ∀ t ∈ Ici 0, HasDerivWithinAt u (-μ * u t + g t) (Ici 0) t)
    (hg : ∀ t ∈ Ici 0, |g t| ≤ F * Real.exp (-k * t)) {t : ℝ} (ht : 0 ≤ t) :
    |u t| ≤ (|u 0| + F / (μ - k)) * Real.exp (-k * t) := by
  let A := |u 0| + F / (μ - k)
  have hA : F ≤ (μ - k) * A := by
    dsimp [A]; rw [mul_add, mul_comm (μ - k) (F / _), div_mul_cancel₀ _ (sub_pos.mpr hk).ne']
    linarith [mul_nonneg (sub_pos.mpr hk).le (abs_nonneg (u 0))]
  have bound {z f : ℝ → ℝ} (hz : ∀ s ∈ Ici 0, HasDerivWithinAt z (-μ * z s + f s) (Ici 0) s)
      (hf : ∀ s ∈ Ici 0, f s ≤ F * Real.exp (-k * s)) (h₀ : z 0 ≤ A) :
      z t ≤ A * Real.exp (-k * t) := by
    let B := fun s => A * Real.exp (-k * s)
    have hd (s : ℝ) (hs : s ∈ Ici 0) : HasDerivWithinAt (fun r => z r - B r)
        (-μ * z s + f s + k * B s) (Ici 0) s := by
      have hB := (((hasDerivAt_id' s).const_mul (-k)).exp).const_mul A
      apply ((hz s hs).sub hB.hasDerivWithinAt).congr_deriv
      dsimp [B]; ring
    have hb := scalar_bound (-μ) hd (fun s hs => by
      dsimp [B]
      nlinarith only [hf s hs, mul_le_mul_of_nonneg_right hA (Real.exp_nonneg (-k * s))]) ht
    have hneg : z 0 - B 0 ≤ 0 := by simpa [B] using h₀
    exact sub_nonpos.mp (hb.trans (mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_nonneg _)))
  have hA₀ : |u 0| ≤ A := le_add_of_nonneg_right (div_nonneg hF (sub_pos.mpr hk).le)
  apply abs_le.mpr
  constructor
  · have h := bound (z := fun r => -u r) (f := fun r => -g r)
      (fun s hs => (hu s hs).neg.congr_deriv (by ring))
      (fun s hs => (neg_le_abs _).trans (hg s hs)) ((neg_le_abs _).trans hA₀)
    linarith
  · exact bound hu (fun s hs => (le_abs_self _).trans (hg s hs)) ((le_abs_self _).trans hA₀)

-- Enlarge each upper face by the same factor to include nonnegative data near equilibrium.
private noncomputable def caps (p : Params) (r : ℝ) : Fin 4 → ℝ :=
  ![r * (p.ΛH / p.μH), r * (p.ΛS / p.μS), r * (p.NE * p.γ * p.ΛH / (p.μM * p.μH)),
    r * (p.θ * p.ΛS / (p.μP * p.μS))]

-- For a factor greater than one all upper faces are strictly above the equilibrium.
private theorem enlarged (p : Params) (hp : p.Positive) {r : ℝ} (hr : 1 < r) :
    (feasibleRegion p ⊆ capped (caps p r)) ∧
    (∃ δ > 0, ∀ x ∈ nonnegative, dist x (diseaseFree p) < δ → x ∈ capped (caps p r)) ∧
    (∀ x₀ ∈ capped (caps p r), ∃ x, ForwardSolution p x ∧ x 0 = x₀ ∧
      ∀ t, 0 ≤ t → x t ∈ capped (caps p r)) := by
  have hpos := hp
  obtain ⟨hΛH, hΛS, hμH, hμS, hμM, hμP, _, _, _, _, _, _, _, _, hNE, hγ, hθ⟩ := hp
  have hr' : 0 < r := zero_lt_one.trans hr
  constructor
  · rintro x ⟨hn, hH, hS, hM, hP⟩
    apply mem_capped.mpr
    refine ⟨hn, hH.trans ?_, hS.trans ?_, hM.trans ?_, hP.trans ?_⟩ <;>
      apply le_mul_of_one_le_left (by positivity) hr.le
  constructor
  · have he : ∀ᶠ x : State in 𝓝 (diseaseFree p), x 0 + x 1 < caps p r 0 ∧
        x 3 + x 4 < caps p r 1 ∧ x 2 < caps p r 2 ∧ x 5 < caps p r 3 := by
      apply Filter.Eventually.and _ (Filter.Eventually.and _ (Filter.Eventually.and _ _))
      all_goals
        apply ContinuousAt.eventually_lt
          (by first | exact (continuous_apply _).continuousAt | fun_prop) continuousAt_const
        simp only [diseaseFree, caps, Matrix.cons_val, add_zero]
      all_goals first | exact lt_mul_of_one_lt_left (by positivity) hr | positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
    refine ⟨δ, hδ, fun x hn hx => ?_⟩
    obtain ⟨a, b, c, d⟩ := hball hx
    exact mem_capped.mpr ⟨hn, a.le, b.le, c.le, d.le⟩
  · intro x₀ h₀
    apply exists_capped p hpos (C := caps p r) _ _ _ _ h₀
    all_goals dsimp [caps]; field_simp
    all_goals first | exact hr.le | rfl

-- Strict negativity at equilibrium persists with slightly enlarged population caps.
private theorem decay_certificate (p : Params) (hp : p.Positive) (h : RB p < 1) :
    ∃ (w : Fin 4 → ℝ) (r k : ℝ), (∀ i, 0 < w i) ∧ 1 < r ∧ 0 < k ∧ k < p.μH ∧ k < p.μS ∧
      ∀ x ∈ capped (caps p r), burden w (field p x) ≤ -k * burden w x := by
  obtain ⟨w, hw, hb⟩ := balanced p hp
  let e := diseaseFree p
  let A := gainH p e
  let B := gainS p e
  have hq : Real.sqrt (RB p) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using h)
  have hneg (i) : coeff p w A B i < 0 := by
    rw [hb i]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hq) (mul_pos (hw i) (loss_pos p hp i))
  have hn : ∀ᶠ k : ℝ in 𝓝 0, ∀ i, coeff p w ((1 + k) * A) ((1 + k) * B) i < -k * w i := by
    apply eventually_all.mpr
    intro i
    refine ContinuousAt.eventually_lt ?_ (by fun_prop) (by simpa using hneg i)
    fin_cases i <;> dsimp [coeff] <;> fun_prop
  have hμH := hp.2.2.1
  have hμS := hp.2.2.2.1
  have hgt : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
  obtain ⟨k, hk, hkH, hkS, hki⟩ := (hgt.and (((gt_mem_nhds hμH).and
    ((gt_mem_nhds hμS).and hn)).filter_mono nhdsWithin_le_nhds)).exists
  let r := 1 + k
  refine ⟨w, r, k, hw, by dsimp [r]; linarith, hk, hkH, hkS, fun x hx => ?_⟩
  obtain ⟨hnn, hH, hS, _, _⟩ := mem_capped.mp hx
  obtain ⟨_, _, _, _, _, _, _, _, _, hβP, hβM, hP, hM, hε, _⟩ := hp
  have hA : gainH p x ≤ r * A := by
    change p.βP * x 0 / (p.P₀ + p.ε * x 5) ≤ r * (gainH p e)
    calc
      _ ≤ p.βP * x 0 / p.P₀ := div_le_div_of_nonneg_left (mul_nonneg hβP.le (hnn 0)) hP
        (le_add_of_nonneg_right (mul_nonneg hε.le (hnn 5)))
      _ ≤ p.βP * (r * (p.ΛH / p.μH)) / p.P₀ := by
        gcongr; exact (le_add_of_nonneg_right (hnn 1)).trans hH
      _ = _ := by simp [e, gainH, diseaseFree]; ring
  have hB : gainS p x ≤ r * B := by
    change p.βM * x 3 / (p.M₀ + p.ε * x 2) ≤ r * (gainS p e)
    calc
      _ ≤ p.βM * x 3 / p.M₀ := div_le_div_of_nonneg_left (mul_nonneg hβM.le (hnn 3)) hM
        (le_add_of_nonneg_right (mul_nonneg hε.le (hnn 2)))
      _ ≤ p.βM * (r * (p.ΛS / p.μS)) / p.M₀ := by
        gcongr; exact (le_add_of_nonneg_right (hnn 4)).trans hS
      _ = _ := by simp [e, gainS, diseaseFree]; ring
  have hcoeff (i) : coeff p w (gainH p x) (gainS p x) i ≤ coeff p w (r * A) (r * B) i := by
    fin_cases i <;> dsimp [coeff] <;> first | rfl | (gcongr; exact (hw _).le)
  rw [burden_field, burden_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hcoeff i).trans (hki i).le) (hnn _)

-- The two host totals obey the same forced relaxation equation; the forcing is mortality
-- in the infected compartment. Subtraction of the infected part recovers the susceptible part.
private theorem total_bound {p : Params} {x : ℝ → State} (hx : ForwardSolution p x)
    (a b : Fin 6) (N μ d k F : ℝ) (hd : 0 ≤ d) (hF : 0 ≤ F) (hk : k < μ)
    (heq : ∀ y, field p y a + field p y b = -μ * (y a + y b - N) - d * y b)
    (hb : ∀ t ∈ Ici 0, |x t b| ≤ F * Real.exp (-k * t)) {t : ℝ} (ht : 0 ≤ t) :
    |x t a - N| ≤ (|x 0 a + x 0 b - N| + d * F / (μ - k) + F) * Real.exp (-k * t) := by
  have hder (s : ℝ) (hs : s ∈ Ici 0) := hasDerivWithinAt_pi.mp (hx s hs)
  have hz := track (u := fun s => x s a + x s b - N) (g := fun s => -(d * x s b)) hk
    (mul_nonneg hd hF) (fun s hs => (((hder s hs a).add (hder s hs b)).sub_const N).congr_deriv
      (by simpa only [sub_eq_add_neg] using heq (x s))) (fun s hs => by
        rw [abs_neg, abs_mul, abs_of_nonneg hd, mul_assoc]; gcongr; exact hb s hs) ht
  calc
    _ = |(x t a + x t b - N) - x t b| := by congr 1; ring
    _ ≤ |x t a + x t b - N| + |x t b| := abs_sub _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add hz (hb t ht)

-- The initial deviations give a continuous envelope for all six component errors.
private theorem amplitude (p : Params) (hp : p.Positive) {w : Fin 4 → ℝ} {k r : ℝ}
    (hw : ∀ i, 0 < w i) (hkH : k < p.μH) (hkS : k < p.μS)
    (hdec : ∀ x ∈ capped (caps p r), burden w (field p x) ≤ -k * burden w x) :
    ∃ V : State → ℝ, Continuous V ∧ V (diseaseFree p) = 0 ∧ ∀ x : ℝ → State,
      ForwardSolution p x → (∀ t ∈ Ici 0, x t ∈ capped (caps p r)) →
      ∀ t ∈ Ici 0, dist (x t) (diseaseFree p) ≤ V (x 0) * Real.exp (-k * t) := by
  let F (y : State) (i : Fin 4) := |burden w y| / w i
  let H (y : State) := |y 0 + y 1 - p.ΛH / p.μH| + p.dB * F y 0 / (p.μH - k) + F y 0
  let S (y : State) := |y 3 + y 4 - p.ΛS / p.μS| + p.dS * F y 2 / (p.μS - k) + F y 2
  let V (y : State) : ℝ := H y + S y + ∑ i, F y i
  have hF (y : State) (i : Fin 4) : 0 ≤ F y i := div_nonneg (abs_nonneg _) (hw i).le
  have hdB := hp.2.2.2.2.2.2.1
  have hdS := hp.2.2.2.2.2.2.2.1
  have hH (y : State) : 0 ≤ H y := by dsimp only [H]; positivity [hF y 0, sub_pos.mpr hkH]
  have hS (y : State) : 0 ≤ S y := by dsimp only [S]; positivity [hF y 2, sub_pos.mpr hkS]
  have hsum (y) : 0 ≤ ∑ i, F y i := Finset.sum_nonneg fun i _ => hF y i
  have hvH (y) : H y ≤ V y := by dsimp [V]; linarith [hS y, hsum y]
  have hvS (y) : S y ≤ V y := by dsimp [V]; linarith [hH y, hsum y]
  have hvF (y i) : F y i ≤ V y := by
    apply (Finset.single_le_sum (f := F y) (fun j _ => hF y j) (Finset.mem_univ i)).trans
    dsimp [V]; linarith [hH y, hS y]
  refine ⟨V, ?_, ?_, fun x hx hxreg t ht => ?_⟩
  · dsimp [V, H, S, F]; fun_prop
  · simp [V, H, S, F, burden_apply, Fin.sum_univ_four, infectedIndex, diseaseFree]
  have hn (s : ℝ) (hs : 0 ≤ s) := (mem_capped.mp (hxreg s hs)).1
  have hBd (s : ℝ) (hs : 0 ≤ s) := (burden w).hasFDerivAt.comp_hasDerivWithinAt s (hx s hs)
  have hQ (s : ℝ) (hs : 0 ≤ s) := scalar_bound (-k) hBd (fun z hz => hdec _ (hxreg z hz)) hs
  have hb (i : Fin 4) (s : ℝ) (hs : 0 ≤ s) :
      |x s (infectedIndex i)| ≤ F (x 0) i * Real.exp (-k * s) := by
    rw [abs_of_nonneg (hn s hs _)]
    dsimp only [F]; rw [div_mul_eq_mul_div, le_div_iff₀ (hw i), mul_comm (x s _)]
    calc
      _ ≤ burden w (x s) := by
        rw [burden_apply]; exact Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (hn s hs _))
          (Finset.mem_univ i)
      _ ≤ _ := (hQ s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _))
  have huH : |x t 0 - p.ΛH / p.μH| ≤ H (x 0) * Real.exp (-k * t) :=
    total_bound hx 0 1 _ _ _ k (F (x 0) 0) hdB.le (hF _ _) hkH (fun y => by
      dsimp [field]; have hm := hp.2.2.1.ne'; field_simp; ring) (hb 0) ht
  have huS : |x t 3 - p.ΛS / p.μS| ≤ S (x 0) * Real.exp (-k * t) :=
    total_bound hx 3 4 _ _ _ k (F (x 0) 2) hdS.le (hF _ _) hkS (fun y => by
      dsimp [field]; have hm := hp.2.2.2.1.ne'; field_simp; ring) (hb 2) ht
  apply (dist_pi_le_iff (mul_nonneg ((hH _).trans (hvH _)) (Real.exp_nonneg _))).2
  intro i
  have hi (j : Fin 4) :=
    (hb j t ht).trans (mul_le_mul_of_nonneg_right (hvF _ j) (Real.exp_nonneg _))
  fin_cases i
  · exact huH.trans (mul_le_mul_of_nonneg_right (hvH _) (Real.exp_nonneg _))
  · simpa [diseaseFree, infectedIndex, Real.dist_eq] using hi 0
  · simpa [diseaseFree, infectedIndex, Real.dist_eq] using hi 1
  · exact huS.trans (mul_le_mul_of_nonneg_right (hvS _) (Real.exp_nonneg _))
  · simpa [diseaseFree, infectedIndex, Real.dist_eq] using hi 2
  · simpa [diseaseFree, infectedIndex, Real.dist_eq] using hi 3

-- The enlarged invariant region gives one estimate both for nearby nonnegative states and
-- for the entire feasible region. Local uniqueness transfers it to every forward solution.
private theorem subcritical (p : Params) (hp : p.Positive) (h : RB p < 1) :
    LocallyAsymptoticallyStable p nonnegative (diseaseFree p) ∧
    GloballyAsymptoticallyStable p (feasibleRegion p) (diseaseFree p) := by
  obtain ⟨w, r, k, hw, hr, hk, hkH, hkS, hd⟩ := decay_certificate p hp h
  obtain ⟨hsub, ⟨ρ, hρ, hnear⟩, hexis⟩ := enlarged p hp hr
  obtain ⟨V, hV, hV₀, hbound⟩ := amplitude p hp hw hkH hkS hd
  let e := diseaseFree p
  have bound {x : ℝ → State} (hx : ForwardSolution p x) (h₀ : x 0 ∈ capped (caps p r)) :
      ∀ t ∈ Ici 0, dist (x t) e ≤ V (x 0) * Real.exp (-k * t) := by
    obtain ⟨y, hy, hy₀, hyreg⟩ := hexis _ h₀
    have hxy := eq_forward p hp hx hy hy₀.symm (fun t ht => (mem_capped.mp (hyreg t ht)).1)
    apply hbound x hx
    exact fun t ht => hxy ht ▸ hyreg t ht
  have lim {x : ℝ → State} (hx : ForwardSolution p x) (h₀ : x 0 ∈ capped (caps p r)) :
      Tendsto x atTop (𝓝 e) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun t => dist_nonneg)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => bound hx h₀ t ht)
    have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
    simpa [Function.comp_def, neg_mul] using hlim.const_mul (V (x 0))
  have stable : LyapunovStable p nonnegative e := by
    intro ε hε
    obtain ⟨d, hd₀, hv⟩ := Metric.mem_nhds_iff.mp
      (hV.continuousAt (Iio_mem_nhds (show V e < ε from hV₀ ▸ hε)))
    refine ⟨min ρ d, lt_min hρ hd₀, fun x hx hn hx₀ t ht => ?_⟩
    have hb := bound hx (hnear _ hn (lt_min_iff.mp hx₀).1)
    have hvpos : 0 ≤ V (x 0) := (dist_nonneg (x := x 0) (y := e)).trans (by simpa using hb 0 le_rfl)
    have hexp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht)
    exact (hb t ht).trans_lt ((mul_le_of_le_one_right hvpos hexp).trans_lt
      (hv (lt_min_iff.mp hx₀).2))
  refine ⟨⟨stable, ρ, hρ, fun y hn hy => ?_⟩, ⟨?_, fun y hy => feasible_forward p hp hy, ?_⟩⟩
  · have hyreg := hnear _ hn hy
    obtain ⟨x, hx, hx₀, _⟩ := hexis y hyreg
    exact ⟨⟨x, hx, hx₀⟩, fun z hz hz₀ => lim hz (hz₀ ▸ hyreg)⟩
  · intro ε hε
    obtain ⟨d, hd₀, hd⟩ := stable ε hε
    exact ⟨d, hd₀, fun x hx hn => hd x hx hn.1⟩
  · exact fun x hx hn => lim hx (hsub hn)

public section

/-- **Human–snail schistosomiasis threshold.** For strictly positive parameters, the
disease-free state is an equilibrium. It is locally asymptotically stable relative to the
nonnegative states when `R_B < 1`, and is not Lyapunov stable relative to them when `R_B > 1`.
For `R_B < 1` it is globally asymptotically stable on `feasibleRegion`, including its boundary;
forward existence and invariance of the region are part of global stability. Varying only the
treatment rate gives elasticity `(ω / R_B) ∂R_B/∂ω = -ω / (2 (μ_H + ω + d_B)) < 0`.

Source: S. Mushayabasa and C. P. Bhunu, "Modeling schistosomiasis and HIV/AIDS codynamics",
Computational and Mathematical Methods in Medicine (2011), article 846174, Sections 3.2–3.3,
Equations (24)–(29), (31), Theorems 3–5, https://doi.org/10.1155/2011/846174. -/
theorem diseaseFree_threshold (p : Params) (hp : p.Positive) :
    field p (diseaseFree p) = 0 ∧
    (RB p < 1 → LocallyAsymptoticallyStable p nonnegative (diseaseFree p)) ∧
    (1 < RB p → ¬ LyapunovStable p nonnegative (diseaseFree p)) ∧
    (RB p < 1 → GloballyAsymptoticallyStable p (feasibleRegion p) (diseaseFree p)) ∧
    HasDerivAt (fun ω : ℝ => RB {p with ω := ω})
      (-(RB p) / (2 * (p.μH + p.ω + p.dB))) p.ω ∧
    p.ω / RB p * deriv (fun ω : ℝ => RB {p with ω := ω}) p.ω =
      -(p.ω / (2 * (p.μH + p.ω + p.dB))) ∧
    -(p.ω / (2 * (p.μH + p.ω + p.dB))) < 0 :=
  ⟨field_diseaseFree p hp, fun h => (subcritical p hp h).1, unstable p hp,
    fun h => (subcritical p hp h).2, treatment p hp⟩

end

end WantedExt.Biology.SchistosomiasisThresholdWanted
