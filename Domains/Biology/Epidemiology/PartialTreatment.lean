/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equilibria under partial treatment

In the four-compartment model of `competitive_exclusion`, the same two infection
pressures act on each group. At equilibrium, the two groups therefore carry each
strain in proportion to their sizes. The remaining equations involve just the two
strain totals. If both are positive, shifting mass from one to the other produces
nearby physical equilibria, which obstruct local attraction even at a coverage endpoint.
-/

@[expose] public section

namespace WantedExt.Biology.PartialTreatmentCompetitiveExclusionWanted

open Filter Matrix
open scoped Topology

/-- Infection proportions in the order `(w_u, w_t, r_u, r_t)`. -/
abbrev State := Fin 4 → ℝ

/-- Nonnegative infections within the untreated and treated population capacities. -/
def stateSpace (f : ℝ) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 2 ≤ 1 - f ∧ x 1 + x 3 ≤ f}

/-- The well-mixed SIS system without co-infection or super-infection. -/
noncomputable def field (κ g f ε c : ℝ) (x : State) : State :=
  ![κ * (x 0 + (1 - ε) * x 1) * ((1 - f) - x 0 - x 2) - g * x 0,
    κ * (x 0 + (1 - ε) * x 1) * (f - x 1 - x 3) - g * x 1,
    κ * (1 - c) * (x 2 + x 3) * ((1 - f) - x 0 - x 2) - g * x 2,
    κ * (1 - c) * (x 2 + x 3) * (f - x 1 - x 3) - g * x 3]

/-- Sensitive-strain new-infection matrix at the infection-free equilibrium. -/
noncomputable def sensitiveInfections (κ f ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![κ * (1 - f), κ * (1 - f) * (1 - ε);
     κ * f, κ * f * (1 - ε)]

/-- Resistant-strain new-infection matrix at the infection-free equilibrium. -/
noncomputable def resistantInfections (κ f c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![κ * (1 - c) * (1 - f), κ * (1 - c) * (1 - f);
     κ * (1 - c) * f, κ * (1 - c) * f]

/-- Sensitive-only endemic state with total prevalence `1 - 1 / R`. -/
noncomputable def sensitiveEndemic (f R : ℝ) : State :=
  ![(1 - f) * (1 - 1 / R), f * (1 - 1 / R), 0, 0]

/-- Resistant-only endemic state with total prevalence `1 - 1 / R`. -/
noncomputable def resistantEndemic (f R : ℝ) : State :=
  ![0, 0, (1 - f) * (1 - 1 / R), f * (1 - 1 / R)]

/-- Local attraction relative to the physical state space by every forward solution. -/
def IsLocallyAttracting (κ g f ε c : ℝ) (e : State) : Prop :=
  ∃ δ > 0, ∀ x : ℝ → State,
    IsIntegralCurveOn x (fun _ => field κ g f ε c) (Set.Ici 0) →
    x 0 ∈ stateSpace f → dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

variable {κ g f ε c : ℝ} {x : State}

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

-- The infection matrices have proportional columns. A determinant calculation
-- also covers zero rows and the case where both roots coincide at zero.
private lemma reproduction (F : Matrix (Fin 2) (Fin 2) ℝ) (hg : 0 < g) {β : ℝ}
    (hβ : 0 ≤ β) (hd : F 0 0 * F 1 1 = F 0 1 * F 1 0) (ht : F 0 0 + F 1 1 = β) :
    R0 F (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = β / g := by
  have hi : (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = g⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul, mul_one, inv_mul_cancel₀ hg.ne', one_smul]
  let K := (g⁻¹ • F).map (algebraMap ℝ ℂ)
  have roots (z : ℂ) : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - K).det =
      z * (z - (↑(β / g) : ℂ)) := by
    have e : (F 0 0 : ℂ) * F 1 1 = (F 0 1 : ℂ) * F 1 0 := by exact_mod_cast hd
    rw [← ht, Matrix.det_fin_two]
    simp [K, Matrix.algebraMap_matrix_apply, div_eq_mul_inv]
    linear_combination (↑g : ℂ)⁻¹ ^ 2 * e
  have spec : spectrum ℂ K = {0, (↑(β / g) : ℂ)} := by
    ext z
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, roots, isUnit_iff_ne_zero,
      not_not, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [R0, hi, Matrix.mul_smul, Matrix.mul_one]
  change (spectralRadius ℂ K).toReal = β / g
  rw [spectralRadius_eq_of_unital, spec, iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hβ, abs_of_pos hg]

/-- For positive transmission `κ` and recovery `g`, coverage `f ∈ [0,1]` and efficacy
`ε` and resistance cost `c` at most one, the sensitive and resistant next-generation
spectral radii are `κ (1 - ε f) / g` and `κ (1 - c) / g`. Resistance has the larger
reproduction number exactly when its cost is less than efficacy times coverage. -/
theorem partialTreatment_R0 (κ g f ε c : ℝ) (hκ : 0 < κ) (hg : 0 < g)
    (hf : f ∈ Set.Icc 0 1) (hε : ε ≤ 1) (hc : c ≤ 1) :
    let Rw := R0 (sensitiveInfections κ f ε) (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let Rr := R0 (resistantInfections κ f c) (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Rw = κ * (1 - ε * f) / g ∧ Rr = κ * (1 - c) / g ∧ (Rw < Rr ↔ c < ε * f) := by
  intro Rw Rr
  have hw : Rw = κ * (1 - ε * f) / g := by
    apply reproduction _ hg (mul_nonneg hκ.le (sub_nonneg.mpr
      ((mul_le_of_le_one_left hf.1 hε).trans hf.2)))
    · simp [sensitiveInfections]; ring
    · simp [sensitiveInfections]; ring
  have hr : Rr = κ * (1 - c) / g := by
    apply reproduction _ hg (mul_nonneg hκ.le (sub_nonneg.mpr hc))
    · simp [resistantInfections]
    · simp [resistantInfections]; ring
  refine ⟨hw, hr, ?_⟩
  rw [hw, hr, div_lt_div_iff_of_pos_right hg, mul_lt_mul_iff_right₀ hκ, sub_lt_sub_iff_left]

private noncomputable def splitState (f w r : ℝ) : State :=
  ![(1 - f) * w, f * w, (1 - f) * r, f * r]

private lemma split_mem (hf : f ∈ Set.Icc 0 1) {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r)
    (h : w + r ≤ 1) : splitState f w r ∈ stateSpace f := by
  have h0 := hf.1
  have h1 := sub_nonneg.mpr hf.2
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact mul_nonneg h1 hw
    · exact mul_nonneg h0 hw
    · exact mul_nonneg h1 hr
    · exact mul_nonneg h0 hr
  · change (1 - f) * w + (1 - f) * r ≤ 1 - f
    rw [← mul_add]
    exact mul_le_of_le_one_right h1 h
  · change f * w + f * r ≤ f
    rw [← mul_add]
    exact mul_le_of_le_one_right h0 h

private lemma split_zero {w r : ℝ} : splitState f w r = 0 ↔ w = 0 ∧ r = 0 := by
  constructor
  · intro eq
    have t := congrFun eq 0
    have u := congrFun eq 1
    have v := congrFun eq 2
    have z := congrFun eq 3
    change (1 - f) * w = 0 at t
    change f * w = 0 at u
    change (1 - f) * r = 0 at v
    change f * r = 0 at z
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    funext i
    fin_cases i <;> simp [splitState]

private lemma split_stationary (κ g f ε c w r : ℝ) :
    field κ g f ε c (splitState f w r) = 0 ↔
      w * (κ * (1 - ε * f) * (1 - w - r) - g) = 0 ∧
      r * (κ * (1 - c) * (1 - w - r) - g) = 0 := by
  rw [← split_zero (f := f)]
  apply iff_of_eq
  apply congrArg (fun y : State => y = 0)
  funext i
  fin_cases i <;> simp [field, splitState] <;> ring

private lemma endemicLevel {β : ℝ} (hg : 0 < g) (h : 1 < β / g) :
    0 ≤ 1 - 1 / (β / g) ∧ 1 - 1 / (β / g) ≤ 1 ∧ β * (1 - (1 - 1 / (β / g))) = g := by
  have hβ : 0 < β := hg.trans (by simpa using (lt_div_iff₀ hg).mp h)
  have hp := div_pos hβ hg
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using h.le)),
    sub_le_self _ (div_pos zero_lt_one hp).le, ?_⟩
  rw [sub_sub_cancel]
  field_simp

/-- For coverage in `[0,1]` and positive recovery, each strain whose effective
transmission divided by recovery exceeds one has a physical single-strain equilibrium
with total prevalence one minus the reciprocal of that ratio. -/
theorem isolated_strain_equilibria (κ g f ε c : ℝ) (hg : 0 < g) (hf : f ∈ Set.Icc 0 1) :
    let W := κ * (1 - ε * f) / g
    let R := κ * (1 - c) / g
    (1 < W → sensitiveEndemic f W ∈ stateSpace f ∧ field κ g f ε c (sensitiveEndemic f W) = 0) ∧
    (1 < R → resistantEndemic f R ∈ stateSpace f ∧ field κ g f ε c (resistantEndemic f R) = 0) := by
  intro W R
  constructor
  · intro h
    obtain ⟨pos, le, eq⟩ := endemicLevel hg h
    have bal : sensitiveEndemic f W = splitState f (1 - 1 / W) 0 := by
      simp [sensitiveEndemic, splitState]
    rw [bal, split_stationary]
    refine ⟨split_mem hf pos le_rfl (by rw [add_zero]; exact le), ?_⟩
    simp only [W, sub_zero, eq, sub_self, mul_zero, zero_mul, and_self]
  · intro h
    obtain ⟨pos, le, eq⟩ := endemicLevel hg h
    have bal : resistantEndemic f R = splitState f 0 (1 - 1 / R) := by
      simp [resistantEndemic, splitState]
    rw [bal, split_stationary]
    refine ⟨split_mem hf le_rfl pos (by rw [zero_add]; exact le), ?_⟩
    simp only [R, sub_zero, eq, sub_self, mul_zero, zero_mul, and_self]

-- At equilibrium, both compartments see the same total pressure. First compare
-- their combined infections, then use the common susceptible fraction for each strain.
private lemma balanced {A B : ℝ} (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (a : A * (1 - f - x 0 - x 2) - g * x 0 = 0)
    (b : A * (f - x 1 - x 3) - g * x 1 = 0)
    (d : B * (1 - f - x 0 - x 2) - g * x 2 = 0)
    (e : B * (f - x 1 - x 3) - g * x 3 = 0) :
    x = splitState f (x 0 + x 1) (x 2 + x 3) := by
  have mass : f * (x 0 + x 2) - (1 - f) * (x 1 + x 3) = 0 := by
    apply mul_left_cancel₀ (show A + B + g ≠ 0 by linarith)
    rw [mul_zero]
    linear_combination -f * a + (1 - f) * b - f * d + (1 - f) * e
  have w : x 0 - (1 - f) * (x 0 + x 1) = 0 := by
    apply mul_left_cancel₀ hg.ne'
    rw [mul_zero]
    linear_combination -f * a + (1 - f) * b - A * mass
  have r : x 2 - (1 - f) * (x 2 + x 3) = 0 := by
    apply mul_left_cancel₀ hg.ne'
    rw [mul_zero]
    linear_combination -f * d + (1 - f) * e - B * mass
  funext i
  fin_cases i <;> simp [splitState] <;> linarith

/-- With nonnegative transmission, positive recovery and efficacy and cost at most one,
a physical state is stationary exactly when both strains split in the coverage proportions
and each present strain has effective transmission times the susceptible fraction equal
to recovery. No division by a group size is needed. -/
theorem equilibrium_iff_totals (hκ : 0 ≤ κ) (hg : 0 < g) (hε : ε ≤ 1) (hc : c ≤ 1)
    (hx : x ∈ stateSpace f) :
    let w := x 0 + x 1
    let r := x 2 + x 3
    field κ g f ε c x = 0 ↔
      x = ![(1 - f) * w, f * w, (1 - f) * r, f * r] ∧
      w * (κ * (1 - ε * f) * (1 - w - r) - g) = 0 ∧
      r * (κ * (1 - c) * (1 - w - r) - g) = 0 := by
  intro w r
  constructor
  · intro eq
    have A := mul_nonneg hκ (add_nonneg (hx.1 0) (mul_nonneg (sub_nonneg.mpr hε) (hx.1 1)))
    have B := mul_nonneg (mul_nonneg hκ (sub_nonneg.mpr hc)) (add_nonneg (hx.1 2) (hx.1 3))
    have bal := balanced (x := x) (f := f) hg A B (congrFun eq 0) (congrFun eq 1)
      (congrFun eq 2) (congrFun eq 3)
    exact ⟨bal, (split_stationary κ g f ε c w r).mp (by rw [← bal]; exact eq)⟩
  · rintro ⟨bal, eq⟩
    exact (congrArg (field κ g f ε c) bal).trans ((split_stationary κ g f ε c w r).mpr eq)

/-- Below or at both transmission thresholds, zero is the only physical equilibrium,
including at zero and full coverage. Transmission is nonnegative, recovery positive,
and efficacy and cost at most one. -/
theorem no_endemic_below_threshold (hκ : 0 ≤ κ) (hg : 0 < g) (hε : ε ≤ 1) (hc : c ≤ 1)
    (hw : κ * (1 - ε * f) ≤ g) (hr : κ * (1 - c) ≤ g)
    (hx : x ∈ stateSpace f) (eq : field κ g f ε c x = 0) : x = 0 := by
  obtain ⟨bal, ew, er⟩ := (equilibrium_iff_totals hκ hg hε hc hx).mp eq
  have a := add_nonneg (hx.1 0) (hx.1 1)
  have b := add_nonneg (hx.1 2) (hx.1 3)
  have cap : 0 ≤ 1 - (x 0 + x 1) - (x 2 + x 3) := by linarith [hx.2.1, hx.2.2]
  have vanishes (β y : ℝ) (hy : 0 ≤ y) (hb : β ≤ g) (hs : y ≤ x 0 + x 1 + (x 2 + x 3))
      (he : y * (β * (1 - (x 0 + x 1) - (x 2 + x 3)) - g) = 0) : y = 0 := by
    rcases mul_eq_zero.mp he with h | h
    · exact h
    · by_contra hn
      have hpos := mul_pos hg (lt_of_le_of_ne hy (Ne.symm hn))
      linarith [mul_le_mul_of_nonneg_right hb cap, mul_le_mul_of_nonneg_left hs hg.le]
  exact bal.trans ((split_zero (f := f)).mpr
    ⟨vanishes _ _ a hw (le_add_of_nonneg_right b) ew,
      vanishes _ _ b hr (le_add_of_nonneg_left a) er⟩)

/-- A physical equilibrium with both strains present requires equal effective transmission
rates. It is not locally attracting: an arbitrarily small transfer between the strain totals
preserves stationarity and gives a different constant solution. This holds at both coverage
endpoints for nonnegative transmission, positive recovery and efficacy and cost at most one. -/
theorem coexistence_not_attracting (hκ : 0 ≤ κ) (hg : 0 < g) (hf : f ∈ Set.Icc 0 1)
    (hε : ε ≤ 1) (hc : c ≤ 1) (hx : x ∈ stateSpace f) (eq : field κ g f ε c x = 0)
    (hw : 0 < x 0 + x 1) (hr : 0 < x 2 + x 3) :
    κ * (1 - ε * f) = κ * (1 - c) ∧ ¬ IsLocallyAttracting κ g f ε c x := by
  let w := x 0 + x 1
  let r := x 2 + x 3
  obtain ⟨bal, ew, er⟩ := (equilibrium_iff_totals hκ hg hε hc hx).mp eq
  have W : κ * (1 - ε * f) * (1 - w - r) = g :=
    sub_eq_zero.mp ((mul_eq_zero.mp ew).resolve_left hw.ne')
  have R : κ * (1 - c) * (1 - w - r) = g :=
    sub_eq_zero.mp ((mul_eq_zero.mp er).resolve_left hr.ne')
  have nz : 1 - w - r ≠ 0 := by intro h; rw [h, mul_zero] at W; exact hg.ne W
  refine ⟨mul_right_cancel₀ nz (W.trans R.symm), ?_⟩
  rintro ⟨δ, hd, attract⟩
  let y := fun t : ℝ => splitState f (w - t) (r + t)
  have y0 : y 0 = x := by
    simp only [y, sub_zero, add_zero]
    exact bal.symm
  have cont : Continuous y := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun t => (1 - f) * (w - t))
      fun_prop
    · change Continuous (fun t => f * (w - t))
      fun_prop
    · change Continuous (fun t => (1 - f) * (r + t))
      fun_prop
    · change Continuous (fun t => f * (r + t))
      fun_prop
  obtain ⟨η, hη, close⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0)) δ hd
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hη (show 0 < w from hw))
  have near : dist (y t) x < δ := by
    rw [← y0]
    exact close (by simpa [Real.dist_eq, abs_of_pos ht] using (lt_min_iff.mp ht').1)
  have mem : y t ∈ stateSpace f := by
    apply split_mem hf (sub_nonneg.mpr (lt_min_iff.mp ht').2.le) (add_pos hr ht).le
    unfold w
    linarith [hx.2.1, hx.2.2]
  have fixed : field κ g f ε c (y t) = 0 := by
    apply (split_stationary κ g f ε c (w - t) (r + t)).mpr
    rw [show 1 - (w - t) - (r + t) = 1 - w - r by ring, W, R]
    simp
  have curve : IsIntegralCurveOn (fun _ : ℝ => y t) (fun _ => field κ g f ε c) (Set.Ici 0) := by
    intro a _
    change HasDerivWithinAt (fun _ => y t) (field κ g f ε c (y t)) (Set.Ici 0) a
    rw [fixed]
    exact hasDerivWithinAt_const _ _ _
  have same : y t = x := tendsto_nhds_unique tendsto_const_nhds (attract _ curve mem near)
  have h0 : (1 - f) * (w - t) = x 0 := congrFun same 0
  have h1 : f * (w - t) = x 1 := congrFun same 1
  unfold w at h0 h1
  linarith

end WantedExt.Biology.PartialTreatmentCompetitiveExclusionWanted
