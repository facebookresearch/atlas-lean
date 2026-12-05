/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.UpperBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# The finite lower-bound family of Theorem 1

Jin, Lu, Tang and Xiao, §3.3, Example 1 and Lemmas 5–6, with explicit finite estimates.
On a descending grid `b = p₀ > p₁ > ⋯ > pₙ = a` with step `δ`, buyer `k` is triangular with
`vₖ = pₖ` and `vₖ qₖ / (1 - qₖ) = R(pₖ) - R(pₖ₋₁)` (with `R(p₋₁) = 0`). Then

* the anonymous constraint `1 - x⁻² ≤ ∏ refusals` holds at every `x > 1`, and
* the excess revenue is at least `θ (Φ(a) - Φ(b))`, with an explicit `θ → 1`.

Choosing `a → 1`, `b → ∞` and `δ → 0` yields excess revenue at least `∫₁^∞ (1 - e^{-Q}) - ε`.
-/

open MeasureTheory Set Filter Real Topology

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
  (neg_log_le_inv Q_pos strictAntiOn_Q continuousOn_integrand integrableOn_integrand)

/-! ### Comparison inequalities -/

/-- `(R v - R u) / u ≤ Q v - Q u` for `1 < v ≤ u`. -/
lemma R_sub_div_le_Q_sub {v u : ℝ} (hv : 1 < v) (hvu : v ≤ u) :
    (Rgap v - Rgap u) / u ≤ Q v - Q u := by
  have hm : MonotoneOn (fun u => Q v - Q u - (Rgap v - Rgap u) / u) (Ici v) := by
    apply monotoneOn_Ici_of_hasDerivAt
      (f' := fun u => 0 - dRgap u / u - ((0 - dRgap u) * u - (Rgap v - Rgap u) * 1) / u ^ 2)
    · intro u hu
      have hu1 : 1 < u := lt_of_lt_of_le hv hu
      exact ((hasDerivAt_const u (Q v)).sub (hasDerivAt_Qgap hu1)).sub
        (((hasDerivAt_const u (Rgap v)).sub (hasDerivAt_Rgap hu1)).div (hasDerivAt_id u)
          (by linarith))
    · intro u hu
      have hu1 : 1 < u := lt_of_lt_of_le hv hu.le
      have hR : Rgap u ≤ Rgap v := (strictAntiOn_Rgap hv hu1 hu).le
      have hu0 : 0 < u := by linarith
      have e : 0 - dRgap u / u - ((0 - dRgap u) * u - (Rgap v - Rgap u) * 1) / u ^ 2 =
          (Rgap v - Rgap u) / u ^ 2 := by field_simp; ring
      rw [e]; exact div_nonneg (by linarith) (by positivity)
  have h := hm (mem_Ici.2 le_rfl) hvu hvu
  simp only [sub_self, zero_div] at h
  linarith

/-- `Q v - Q u ≤ (R v - R u) / v` for `1 < v ≤ u`. -/
lemma Q_sub_le_R_sub_div {v u : ℝ} (hv : 1 < v) (hvu : v ≤ u) :
    Q v - Q u ≤ (Rgap v - Rgap u) / v := by
  have hm : MonotoneOn (fun u => (Rgap v - Rgap u) / v - (Q v - Q u)) (Ici v) := by
    apply monotoneOn_Ici_of_hasDerivAt
      (f' := fun u => (0 - dRgap u) / v - (0 - dRgap u / u))
    · intro u hu
      have hu1 : 1 < u := lt_of_lt_of_le hv hu
      exact (((hasDerivAt_const u (Rgap v)).sub (hasDerivAt_Rgap hu1)).div_const v).sub
        ((hasDerivAt_const u (Q v)).sub (hasDerivAt_Qgap hu1))
    · intro u hu
      have hu1 : 1 < u := lt_of_lt_of_le hv hu.le
      have hd := dRgap_neg hu1
      have e : (0 - dRgap u) / v - (0 - dRgap u / u) = (-dRgap u) * (1 / v - 1 / u) := by ring
      rw [e]
      apply mul_nonneg (by linarith)
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) hu.le
  have h := hm (mem_Ici.2 le_rfl) hvu hvu
  simp only [sub_self, zero_div] at h
  linarith

/-- `R v - R u ≤ u (Q v - Q u)` for `1 < v ≤ u`. -/
lemma R_sub_le_mul_Q_sub {v u : ℝ} (hv : 1 < v) (hvu : v ≤ u) :
    Rgap v - Rgap u ≤ u * (Q v - Q u) := by
  have := R_sub_div_le_Q_sub hv hvu
  rwa [div_le_iff₀ (by linarith), mul_comm] at this

/-- `-Q' ≤ 3 / (a (a² - 1))` on `[a, ∞)`. -/
lemma Q_sub_le_lipschitz {a v u : ℝ} (ha : 1 < a) (hav : a ≤ v) (hvu : v ≤ u) :
    Q v - Q u ≤ 3 / (a * (a ^ 2 - 1)) * (u - v) := by
  set M := 3 / (a * (a ^ 2 - 1))
  have hm : MonotoneOn (fun t => Q t + M * t) (Ici a) := by
    apply monotoneOn_Ici_of_hasDerivAt (f' := fun t => dRgap t / t + M * 1)
    · intro t ht
      exact (hasDerivAt_Qgap (lt_of_lt_of_le ha ht)).add ((hasDerivAt_id t).const_mul M)
    · intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le ha ht.le
      have hb := neg_log_le_inv ht1
      have ht2 : 0 < t ^ 2 - 1 := by nlinarith
      have ha2 : 0 < a ^ 2 - 1 := by nlinarith
      have h1 : -dRgap t ≤ 3 / (t ^ 2 - 1) := by
        unfold dRgap
        have := neg_log_one_sub_inv_sq_pos ht1
        have : 2 / (t ^ 2 - 1) ≤ 3 / (t ^ 2 - 1) := div_le_div_of_nonneg_right (by norm_num) ht2.le
        linarith
      have h2 : -dRgap t / t ≤ 3 / (t ^ 2 - 1) / t :=
        div_le_div_of_nonneg_right h1 (by linarith)
      have h3 : 3 / (t ^ 2 - 1) / t ≤ M := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : a * (a ^ 2 - 1) ≤ (t ^ 2 - 1) * t := by
          have := mul_le_mul ht.le (by nlinarith : a ^ 2 - 1 ≤ t ^ 2 - 1) ha2.le (by linarith)
          linarith
        linarith
      have : -dRgap t / t = -(dRgap t / t) := by ring
      linarith
  have h := hm (mem_Ici.2 hav) (mem_Ici.2 (hav.trans hvu)) hvu
  simp only at h
  linarith

/-- **Upper comparison of the potential.** `Φ(v) - Φ(u) ≤ e^{-Q u} ((R v - R u) - (Q v - Q u))`. -/
theorem potential_sub_le {v u : ℝ} (hv : 1 < v) (hvu : v ≤ u) :
    potential v - potential u ≤ exp (-Q u) * ((Rgap v - Rgap u) - (Q v - Q u)) := by
  set F : ℝ → ℝ := fun u => exp (-Q u) * ((Rgap v - Rgap u) - (Q v - Q u)) -
    ((v - 1) * integrand v - (u - 1) * integrand u + ∫ t in v..u, integrand t) with hF
  have hm : MonotoneOn F (Ici v) := by
    apply monotoneOn_Ici_of_hasDerivAt
      (f' := fun u => exp (-Q u) * -(dRgap u / u) * ((Rgap v - Rgap u) - (Q v - Q u)) +
        exp (-Q u) * ((0 - dRgap u) - (0 - dRgap u / u)) -
        (0 - (1 * integrand u + (u - 1) * (0 - exp (-Q u) * -(dRgap u / u))) +
          integrand u))
    · intro z hz
      have hz1 : 1 < z := lt_of_lt_of_le hv hz
      have hg : HasDerivAt integrand (0 - exp (-Q z) * -(dRgap z / z)) z := by
        have := ((hasDerivAt_Qgap hz1).neg.exp).const_sub 1
        convert this using 1
        · funext x; simp [integrand]
        · simp only [Pi.neg_apply]; ring
      have hint : HasDerivAt (fun w => ∫ t in v..w, integrand t) (integrand z) z := by
        apply intervalIntegral.integral_hasDerivAt_right
        · apply ContinuousOn.intervalIntegrable
          refine continuousOn_integrand.mono fun t ht => ?_
          rw [uIcc_of_le hz] at ht
          exact lt_of_lt_of_le hv ht.1
        · exact continuousOn_integrand.stronglyMeasurableAtFilter isOpen_Ioi z hz1
        · exact continuousOn_integrand.continuousAt (Ioi_mem_nhds hz1)
      have := (((hasDerivAt_Qgap hz1).neg.exp).mul
        (((hasDerivAt_const z (Rgap v)).sub (hasDerivAt_Rgap hz1)).sub
          ((hasDerivAt_const z (Q v)).sub (hasDerivAt_Qgap hz1)))).sub
        (((hasDerivAt_const z ((v - 1) * integrand v)).sub
          (((hasDerivAt_id z).sub_const 1).mul hg)).add hint)
      convert this using 1
      · funext w; simp only [hF, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id]
      · simp only [id, Pi.neg_apply, Pi.sub_apply]
    · intro z hz
      have hz1 : 1 < z := lt_of_lt_of_le hv hz.le
      have hd := dRgap_neg hz1
      have hD : 0 ≤ (Rgap v - Rgap z) - (Q v - Q z) := by
        have h1 := Q_sub_le_R_sub_div hv hz.le
        have hR : Rgap z ≤ Rgap v := (strictAntiOn_Rgap hv hz1 hz).le
        have : (Rgap v - Rgap z) / v ≤ Rgap v - Rgap z :=
          div_le_self (by linarith) (by linarith)
        linarith
      have e : exp (-Q z) * -(dRgap z / z) * ((Rgap v - Rgap z) - (Q v - Q z)) +
          exp (-Q z) * ((0 - dRgap z) - (0 - dRgap z / z)) -
          (0 - (1 * integrand z + (z - 1) * (0 - exp (-Q z) * -(dRgap z / z))) +
            integrand z) =
          exp (-Q z) * (-(dRgap z / z)) * ((Rgap v - Rgap z) - (Q v - Q z)) := by
        have : z ≠ 0 := by linarith
        field_simp; ring
      rw [e]
      have : 0 ≤ -(dRgap z / z) := by linarith [dRgap_div_neg hz1]
      positivity
  have h := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hvu) hvu
  simp only [hF, sub_self, intervalIntegral.integral_same, mul_zero, add_zero] at h
  rw [potential_sub hv hvu]
  linarith

/-! ### Bounds on the potential and on `∫₁^∞ (1 - e^{-Q})` -/

lemma integral_Ioi_two_mul_rpow {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi b, 2 * t ^ (-2 : ℝ) = 2 / b := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hb]
  norm_num
  rw [rpow_neg_one]; ring

lemma integral_Ioi_gapIntegrand_le {b : ℝ} (hb : 2 ≤ b) :
    ∫ t in Ioi b, integrand t ≤ 2 / b := by
  rw [← integral_Ioi_two_mul_rpow (by linarith)]
  apply setIntegral_mono_on (integrableOn_integrand.mono_set (Ioi_subset_Ioi (by linarith)))
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul 2) measurableSet_Ioi
  intro t ht
  exact gapIntegrand_le (le_of_lt (lt_of_le_of_lt hb ht))

lemma potential_le_four_div {b : ℝ} (hb : 2 ≤ b) : potential b ≤ 4 / b := by
  unfold potential
  have h1 := gapIntegrand_le hb
  have h2 := integral_Ioi_gapIntegrand_le hb
  have hb0 : 0 < b := by linarith
  have h3 : (b - 1) * integrand b ≤ 2 / b := by
    calc (b - 1) * integrand b ≤ (b - 1) * (2 * b ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 2 / b := by
          rw [rpow_neg hb0.le, rpow_two, ← div_eq_mul_inv, mul_div_assoc',
            div_le_div_iff₀ (by positivity) hb0]
          nlinarith
  have : 2 / b + 2 / b = 4 / b := by ring
  linarith

lemma gapIntegral_le_potential_add {a : ℝ} (ha : 1 < a) :
    ∫ t in Ioi 1, integrand t ≤ potential a + (a - 1) := by
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi integrableOn_integrand ha.le
  have h1 : ∫ t in (1 : ℝ)..a, integrand t ≤ a - 1 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := a) (C := 1)
      (f := integrand) (fun t ht => by
        rw [uIoc_of_le ha.le] at ht
        rw [Real.norm_eq_abs, abs_of_nonneg (gapIntegrand_nonneg ht.1)]
        exact gapIntegrand_le_one t)
    rw [abs_of_nonneg (by linarith)] at this
    linarith [le_abs_self (∫ t in (1 : ℝ)..a, integrand t), Real.norm_eq_abs
      (∫ t in (1 : ℝ)..a, integrand t)]
  have h2 : 0 ≤ (a - 1) * integrand a := mul_nonneg (by linarith) (gapIntegrand_nonneg ha)
  unfold potential
  linarith

lemma gapIntegral_le_three : ∫ t in Ioi 1, integrand t ≤ 3 := by
  have h := gapIntegral_le_potential_add (a := 2) (by norm_num)
  have := potential_le_four_div (b := 2) le_rfl
  norm_num at h this
  linarith

/-! ### The grid instance -/

/-- Triangular buyers on the points `vs`, started from accumulated `R`-level `W`:
`v q / (1 - q) = R v - W`, i.e. `q = (R v - W) / (v + R v - W)`. -/
noncomputable def gridTri : ℝ → List ℝ → List (ℝ × ℝ)
  | _, [] => []
  | W, v :: vs => (v, (Rgap v - W) / (v + (Rgap v - W))) :: gridTri (Rgap v) vs

/-- The descending grid `u - δ, u - 2δ, …, u - nδ`. -/
def downGrid (u δ : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => (u - δ) :: downGrid (u - δ) δ n

lemma triRefuse_grid {v W x : ℝ} (hv : 0 < v) (hΔ : 0 ≤ Rgap v - W) (hx : 0 < x) (hxv : x ≤ v) :
    triRefuse v ((Rgap v - W) / (v + (Rgap v - W))) x = x / (x + (Rgap v - W)) := by
  rw [triRefuse_of_le hx hxv]
  generalize Rgap v - W = Δ at *
  have h1 : 0 < v + Δ := by linarith
  have e : 1 - Δ / (v + Δ) = v / (v + Δ) := by field_simp; ring
  rw [e, div_eq_div_iff (by positivity) (by linarith)]
  field_simp

lemma div_add_ge_exp {x Δ : ℝ} (hx : 0 < x) (hΔ : 0 ≤ Δ) : exp (-(Δ / x)) ≤ x / (x + Δ) := by
  have h := add_one_le_exp (Δ / x)
  rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by linarith)]
  have : x + Δ = x * (Δ / x + 1) := by field_simp; ring
  rw [this]
  nlinarith [exp_pos (Δ / x)]

lemma valid_gridTri_cons {v W : ℝ} (hv : 0 < v) (hΔ : 0 ≤ Rgap v - W) :
    0 ≤ v ∧ 0 ≤ (Rgap v - W) / (v + (Rgap v - W)) ∧ (Rgap v - W) / (v + (Rgap v - W)) ≤ 1 := by
  refine ⟨hv.le, div_nonneg hΔ (by linarith), ?_⟩
  rw [div_le_one (by linarith)]; linarith

lemma valid_gridTri_downGrid {δ : ℝ} (hδ : 0 < δ) :
    ∀ (n : ℕ) (u : ℝ), 1 < u - n * δ → Valid (gridTri (Rgap u) (downGrid u δ n)) := by
  intro n
  induction n with
  | zero => intro u _; simp [downGrid, gridTri, Valid]
  | succ n ih =>
    intro u hu
    simp only [downGrid, gridTri]
    have hv1 : 1 < u - δ := by push_cast at hu; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hΔ : 0 ≤ Rgap (u - δ) - Rgap u :=
      sub_nonneg.2 (strictAntiOn_Rgap hv1 (by linarith : (1 : ℝ) < u) (sub_lt_self u hδ)).le
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact valid_gridTri_cons (by linarith) hΔ
    · exact ih (u - δ) (by push_cast at hu ⊢; linarith) a ha

/-- Feasibility along the grid. -/
lemma triProd_grid_ge {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 < x) :
    ∀ (n : ℕ) (u : ℝ), 1 < u - n * δ →
      exp (-(max (Rgap x - Rgap u) 0 / x)) ≤ triProd (gridTri (Rgap u) (downGrid u δ n)) x := by
  have hx0 : 0 < x := by linarith
  intro n
  induction n with
  | zero =>
    intro u _
    simp only [downGrid, gridTri, triProd, List.map_nil, List.prod_nil]
    rw [exp_le_one_iff, neg_nonpos]
    exact div_nonneg (le_max_right _ _) hx0.le
  | succ n ih =>
    intro u hu
    set v := u - δ with hvdef
    have hv1 : 1 < v := by
      simp only [v]; push_cast at hu; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hu1 : 1 < u := by simp only [v] at hv1; linarith
    have hRvu : Rgap u ≤ Rgap v := (strictAntiOn_Rgap hv1 hu1 (sub_lt_self u hδ)).le
    have hrest := ih v (by simp only [v]; push_cast at hu ⊢; linarith)
    have hvalid := valid_gridTri_downGrid hδ n v (by simp only [v]; push_cast at hu ⊢; linarith)
    simp only [downGrid, gridTri]
    rw [triProd_cons]
    by_cases hxv : v < x
    · rw [triRefuse_of_lt (by linarith) hxv, one_mul]
      have hRx : Rgap x ≤ Rgap v := (strictAntiOn_Rgap hv1 hx hxv).le
      rw [max_eq_right (by linarith), zero_div, neg_zero, exp_zero] at hrest
      have h1 : max (Rgap x - Rgap u) 0 = max (Rgap x - Rgap u) 0 := rfl
      have : exp (-(max (Rgap x - Rgap u) 0 / x)) ≤ 1 := by
        rw [exp_le_one_iff, neg_nonpos]; exact div_nonneg (le_max_right _ _) hx0.le
      linarith
    · push Not at hxv
      have hΔ : 0 ≤ Rgap v - Rgap u := by linarith
      rw [triRefuse_grid (by linarith) hΔ hx0 hxv]
      have hRx : Rgap v ≤ Rgap x := by
        rcases eq_or_lt_of_le hxv with h | h
        · rw [h]
        · exact (strictAntiOn_Rgap hx hv1 h).le
      rw [max_eq_left (by linarith)] at hrest
      have hf := div_add_ge_exp hx0 hΔ
      have hprod : exp (-((Rgap v - Rgap u) / x)) * exp (-((Rgap x - Rgap v) / x)) =
          exp (-((Rgap x - Rgap u) / x)) := by
        rw [← exp_add]; congr 1; ring
      have hmax : exp (-(max (Rgap x - Rgap u) 0 / x)) ≤ exp (-((Rgap x - Rgap u) / x)) := by
        rw [max_eq_left (by linarith)]
      calc exp (-(max (Rgap x - Rgap u) 0 / x)) ≤ exp (-((Rgap x - Rgap u) / x)) := hmax
        _ = exp (-((Rgap v - Rgap u) / x)) * exp (-((Rgap x - Rgap v) / x)) := hprod.symm
        _ ≤ x / (x + (Rgap v - Rgap u)) * triProd (gridTri (Rgap v) (downGrid v δ n)) x :=
          mul_le_mul hf hrest (exp_pos _).le (div_nonneg hx0.le (by linarith))

/-- The full grid instance: the top point `b` followed by `n` steps of size `δ`. -/
noncomputable def gridInstance (b δ : ℝ) (n : ℕ) : List (ℝ × ℝ) := gridTri 0 (b :: downGrid b δ n)

lemma valid_gridInstance {b δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 < b - n * δ) :
    Valid (gridInstance b δ n) := by
  have hb : 1 < b := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  intro a ha
  simp only [gridInstance, gridTri, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact valid_gridTri_cons (by linarith) (by rw [sub_zero]; exact (Rgap_pos hb).le)
  · exact valid_gridTri_downGrid hδ n b hn a ha

/-- **Feasibility of the grid instance** (constraint (C3.1) of Jin et al.). -/
theorem gridInstance_feasible {b δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 < b - n * δ) {x : ℝ}
    (hx : 1 < x) : 1 - (x ^ 2)⁻¹ ≤ triProd (gridInstance b δ n) x := by
  have hx0 : 0 < x := by linarith
  have hb : 1 < b := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hrest := triProd_grid_ge hδ hx n b hn
  have hvalid := valid_gridTri_downGrid hδ n b hn
  have hRx : Rgap x / x = -log (1 - (x ^ 2)⁻¹) := by unfold Rgap; field_simp
  have hgoal : 1 - (x ^ 2)⁻¹ = exp (-(Rgap x / x)) := by
    rw [hRx, neg_neg, exp_log (one_sub_inv_sq_pos hx)]
  simp only [gridInstance, gridTri]
  rw [triProd_cons, sub_zero]
  by_cases hxb : b < x
  · rw [triRefuse_of_lt (by linarith) hxb, one_mul]
    have hRx' : Rgap x ≤ Rgap b := (strictAntiOn_Rgap hb hx hxb).le
    rw [max_eq_right (by linarith), zero_div, neg_zero, exp_zero] at hrest
    have : 1 - (x ^ 2)⁻¹ ≤ 1 := by linarith [inv_sq_pos hx]
    linarith
  · push Not at hxb
    have hR0 : 0 ≤ Rgap b - 0 := by rw [sub_zero]; exact (Rgap_pos hb).le
    have h1 := triRefuse_grid (W := 0) (by linarith) hR0 hx0 hxb
    rw [sub_zero] at h1
    rw [h1]
    have hRb : Rgap b ≤ Rgap x := by
      rcases eq_or_lt_of_le hxb with h | h
      · rw [h]
      · exact (strictAntiOn_Rgap hx hb h).le
    rw [max_eq_left (by linarith)] at hrest
    have hf := div_add_ge_exp hx0 (Rgap_pos hb).le
    rw [hgoal]
    calc exp (-(Rgap x / x)) = exp (-(Rgap b / x)) * exp (-((Rgap x - Rgap b) / x)) := by
          rw [← exp_add]; congr 1; ring
      _ ≤ x / (x + Rgap b) * triProd (gridTri (Rgap b) (downGrid b δ n)) x :=
          mul_le_mul hf hrest (exp_pos _).le (div_nonneg hx0.le (by linarith [Rgap_pos hb]))

/-! ### Revenue of the grid instance -/

/-- The grid constants. -/
structure GridConstants (a b δ : ℝ) : Prop where
  one_lt_a : 1 < a
  a_le_b : a ≤ b
  pos : 0 < δ
  small : δ ≤ a - 1

/-- `θ = e^{-(β + M δ + (δ/a) Q a)} (1 - δ/(a-1))` with `β = R b / b`, `M = 3/(a(a²-1))`. -/
noncomputable def gridTheta (a b δ : ℝ) : ℝ :=
  exp (-(Rgap b / b + 3 / (a * (a ^ 2 - 1)) * δ + δ / a * Q a)) * (1 - δ / (a - 1))

lemma grid_step {a b δ : ℝ} (hC : GridConstants a b δ) {u acc P : ℝ} (hua : a ≤ u - δ)
    (hub : u ≤ b) (hacc : gridTheta a b δ * (potential u - potential b) ≤ acc)
    (hP : exp (-(Rgap b / b)) * exp (-((1 + δ / a) * (Q u - Q b))) ≤ P)
    {v q : ℝ} (hvdef : v = u - δ) (hqdef : q = (Rgap v - Rgap u) / (v + (Rgap v - Rgap u))) :
    gridTheta a b δ * (potential v - potential b) ≤ acc + (v - 1) * q * P ∧
      exp (-(Rgap b / b)) * exp (-((1 + δ / a) * (Q v - Q b))) ≤ P * (1 - q) := by
  obtain ⟨ha, hab, hδ, hsmall⟩ := hC
  subst hvdef
  set v := u - δ with hvdef
  have hv1 : 1 < v := lt_of_lt_of_le ha hua
  have hvu : v ≤ u := by rw [hvdef]; linarith
  have hu1 : 1 < u := lt_of_lt_of_le hv1 hvu
  have hb1 : 1 < b := lt_of_lt_of_le hu1 hub
  set Δ := Rgap v - Rgap u with hΔdef
  have hΔ : 0 ≤ Δ := sub_nonneg.2 (strictAntiOn_Rgap hv1 hu1 (sub_lt_self u hδ)).le
  have hv0 : 0 < v := by linarith
  have h1q : 1 - q = v / (v + Δ) := by
    rw [hqdef]; field_simp; ring
  have hq1 : 1 - q = 1 / (1 + Δ / v) := by rw [h1q]; field_simp
  have hvq : (v - 1) * q = (1 - 1 / v) * Δ * (1 - q) := by
    rw [h1q, hqdef]; field_simp
  -- `Δ / v ≤ (1 + δ/a) (Q v - Q u)`
  have hQvu : 0 ≤ Q v - Q u := sub_nonneg.2 (strictAntiOn_Q.antitoneOn hv1 hu1 hvu)
  have hΔv : Δ / v ≤ (1 + δ / a) * (Q v - Q u) := by
    have h := R_sub_le_mul_Q_sub hv1 hvu
    rw [div_le_iff₀ hv0]
    have hu : u ≤ (1 + δ / a) * v := by
      rw [hvdef] at hua ⊢
      have : δ ≤ δ / a * (u - δ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
      nlinarith
    nlinarith
  have hexpq : exp (-(Δ / v)) ≤ 1 - q := by rw [h1q]; exact div_add_ge_exp hv0 hΔ
  have hQb : 0 ≤ Q b := (Q_pos hb1).le
  set ρ := 1 + δ / a with hρ
  have hρ1 : 1 ≤ ρ := by rw [hρ]; linarith [div_nonneg hδ.le (by linarith : (0 : ℝ) ≤ a)]
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  -- new survival
  have hP' : exp (-(Rgap b / b)) * exp (-(ρ * (Q v - Q b))) ≤ P * (1 - q) := by
    calc exp (-(Rgap b / b)) * exp (-(ρ * (Q v - Q b)))
        = (exp (-(Rgap b / b)) * exp (-(ρ * (Q u - Q b)))) *
            exp (-(ρ * (Q v - Q u))) := by
          simp only [← exp_add]; congr 1; ring
      _ ≤ P * exp (-(Δ / v)) := by
          apply mul_le_mul hP (exp_le_exp.2 (by linarith)) (exp_pos _).le hP0
      _ ≤ P * (1 - q) := mul_le_mul_of_nonneg_left hexpq hP0
  refine ⟨?_, hP'⟩
  -- the revenue step
  set κ := exp (-(Rgap b / b + 3 / (a * (a ^ 2 - 1)) * δ + δ / a * Q a)) with hκ
  have hθ : gridTheta a b δ = κ * (1 - δ / (a - 1)) := rfl
  have hθ0 : 0 ≤ gridTheta a b δ := by
    rw [hθ]; apply mul_nonneg (exp_pos _).le
    rw [sub_nonneg, div_le_one (by linarith)]; exact hsmall
  -- `P (1 - q) ≥ κ e^{-Q u}`
  have hL := Q_sub_le_lipschitz ha hua hvu
  have huv : u - v = δ := by rw [hvdef]; ring
  rw [huv] at hL
  have hQa : Q v ≤ Q a := strictAntiOn_Q.antitoneOn ha hv1 hua
  have hQv0 : 0 ≤ Q v := (Q_pos hv1).le
  have hκP : κ * exp (-Q u) ≤ P * (1 - q) := by
    refine le_trans ?_ hP'
    rw [hκ, ← exp_add, ← exp_add]
    apply exp_le_exp.2
    have hda : 0 ≤ δ / a := div_nonneg hδ.le (by linarith)
    have : ρ * (Q v - Q b) ≤ Q u + 3 / (a * (a ^ 2 - 1)) * δ + δ / a * Q a := by
      have e : ρ * (Q v - Q b) =
          Q u + (Q v - Q u) + δ / a * Q v - ρ * Q b := by
        simp only [ρ]; ring
      rw [e]
      have : δ / a * Q v ≤ δ / a * Q a := mul_le_mul_of_nonneg_left hQa hda
      nlinarith
    linarith
  -- potential comparison
  have hpot := potential_sub_le hv1 hvu
  have hD := R_sub_div_le_Q_sub hv1 hvu
  have hpot' : potential v - potential u ≤ exp (-Q u) * ((1 - 1 / u) * Δ) := by
    refine hpot.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    have : (1 - 1 / u) * Δ = Δ - Δ / u := by field_simp
    rw [this]; linarith
  -- `(1 - δ/(a-1)) (1 - 1/u) ≤ 1 - 1/v`
  have hfac : (1 - δ / (a - 1)) * (1 - 1 / u) ≤ 1 - 1 / v := by
    have h1 : δ / (u - 1) ≤ δ / (a - 1) :=
      div_le_div_of_nonneg_left hδ.le (by linarith) (by rw [hvdef] at hua; linarith)
    have h2 : 0 ≤ 1 - 1 / u := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have h3 : (1 - δ / (u - 1)) * (1 - 1 / u) = (v - 1) / u := by
      rw [hvdef]; field_simp; ring
    have h4 : (v - 1) / u ≤ 1 - 1 / v := by
      rw [show 1 - 1 / v = (v - 1) / v by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hv0 hvu
    calc (1 - δ / (a - 1)) * (1 - 1 / u) ≤ (1 - δ / (u - 1)) * (1 - 1 / u) :=
          mul_le_mul_of_nonneg_right (by linarith) h2
      _ = (v - 1) / u := h3
      _ ≤ 1 - 1 / v := h4
  have hfac0 : 0 ≤ (1 - δ / (a - 1)) * (1 - 1 / u) := by
    apply mul_nonneg
    · rw [sub_nonneg, div_le_one (by linarith)]; exact hsmall
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hterm : gridTheta a b δ * (potential v - potential u) ≤ (v - 1) * q * P := by
    rw [hvq]
    calc gridTheta a b δ * (potential v - potential u)
        ≤ gridTheta a b δ * (exp (-Q u) * ((1 - 1 / u) * Δ)) :=
          mul_le_mul_of_nonneg_left hpot' hθ0
      _ = κ * exp (-Q u) * ((1 - δ / (a - 1)) * (1 - 1 / u)) * Δ := by rw [hθ]; ring
      _ ≤ (P * (1 - q)) * (1 - 1 / v) * Δ := by
          apply mul_le_mul_of_nonneg_right _ hΔ
          exact mul_le_mul hκP hfac hfac0 (mul_nonneg hP0 (by rw [h1q]; positivity))
      _ = (1 - 1 / v) * Δ * (1 - q) * P := by ring
  have : potential v - potential b = (potential v - potential u) + (potential u - potential b) := by
    ring
  rw [this, mul_add]
  linarith

/-- Revenue of the grid steps, by induction on the number of steps. -/
theorem grid_excess_ge {a b δ : ℝ} (hC : GridConstants a b δ) :
    ∀ (n : ℕ) (u acc P : ℝ), a ≤ u - n * δ → u ≤ b →
      gridTheta a b δ * (potential u - potential b) ≤ acc →
      exp (-(Rgap b / b)) * exp (-((1 + δ / a) * (Q u - Q b))) ≤ P →
      gridTheta a b δ * (potential (u - n * δ) - potential b) ≤
        acc + P * excess (gridTri (Rgap u) (downGrid u δ n)) := by
  intro n
  induction n with
  | zero =>
    intro u acc P _ _ hacc _
    simp only [CharP.cast_eq_zero, zero_mul, sub_zero, downGrid, gridTri, excess, mul_zero,
      add_zero]
    exact hacc
  | succ n ih =>
    intro u acc P hua hub hacc hP
    have hua' : a ≤ u - δ := by
      push_cast at hua; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), hC.pos]
    obtain ⟨hacc', hP'⟩ := grid_step hC hua' hub hacc hP rfl rfl
    have := ih (u - δ) _ _ (by push_cast at hua ⊢; linarith) (by linarith [hC.pos]) hacc' hP'
    simp only [downGrid, gridTri, excess]
    have e : u - δ - n * δ = u - ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    rw [e] at this
    linarith

/-- **Excess revenue of the grid instance.** -/
theorem gridInstance_excess_ge {a b δ : ℝ} (hC : GridConstants a b δ) {n : ℕ}
    (hn : b - n * δ = a) :
    gridTheta a b δ * (potential a - potential b) ≤ excess (gridInstance b δ n) := by
  have hb1 : 1 < b := lt_of_lt_of_le hC.one_lt_a hC.a_le_b
  have hRb := Rgap_pos hb1
  have hb0 : 0 < b := by linarith
  set q₀ := (Rgap b - 0) / (b + (Rgap b - 0))
  have h1q : 1 - q₀ = b / (b + Rgap b) := by simp only [q₀, sub_zero]; field_simp; ring
  have hq0 : 0 ≤ q₀ := by simp only [q₀, sub_zero]; positivity
  have hP : exp (-(Rgap b / b)) * exp (-((1 + δ / a) * (Q b - Q b))) ≤ 1 - q₀ := by
    rw [sub_self, mul_zero, neg_zero, exp_zero, mul_one, h1q]
    exact div_add_ge_exp hb0 hRb.le
  have hacc : gridTheta a b δ * (potential b - potential b) ≤ 0 := by simp
  have h := grid_excess_ge hC n b 0 (1 - q₀) (by rw [hn]) le_rfl hacc hP
  rw [hn, zero_add] at h
  simp only [gridInstance, gridTri, excess]
  have : 0 ≤ (b - 1) * q₀ := mul_nonneg (by linarith) hq0
  change gridTheta a b δ * (potential a - potential b) ≤ (b - 1) * q₀ + (1 - q₀) * _
  linarith

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
