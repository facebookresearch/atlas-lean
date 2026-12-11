/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mass growth of products of uniformly positive kernel operators -/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace ContinuousKernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private noncomputable def column (K : C(X × X, ℝ)) : C(X, C(X, ℝ)) :=
  (K.comp ⟨Prod.swap, continuous_swap⟩).curry

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem integrable_compact {E : Type*} [NormedAddCommGroup E] {v : X → E}
    (h : Continuous v) : Integrable v μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)

private noncomputable def integrateColumn (K : C(X × X, ℝ)) (u : C(X, ℝ)) : C(X, ℝ) :=
  ∫ y, u y • column K y ∂μ

private theorem integrateColumn_apply (K : C(X × X, ℝ)) (u : C(X, ℝ)) (x : X) :
    integrateColumn μ K u x = ∫ y, K (x, y) * u y ∂μ := by
  calc (∫ y, u y • column K y ∂μ) x = ∫ y, (u y • column K y) x ∂μ :=
         ContinuousMap.integral_apply (f := fun y => u y • column K y)
           (integrable_compact μ (u.continuous.smul (column K).continuous)) x
       _ = _ := integral_congr_ae (.of_forall fun y => mul_comm (u y) (K (x, y)))

/-- On a compact space with a finite measure for which opens are measurable, a continuous
real kernel defines the bounded linear map `u ↦ (x ↦ ∫ y, K (x,y) * u y ∂μ)` on `C(X, ℝ)`.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), equation (46),
https://doi.org/10.1007/s00285-014-0774-y; the finite-measure version is derived here. -/
noncomputable def integralOperator (K : C(X × X, ℝ)) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ y, u y • (K.comp ⟨Prod.swap, continuous_swap⟩).curry y ∂μ
      map_add' := fun u v => by
        ext x
        change integrateColumn μ K (u + v) x = integrateColumn μ K u x + integrateColumn μ K v x
        simp only [integrateColumn_apply, ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_compact μ ((K.curry x).continuous.mul u.continuous))
          (integrable_compact μ ((K.curry x).continuous.mul v.continuous))
      map_smul' := fun c u => by
        ext x
        change integrateColumn μ K (c • u) x = c * integrateColumn μ K u x
        simp only [integrateColumn_apply, ContinuousMap.smul_apply, smul_eq_mul]
        simpa only [mul_left_comm] using
          (integral_const_mul (μ := μ) c (fun y => K (x, y) * u y)) }
    (‖K‖ * μ.real univ) fun u => by
      change ‖integrateColumn μ K u‖ ≤ (‖K‖ * μ.real univ) * ‖u‖
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro x
      rw [integrateColumn_apply]
      calc
        _ ≤ (‖K‖ * ‖u‖) * μ.real univ := norm_integral_le_of_norm_le_const
          (.of_forall fun y => by
            rw [norm_mul]
            exact mul_le_mul (K.norm_coe_le_norm _) (u.norm_coe_le_norm _) (norm_nonneg _)
              (norm_nonneg _))
        _ = _ := by ring

/-- For a continuous real kernel on a compact space with a finite measure and measurable
opens, evaluation of its operator on a continuous `u` at `x` is the scalar kernel integral.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), equation (46),
https://doi.org/10.1007/s00285-014-0774-y. -/
theorem integralOperator_apply (K : C(X × X, ℝ)) (u : C(X, ℝ)) (x : X) :
    integralOperator μ K u x = ∫ y, K (x, y) * u y ∂μ := integrateColumn_apply μ K u x

/-- A continuous real kernel on a compact space with a finite measure and measurable opens,
pointwise between `a` and `b`, sends every nonnegative continuous `u` to a function between
`a * ∫ u` and `b * ∫ u` at each point.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), Appendix A.3 (H10)(d),
https://doi.org/10.1007/s00285-014-0774-y. -/
theorem integralOperator_bounds {K : C(X × X, ℝ)} {a b : ℝ}
    (hK : ∀ z, K z ∈ Icc a b) {u : C(X, ℝ)} (hu : 0 ≤ u) (x : X) :
    integralOperator μ K u x ∈ Icc (a * ∫ y, u y ∂μ) (b * ∫ y, u y ∂μ) := by
  rw [integralOperator_apply, ← integral_const_mul, ← integral_const_mul]
  have hi := integrable_compact μ ((K.curry x).continuous.mul u.continuous)
  exact ⟨integral_mono ((integrable_compact μ u.continuous).const_mul a) hi
    (fun y => mul_le_mul_of_nonneg_right (hK (x, y)).1 (hu y)),
    integral_mono hi ((integrable_compact μ u.continuous).const_mul b)
      (fun y => mul_le_mul_of_nonneg_right (hK (x, y)).2 (hu y))⟩

/-- For a sequence of bounded real linear endomorphisms, the product through `n` steps acts
with step zero first and step `n-1` last. The empty product is the identity.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), equation (45),
https://doi.org/10.1007/s00285-014-0774-y. -/
noncomputable def forwardProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → E →L[ℝ] E) : ℕ → E →L[ℝ] E
  | 0 => .id ℝ E
  | n + 1 => (T n).comp (forwardProduct T n)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem opNorm_le_image_one (P : C(X, ℝ) →L[ℝ] C(X, ℝ)) (hP : Monotone P) :
    ‖P‖ ≤ ‖P 1‖ := by
  apply P.opNorm_le_bound (norm_nonneg _)
  intro u
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hlo : (-‖u‖) • (1 : C(X, ℝ)) ≤ u := fun y => by simpa using u.neg_norm_le_apply y
  have hhi : u ≤ ‖u‖ • (1 : C(X, ℝ)) := fun y => by simpa using u.apply_le_norm y
  have h₁ := hP hlo x
  have h₂ := hP hhi x
  simp only [map_smul] at h₁ h₂
  change -‖u‖ * P 1 x ≤ P u x at h₁
  change P u x ≤ ‖u‖ * P 1 x at h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ((P 1).apply_le_norm x) (norm_nonneg u)]

private theorem const_root {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := c)).rpow tendsto_inv_atTop_nhds_zero_nat (Or.inl hc.ne')

/-- On a nonempty compact space with a finite measure of positive total mass and measurable
opens, let each bounded linear step on continuous real functions send nonnegative `v` to a
function pointwise between `a ∫ v` and `b ∫ v`, for fixed `0 < a ≤ b` (`b > 0` suffices as
an explicit hypothesis). If the nth roots of the ordered product norms tend to `r`, then for
any nonnegative initial function of positive integral, both the nth roots of the integrals
and those of the integrals divided by the initial integral tend to that same `r`.

Sources: Jacobsen, Jin and Lewis, J. Math. Biol. 70 (2015), Theorem 2 and Appendix A.4,
https://doi.org/10.1007/s00285-014-0774-y; the pathwise comparison is derived here. -/
theorem tendsto_integral_forwardProduct (hV : 0 < μ.real univ)
    (T : ℕ → C(X, ℝ) →L[ℝ] C(X, ℝ)) {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : ∀ n (v : C(X, ℝ)), 0 ≤ v → ∀ x, T n v x ∈ Icc (a * ∫ y, v y ∂μ) (b * ∫ y, v y ∂μ))
    (hr : Tendsto (fun n => ‖forwardProduct T n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 r))
    {u : C(X, ℝ)} (hu : 0 ≤ u) (hI : 0 < ∫ y, u y ∂μ) :
    let m := fun n => ∫ y, forwardProduct T n u y ∂μ
    Tendsto (fun n => m n ^ (n : ℝ)⁻¹) atTop (𝓝 r) ∧
      Tendsto (fun n => (m n / ∫ y, u y ∂μ) ^ (n : ℝ)⁻¹) atTop (𝓝 r) := by
  let P := forwardProduct T
  let V := μ.real univ
  let I := ∫ y, u y ∂μ
  let s := a * I / (b * V)
  have hs : 0 < s := div_pos (mul_pos ha hI) (mul_pos hb hV)
  have pos (n : ℕ) {v : C(X, ℝ)} (hv : 0 ≤ v) : 0 ≤ T n v := fun x =>
    (mul_nonneg ha.le (integral_nonneg fun y => hv y)).trans (hT n v hv x).1
  have mono (n : ℕ) : Monotone (T n) := fun v w h => by
    have h' := pos n (v := w - v) (fun y => sub_nonneg.mpr (h y))
    intro x
    have hx := h' x
    rw [map_sub] at hx
    exact sub_nonneg.mp hx
  have monP (n : ℕ) : Monotone (P n) := by
    induction n with
    | zero => exact monotone_id
    | succ n ih => exact (mono n).comp ih
  have onePos : (0 : C(X, ℝ)) ≤ 1 := fun _ => zero_le_one
  have pone (n : ℕ) : 0 ≤ P n 1 := by simpa using monP n onePos
  have pu (n : ℕ) : 0 ≤ P n u := by simpa using monP n hu
  have first (n : ℕ) : s • P (n + 1) 1 ≤ P (n + 1) u := by
    induction n with
    | zero =>
      intro x
      change s * T 0 1 x ≤ T 0 u x
      have hB : T 0 1 x ≤ b * V := by simpa [V] using (hT 0 1 onePos x).2
      calc s * T 0 1 x ≤ s * (b * V) := mul_le_mul_of_nonneg_left hB hs.le
           _ = a * I := div_mul_cancel₀ _ (mul_pos hb hV).ne'
           _ ≤ T 0 u x := (hT 0 u hu x).1
    | succ n ih =>
      change s • T (n + 1) (P (n + 1) 1) ≤ T (n + 1) (P (n + 1) u)
      rw [← map_smul]
      exact mono _ ih
  have lower (n : ℕ) (x : X) : (a / b) * ‖P (n + 1)‖ ≤ P (n + 1) 1 x := by
    let J := ∫ y, P n 1 y ∂μ
    have hn : ‖P (n + 1) 1‖ ≤ b * J := by
      apply (ContinuousMap.norm_le _ (mul_nonneg hb.le (integral_nonneg fun y => pone n y))).2
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P (n + 1) 1 y from pone (n + 1) y)]
      exact (hT n _ (pone n) y).2
    calc (a / b) * ‖P (n + 1)‖ ≤ (a / b) * (b * J) :=
           mul_le_mul_of_nonneg_left ((opNorm_le_image_one _ (monP _)).trans hn) (div_pos ha hb).le
         _ = a * J := by field_simp
         _ ≤ P (n + 1) 1 x := (hT n _ (pone n) x).1
  let m := fun n => ∫ y, P n u y ∂μ
  have hmn (n : ℕ) : 0 ≤ m n := integral_nonneg (fun y => pu n y)
  let c := V * (s * (a / b))
  let d := V * ‖u‖
  have hc : 0 < c := mul_pos hV (mul_pos hs (div_pos ha hb))
  have hu' : u ≠ 0 := by rintro rfl; simp at hI
  have hd : 0 < d := mul_pos hV (norm_pos_iff.mpr hu')
  have hlow (n : ℕ) : c * ‖P (n + 1)‖ ≤ m (n + 1) := by
    calc c * ‖P (n + 1)‖ = ∫ _ : X, s * ((a / b) * ‖P (n + 1)‖) ∂μ := by
           simp only [integral_const, smul_eq_mul, c, V]; ring
         _ ≤ _ := integral_mono (integrable_const _) (integrable_compact μ (P _ u).continuous)
           (fun x => (mul_le_mul_of_nonneg_left (lower n x) hs.le).trans (first n x))
  have hhigh (n : ℕ) : m n ≤ d * ‖P n‖ := by
    calc m n ≤ ∫ _ : X, ‖P n‖ * ‖u‖ ∂μ := integral_mono
           (integrable_compact μ (P n u).continuous) (integrable_const _)
           (fun y => ((P n u).apply_le_norm y).trans ((P n).le_opNorm u))
         _ = _ := by simp only [integral_const, smul_eq_mul, d, V]; ring
  have hm : Tendsto (fun n => m n ^ (n : ℝ)⁻¹) atTop (𝓝 r) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => c ^ (n : ℝ)⁻¹ *
      ‖P n‖ ^ (n : ℝ)⁻¹) (h := fun n : ℕ => d ^ (n : ℝ)⁻¹ * ‖P n‖ ^ (n : ℝ)⁻¹)
    · simpa using (const_root hc).mul hr
    · simpa using (const_root hd).mul hr
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [← Real.mul_rpow hc.le (norm_nonneg _)]
      exact Real.rpow_le_rpow (mul_nonneg hc.le (norm_nonneg _)) (hlow j) (by positivity)
    · exact .of_forall fun n => by
        rw [← Real.mul_rpow hd.le (norm_nonneg _)]
        exact Real.rpow_le_rpow (hmn n) (hhigh n) (by positivity)
  refine ⟨hm, ?_⟩
  change Tendsto (fun n => (m n / ∫ y, u y ∂μ) ^ (n : ℝ)⁻¹) atTop (𝓝 r)
  simp_rw [Real.div_rpow (hmn _) hI.le]
  simpa only [Pi.div_def, div_one] using hm.div (const_root hI) one_ne_zero

end ContinuousKernel
