/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lane–Emden equation of a polytropic star

For positive polytropic parameters and a positive profile that is `C¹` on `[0, ξ₁)`
and `C²` on `(0, ξ₁)`, hydrostatic equilibrium with the central density conditions is
equivalent to the Lane–Emden equation with its central conditions. The proof uses the
pressure scaling law and integrates the continuous weighted within-derivative flux to
obtain the mass formula.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), Section 4.1, Eqs. (4.1)–(4.7) and (4.12); MIT OpenCourseWare 8.284 *Modern Astrophysics*
(2006), sessions 9 and 11.

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf
-/

open MeasureTheory Set Real

namespace MathlibExt.Physics

private lemma pressure_value {n K ρc t : ℝ} (hn : 0 < n) (hρc : 0 < ρc)
    (ht : 0 < t) :
    K * (ρc * t ^ n) ^ (1 + 1 / n) = K * ρc ^ (1 + 1 / n) * t ^ (n + 1) := by
  rw [mul_rpow hρc.le (rpow_pos_of_pos ht n).le, ← rpow_mul ht.le]
  have he : n * (1 + 1 / n) = n + 1 := by field_simp
  rw [he]
  ring

private lemma initial_conditions {n ρc α b : ℝ} (hn : 0 < n) (hρc : 0 < ρc)
    (hα : 0 < α) (hb : 0 < b) (θ : ℝ → ℝ) (hpos : 0 < θ 0)
    (hθ : ContDiffOn ℝ 1 θ (Ico 0 b)) :
    ((ρc * θ (0 / α) ^ n = ρc) ∧
      derivWithin (fun r => ρc * θ (r / α) ^ n) (Ici 0) 0 = 0) ↔
      θ 0 = 1 ∧ derivWithin θ (Ici 0) 0 = 0 := by
  have hd : HasDerivWithinAt θ (derivWithin θ (Ico 0 b) 0) (Ici 0) 0 :=
    (hθ.differentiableOn (by norm_num) 0 ⟨le_rfl, hb⟩).hasDerivWithinAt
    |>.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hb)
  have he := hd.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [← he] at hd
  have hd' : HasDerivWithinAt θ (derivWithin θ (Ici 0) 0) (Ici 0) (0 / α) := by
    simpa only [zero_div] using hd
  have hs : HasDerivWithinAt (fun r : ℝ => r / α) (1 / α) (Ici 0) 0 :=
    ((hasDerivAt_id 0).div_const α).hasDerivWithinAt
  have hcomp := hd'.comp 0 hs (fun r hr => div_nonneg hr hα.le)
  simp only [Function.comp_def] at hcomp
  have hρ :=
    (hcomp.rpow_const (p := n) (Or.inl (by simpa only [zero_div] using hpos.ne'))).const_mul ρc
  have hder := hρ.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hc : ρc * (1 / α * n * θ 0 ^ (n - 1)) ≠ 0 :=
    mul_ne_zero hρc.ne' (mul_ne_zero (mul_ne_zero (one_div_ne_zero hα.ne') hn.ne')
      (rpow_pos_of_pos hpos _).ne')
  have hvalue : ρc * θ (0 / α) ^ n = ρc ↔ θ 0 = 1 := by
    constructor
    · intro h
      apply (rpow_left_inj hpos.le (by norm_num) hn.ne').mp
      apply mul_left_cancel₀ hρc.ne'
      simpa only [zero_div, one_rpow, mul_one] using h
    · intro h
      simp only [zero_div, h, one_rpow, mul_one]
  rw [hvalue, hder, zero_div]
  have hfactor : ρc * (derivWithin θ (Ici 0) 0 * (1 / α) * n * θ 0 ^ (n - 1)) =
      (ρc * (1 / α * n * θ 0 ^ (n - 1))) * derivWithin θ (Ici 0) 0 := by ring
  rw [hfactor, mul_eq_zero]
  simp only [hc, false_or]

private lemma theta_hasDerivAt {b : ℝ} (θ : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θ (Ico 0 b)) {x : ℝ} (hx : x ∈ Ioo 0 b) :
    HasDerivAt θ (deriv θ x) x := by
  exact ((hθ.differentiableOn (by norm_num) x ⟨hx.1.le, hx.2⟩).differentiableAt
    (Ico_mem_nhds_iff.mpr hx)).hasDerivAt

private lemma flux_hasDerivAt {b : ℝ} (θ : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 2 θ (Ioo 0 b)) {x : ℝ} (hx : x ∈ Ioo 0 b) :
    HasDerivAt (fun s => s ^ 2 * derivWithin θ (Ico 0 b) s)
      (deriv (fun s => s ^ 2 * deriv θ s) x) x := by
  have hd : DifferentiableAt ℝ (fun s => s ^ 2 * deriv θ s) x :=
    ((hasDerivAt_id x).pow 2).differentiableAt.mul
      (((hθ.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn
        (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx))
  apply hd.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [derivWithin_of_mem_nhds (Ico_mem_nhds_iff.mpr hy)]

private lemma flux_continuousOn {b : ℝ} (θ : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θ (Ico 0 b)) :
    ContinuousOn (fun s => s ^ 2 * derivWithin θ (Ico 0 b) s) (Ico 0 b) := by
  exact (continuousOn_id.pow 2).mul
    (hθ.continuousOn_derivWithin (uniqueDiffOn_Ico 0 b) (by norm_num))

private lemma weighted_continuousOn {n b : ℝ} (θ : ℝ → ℝ)
    (hpos : ∀ x ∈ Ico 0 b, 0 < θ x) (hθ : ContDiffOn ℝ 1 θ (Ico 0 b)) :
    ContinuousOn (fun x => x ^ 2 * θ x ^ n) (Ico 0 b) := by
  exact (continuousOn_id.pow 2).mul
    (hθ.continuousOn.rpow_const fun x hx => Or.inl (hpos x hx).ne')

private lemma weighted_integral_hasDerivAt {n b : ℝ} (θ : ℝ → ℝ)
    (hpos : ∀ x ∈ Ico 0 b, 0 < θ x) (hθ : ContDiffOn ℝ 1 θ (Ico 0 b))
    {x : ℝ} (hx : x ∈ Ioo 0 b) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, s ^ 2 * θ s ^ n) (x ^ 2 * θ x ^ n) x := by
  have hc := weighted_continuousOn θ hpos hθ (n := n)
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact hc.mono (fun y hy => ⟨hy.1, hy.2.trans_lt hx.2⟩)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hc.mono Ioo_subset_Ico_self) x hx
  · exact (hc x ⟨hx.1.le, hx.2⟩).continuousAt (Ico_mem_nhds_iff.mpr hx)

private lemma scaled_mass {n ρc α x : ℝ} (hα : α ≠ 0) (θ : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..α * x, 4 * π * s ^ 2 * (ρc * θ (s / α) ^ n)) =
      (4 * π * α ^ 3 * ρc) * ∫ s in (0 : ℝ)..x, s ^ 2 * θ s ^ n := by
  have hs := intervalIntegral.smul_integral_comp_mul_left
    (fun s : ℝ => 4 * π * s ^ 2 * (ρc * θ (s / α) ^ n)) α (a := 0) (b := x)
  simp only [mul_zero, smul_eq_mul, mul_div_cancel_left₀ _ hα] at hs
  rw [← hs]
  have he : (fun s : ℝ => 4 * π * (α * s) ^ 2 * (ρc * θ s ^ n)) =
      (fun s : ℝ => (4 * π * α ^ 2 * ρc) * (s ^ 2 * θ s ^ n)) := by
    funext s
    ring
  rw [he, intervalIntegral.integral_const_mul]
  ring

private lemma lane_iff_integral {n b : ℝ} (θ : ℝ → ℝ)
    (hpos : ∀ x ∈ Ico 0 b, 0 < θ x) (hθ1 : ContDiffOn ℝ 1 θ (Ico 0 b))
    (hθ2 : ContDiffOn ℝ 2 θ (Ioo 0 b)) :
    (∀ x ∈ Ioo 0 b, 1 / x ^ 2 * deriv (fun s => s ^ 2 * deriv θ s) x = -θ x ^ n) ↔
      ∀ x ∈ Ioo 0 b, (∫ s in (0 : ℝ)..x, s ^ 2 * θ s ^ n) = -x ^ 2 * deriv θ x := by
  constructor
  · intro h x hx
    have hsub : Icc 0 x ⊆ Ico 0 b := fun y hy => ⟨hy.1, hy.2.trans_lt hx.2⟩
    have hc := weighted_continuousOn θ hpos hθ1 (n := n)
    have hi : IntervalIntegrable (fun s => s ^ 2 * θ s ^ n) volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1.le]
      exact hc.mono hsub
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
      ((flux_continuousOn θ hθ1).neg.mono hsub) (f' := fun s => s ^ 2 * θ s ^ n)
      (fun y hy => ?_) hi
    · change (∫ s in (0 : ℝ)..x, s ^ 2 * θ s ^ n) =
        -(x ^ 2 * derivWithin θ (Ico 0 b) x) - -(0 ^ 2 * derivWithin θ (Ico 0 b) 0) at he
      simpa only [derivWithin_of_mem_nhds (Ico_mem_nhds_iff.mpr hx), zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, neg_zero, sub_zero, neg_mul] using he
    · have hyb : y ∈ Ioo 0 b := ⟨hy.1, hy.2.trans hx.2⟩
      apply (flux_hasDerivAt θ hθ2 hyb).neg.congr_deriv
      have hh := h y hyb
      field_simp [hy.1.ne'] at hh
      nlinarith
  · intro h x hx
    have hd := weighted_integral_hasDerivAt θ hpos hθ1 hx (n := n)
    have he : (fun y => ∫ s in (0 : ℝ)..y, s ^ 2 * θ s ^ n) =ᶠ[nhds x]
        (fun y => -(y ^ 2 * derivWithin θ (Ico 0 b) y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [derivWithin_of_mem_nhds (Ico_mem_nhds_iff.mpr hy)]
      simpa only [neg_mul] using h y hy
    have hh := he.deriv_eq
    have hneg : HasDerivAt (fun y => -(y ^ 2 * derivWithin θ (Ico 0 b) y))
        (-deriv (fun s => s ^ 2 * deriv θ s) x) x := (flux_hasDerivAt θ hθ2 hx).neg
    rw [hd.deriv, hneg.deriv] at hh
    field_simp [hx.1.ne']
    nlinarith

private lemma pressure_hasDerivAt {n K G ρc α b r : ℝ} (hn : 0 < n) (hρc : 0 < ρc)
    (hα : 0 < α) (hscale : (n + 1) * K * ρc ^ (1 / n - 1) = 4 * π * G * α ^ 2)
    (θ : ℝ → ℝ) (hpos : ∀ x ∈ Ico 0 b, 0 < θ x)
    (hθ : ContDiffOn ℝ 1 θ (Ico 0 b)) (hr : r / α ∈ Ioo 0 b) :
    HasDerivAt (fun r => K * (ρc * θ (r / α) ^ n) ^ (1 + 1 / n))
      (4 * π * G * α * ρc ^ 2 * θ (r / α) ^ n * deriv θ (r / α)) r := by
  have ht := (theta_hasDerivAt θ hθ hr).comp r ((hasDerivAt_id r).div_const α)
  have hp := (ht.rpow_const (p := n + 1) (Or.inl (hpos _ ⟨hr.1.le, hr.2⟩).ne')).const_mul
    (K * ρc ^ (1 + 1 / n))
  have hc : (n + 1) * K * ρc ^ (1 + 1 / n) = 4 * π * G * α ^ 2 * ρc ^ 2 := by
    rw [show 1 + 1 / n = (1 / n - 1) + 2 by ring, rpow_add hρc, rpow_two]
    calc
      (n + 1) * K * (ρc ^ (1 / n - 1) * ρc ^ 2) =
          ((n + 1) * K * ρc ^ (1 / n - 1)) * ρc ^ 2 := by ring
      _ = _ := by rw [hscale]
  have hd : K * ρc ^ (1 + 1 / n) *
      (deriv θ (r / α) * (1 / α) * (n + 1) * θ (r / α) ^ (n + 1 - 1)) =
      4 * π * G * α * ρc ^ 2 * θ (r / α) ^ n * deriv θ (r / α) := by
    rw [show n + 1 - 1 = n by ring]
    calc
      _ = ((n + 1) * K * ρc ^ (1 + 1 / n)) / α *
          θ (r / α) ^ n * deriv θ (r / α) := by ring
      _ = _ := by rw [hc]; field_simp
  apply (hp.congr_deriv hd).congr_of_eventuallyEq
  filter_upwards [(((hasDerivAt_id r).div_const α).continuousAt).eventually
    (Ico_mem_nhds_iff.mpr hr)] with y hy
  exact pressure_value hn hρc (hpos _ hy)

/-- Let `n > 0`, `K > 0`, `G > 0` and `ρc > 0` (real numbers), and define the length scale
`α = √((n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G))` (real power). Let `ξ₁ > 0` and let
`θ : ℝ → ℝ` be positive on `[0, ξ₁)`, continuously differentiable on `[0, ξ₁)` (one-sided at `0`)
and twice continuously differentiable on `(0, ξ₁)`. Put `ρ r = ρc * θ (r / α) ^ n`,
`P r = K * ρ r ^ (1 + 1 / n)` and `m r = ∫ s in 0..r, 4 * π * s ^ 2 * ρ s`. Then `P` and `ρ` satisfy
hydrostatic equilibrium `dP/dr = -G * m r * ρ r / r ^ 2` on `(0, α * ξ₁)` with `ρ 0 = ρc` and
`ρ' 0 = 0` (derivative on `[0, ∞)`) if and only if `θ` solves the Lane–Emden equation
`(1 / ξ ^ 2) * d/dξ (ξ ^ 2 * θ' ξ) = -θ ξ ^ n` on `(0, ξ₁)` with `θ 0 = 1` and `θ' 0 = 0`
(derivative on `[0, ∞)`). In that case `m (α * ξ) = -4 * π * α ^ 3 * ρc * ξ ^ 2 * θ' ξ` for
`ξ ∈ (0, ξ₁)`.

The equation of state is mechanical only: it ties pressure to density without reference to
temperature. The density `ρ` and the mass `m` depend on `K`, `ρc` and `G` only through `α` and
`ρc`, so one solution `θ` describes every polytrope of index `n`; the pressure also carries the
scale `K * ρc ^ (1 + 1 / n)`.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), Section 4.1, Eqs. (4.1)–(4.7) and (4.12); MIT OpenCourseWare 8.284 *Modern Astrophysics*
(2006), sessions 9 and 11.

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf -/
public theorem laneEmden_equation {n K G ρc ξ₁ : ℝ} (hn : 0 < n) (hK : 0 < K) (hG : 0 < G)
    (hρc : 0 < ρc) (hξ₁ : 0 < ξ₁) (θ : ℝ → ℝ) (hθpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ)
    (hθ1 : ContDiffOn ℝ 1 θ (Ico 0 ξ₁)) (hθ2 : ContDiffOn ℝ 2 θ (Ioo 0 ξ₁)) :
    let α : ℝ := √((n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G))
    let ρ : ℝ → ℝ := fun r => ρc * θ (r / α) ^ n
    let P : ℝ → ℝ := fun r => K * ρ r ^ (1 + 1 / n)
    let m : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s
    ((∀ r ∈ Ioo 0 (α * ξ₁), deriv P r = -G * m r * ρ r / r ^ 2) ∧ ρ 0 = ρc ∧
        derivWithin ρ (Ici 0) 0 = 0 ↔
      (∀ ξ ∈ Ioo 0 ξ₁, 1 / ξ ^ 2 * deriv (fun s => s ^ 2 * deriv θ s) ξ = -θ ξ ^ n) ∧
        θ 0 = 1 ∧ derivWithin θ (Ici 0) 0 = 0) ∧
    (((∀ ξ ∈ Ioo 0 ξ₁, 1 / ξ ^ 2 * deriv (fun s => s ^ 2 * deriv θ s) ξ = -θ ξ ^ n) ∧
        θ 0 = 1 ∧ derivWithin θ (Ici 0) 0 = 0) →
      ∀ ξ ∈ Ioo 0 ξ₁, m (α * ξ) = -4 * π * α ^ 3 * ρc * ξ ^ 2 * deriv θ ξ)
    := by
  let α : ℝ := √((n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G))
  let ρ : ℝ → ℝ := fun r => ρc * θ (r / α) ^ n
  let P : ℝ → ℝ := fun r => K * ρ r ^ (1 + 1 / n)
  let m : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s
  let A : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, s ^ 2 * θ s ^ n
  change ((∀ r ∈ Ioo 0 (α * ξ₁), deriv P r = -G * m r * ρ r / r ^ 2) ∧
      ρ 0 = ρc ∧ derivWithin ρ (Ici 0) 0 = 0 ↔
    (∀ ξ ∈ Ioo 0 ξ₁, 1 / ξ ^ 2 * deriv (fun s => s ^ 2 * deriv θ s) ξ = -θ ξ ^ n) ∧
      θ 0 = 1 ∧ derivWithin θ (Ici 0) 0 = 0) ∧
    (((∀ ξ ∈ Ioo 0 ξ₁, 1 / ξ ^ 2 * deriv (fun s => s ^ 2 * deriv θ s) ξ = -θ ξ ^ n) ∧
      θ 0 = 1 ∧ derivWithin θ (Ici 0) 0 = 0) →
      ∀ ξ ∈ Ioo 0 ξ₁, m (α * ξ) = -4 * π * α ^ 3 * ρc * ξ ^ 2 * deriv θ ξ)
  have hq : 0 < (n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G) := by positivity
  have hα : 0 < α := sqrt_pos.mpr hq
  have hscale : (n + 1) * K * ρc ^ (1 / n - 1) = 4 * π * G * α ^ 2 := by
    dsimp only [α]
    rw [sq_sqrt hq.le]
    field_simp
  have hmul : ∀ x ∈ Ioo 0 ξ₁, α * x ∈ Ioo 0 (α * ξ₁) := by
    intro x hx
    exact ⟨mul_pos hα hx.1, mul_lt_mul_of_pos_left hx.2 hα⟩
  have hdiv : ∀ r ∈ Ioo 0 (α * ξ₁), r / α ∈ Ioo 0 ξ₁ := by
    intro r hr
    exact ⟨div_pos hr.1 hα, (div_lt_iff₀ hα).mpr (by simpa only [mul_comm] using hr.2)⟩
  have hm : ∀ x : ℝ, m (α * x) = (4 * π * α ^ 3 * ρc) * A x := by
    intro x
    exact scaled_mass hα.ne' θ
  have hp : ∀ r ∈ Ioo 0 (α * ξ₁), deriv P r =
      4 * π * G * α * ρc ^ 2 * θ (r / α) ^ n * deriv θ (r / α) := by
    intro r hr
    exact (pressure_hasDerivAt hn hρc hα hscale θ hθpos hθ1 (hdiv r hr)).deriv
  have hpoint : ∀ x ∈ Ioo 0 ξ₁,
      deriv P (α * x) = -G * m (α * x) * ρ (α * x) / (α * x) ^ 2 ↔
      A x = -x ^ 2 * deriv θ x := by
    intro x hx
    rw [hp _ (hmul x hx), hm]
    dsimp only [ρ]
    simp only [mul_div_cancel_left₀ _ hα.ne']
    have hT : 0 < θ x ^ n := rpow_pos_of_pos (hθpos x ⟨hx.1.le, hx.2⟩) n
    have hD : (4 * π * G * α ^ 3 * ρc ^ 2 * θ x ^ n) ≠ 0 := by positivity
    constructor
    · intro h
      have hh := (eq_div_iff (pow_ne_zero 2 (mul_ne_zero hα.ne' hx.1.ne'))).mp h
      have he : (4 * π * G * α ^ 3 * ρc ^ 2 * θ x ^ n) *
          (x ^ 2 * deriv θ x + A x) = 0 := by
        calc
          _ = (4 * π * G * α * ρc ^ 2 * θ x ^ n * deriv θ x) * (α * x) ^ 2 +
              G * ((4 * π * α ^ 3 * ρc) * A x) * (ρc * θ x ^ n) := by ring
          _ = 0 := by rw [hh]; ring
      have hz := (mul_eq_zero.mp he).resolve_left hD
      linarith
    · intro h
      rw [h]
      field_simp [hα.ne', hx.1.ne']
  have hhydro : (∀ r ∈ Ioo 0 (α * ξ₁), deriv P r = -G * m r * ρ r / r ^ 2) ↔
      ∀ x ∈ Ioo 0 ξ₁, A x = -x ^ 2 * deriv θ x := by
    constructor
    · intro h x hx
      exact (hpoint x hx).mp (h _ (hmul x hx))
    · intro h r hr
      have he := (hpoint (r / α) (hdiv r hr)).mpr (h _ (hdiv r hr))
      simpa only [mul_div_cancel₀ _ hα.ne'] using he
  have hinit : (ρ 0 = ρc ∧ derivWithin ρ (Ici 0) 0 = 0) ↔
      θ 0 = 1 ∧ derivWithin θ (Ici 0) 0 = 0 :=
    initial_conditions hn hρc hα hξ₁ θ (hθpos 0 ⟨le_rfl, hξ₁⟩) hθ1
  have hlane := lane_iff_integral θ hθpos hθ1 hθ2 (n := n)
  constructor
  · exact (hhydro.trans hlane.symm).and hinit
  · intro h x hx
    have he : A x = -x ^ 2 * deriv θ x := hlane.mp h.1 x hx
    rw [hm, he]
    ring

end MathlibExt.Physics
