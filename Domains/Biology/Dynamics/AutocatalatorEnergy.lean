/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.LiftedLotkaVolterraAutocatalator
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Volterra function on positive classes of the lifted autocatalator

For the Banaji–Boros–Hofbauer model, the interaction terms cancel in the
orbital derivative. The remaining signed square rules out nonconstant periodic
solutions away from equal rates, without assuming a global stability theorem.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.LiftedLotkaVolterraAutocatalator

open Set Real

variable {p : Params} {C : ℝ}

/-- The difference `z - y` is conserved along every lifted solution, for arbitrary rates. -/
theorem Params.class_invariant (p : Params) {γ : ℝ → ℝ × ℝ × ℝ}
    (h : IsIntegralCurve γ (fun _ => p.liftedField)) (t : ℝ) :
    (γ t).2.2 - (γ t).2.1 = (γ 0).2.2 - (γ 0).2.1 := by
  have hd (s : ℝ) : HasDerivAt (fun u => (γ u).2.2 - (γ u).2.1) 0 s := by
    have h₁ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      (h.isIntegralCurveAt s).hasDerivAt
    have hy := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h₁
    have hz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h₁
    exact (hz.fun_sub hy).congr_deriv (sub_self _)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- For positive rates and `d ≥ 1`, the strictly positive lifted equilibria are the ray
with direction `(1, κ₁ / κ₂, d κ₂ / κ₃)`. -/
theorem Params.positive_ray (hd : 1 ≤ p.d) (h₁ : 0 < p.κ₁) (h₂ : 0 < p.κ₂)
    (h₃ : 0 < p.κ₃) (q : ℝ × ℝ × ℝ) :
    ((0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2) ∧ p.liftedField q = 0) ↔
      ∃ t > 0, q = (t, (p.κ₁ / p.κ₂) * t, (p.d * p.κ₂ / p.κ₃) * t) := by
  rcases q with ⟨x, y, z⟩
  simp only [liftedField, Prod.mk.injEq, Prod.mk_eq_zero, and_self]
  constructor
  · rintro ⟨⟨hx, hy, _⟩, he, hf⟩
    have hy' := (mul_eq_zero.mp he).resolve_left hx.ne'
    have hz' := (mul_eq_zero.mp hf).resolve_left hy.ne'
    refine ⟨x, hx, rfl, ?_, ?_⟩
    · field_simp
      linarith
    · field_simp
      linarith
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    have hd' : 0 < (p.d : ℝ) := Nat.cast_pos.mpr hd
    refine ⟨⟨ht, by positivity, by positivity⟩, ?_, ?_⟩ <;> field_simp <;> ring

/-- The Volterra function of the lifted model separates into two logarithmic terms. -/
theorem Params.volterra_eq (p : Params) (C : ℝ) (q : ℝ × ℝ) :
    p.volterra C q = p.κ₂ * (q.1 - (p.equilibrium C).1 * log q.1) +
      p.κ₃ * C * (q.2 - (p.equilibrium C).2 * log q.2) := by
  unfold volterra MathlibExt.Biology.Dynamics.LotkaVolterra.firstIntegral
  ring

private theorem component_min {x e : ℝ} (hx : 0 < x) (he : 0 < e) :
    e - e * log e ≤ x - e * log x ∧ (x - e * log x = e - e * log e → x = e) := by
  by_cases h : x = e
  · simp [h]
  have hl := log_lt_sub_one_of_pos (div_pos hx he) (mt (div_eq_one_iff_eq he.ne').mp h)
  rw [log_div hx.ne' he.ne'] at hl
  have hm := mul_lt_mul_of_pos_left hl he
  rw [mul_sub e (x / e), mul_div_cancel₀ _ he.ne'] at hm
  exact ⟨by linarith, fun hh => by linarith⟩

private theorem component_convex {x y e a b : ℝ} (hx : 0 < x) (hy : 0 < y) (he : 0 < e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) - e * log (a * x + b * y) ≤
      a * (x - e * log x) + b * (y - e * log y) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) ha hb hab
  simp only [smul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_left h he.le]

/-- For positive rates, class constant and discriminant, the Volterra function is
convex on the physical class and is minimized uniquely at its positive equilibrium. -/
theorem Params.volterra_minimum (h₁ : 0 < p.κ₁) (h₂ : 0 < p.κ₂) (h₃ : 0 < p.κ₃)
    (hc : 0 < C) (hd : 0 < p.delta) :
    ConvexOn ℝ (positiveClass C) (p.volterra C) ∧
      ∀ q ∈ positiveClass C,
        p.volterra C (p.equilibrium C) ≤ p.volterra C q ∧
          (p.volterra C q = p.volterra C (p.equilibrium C) ↔ q = p.equilibrium C) := by
  have he : 0 < (p.equilibrium C).1 := div_pos h₁ h₂
  have hf : 0 < (p.equilibrium C).2 := div_pos hd (by positivity)
  have hs : positiveClass C = Ioi 0 ×ˢ Ioi 0 := by
    ext q
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, add_pos h.1 (mul_pos hc h.2)⟩⟩
  rw [hs]
  constructor
  · refine ⟨(convex_Ioi _).prod (convex_Ioi _), ?_⟩
    intro x hx y hy a b ha hb hab
    have h := mul_le_mul_of_nonneg_left (component_convex hx.1 hy.1 he ha hb hab) h₂.le
    have k := mul_le_mul_of_nonneg_left (component_convex hx.2 hy.2 hf ha hb hab) (mul_pos h₃ hc).le
    simp only [volterra_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith
  · intro q hq
    obtain ⟨ha, ha'⟩ := component_min hq.1 he
    obtain ⟨hb, hb'⟩ := component_min hq.2 hf
    have h := mul_le_mul_of_nonneg_left ha h₂.le
    have k := mul_le_mul_of_nonneg_left hb (mul_pos h₃ hc).le
    rw [volterra_eq, volterra_eq]
    refine ⟨add_le_add h k, ?_, fun hq => by rw [hq]⟩
    intro heq
    exact Prod.ext (ha' (mul_left_cancel₀ h₂.ne' (by linarith)))
      (hb' (mul_left_cancel₀ (mul_pos h₃ hc).ne' (by linarith)))

/-- Along a solution in the physical class, the orbital derivative is a signed
square. Only nonzero `κ₂`, `κ₃` and `C` are needed for the equilibrium formulas. -/
theorem Params.volterra_derivative (h₂ : p.κ₂ ≠ 0) (h₃ : p.κ₃ ≠ 0) (hc : C ≠ 0)
    {γ : ℝ → ℝ × ℝ} {t : ℝ} (h : IsIntegralCurveAt γ (fun _ => p.field C) t)
    (hq : γ t ∈ positiveClass C) :
    HasDerivAt (fun s => p.volterra C (γ s))
      (p.κ₂ * (p.κ₂ - p.κ₃) * ((γ t).1 - (p.equilibrium C).1) ^ 2) t := by
  have hv : HasDerivAt (fun s => (γ s).1) (p.field C (γ t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
  have hw : HasDerivAt (fun s => (γ s).2) (p.field C (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
  have hx := hq.1.ne'
  have hy := hq.2.1.ne'
  simp_rw [volterra_eq]
  refine (((hv.fun_sub ((hv.log hx).const_mul (p.equilibrium C).1)).const_mul p.κ₂).fun_add
    ((hw.fun_sub ((hw.log hy).const_mul (p.equilibrium C).2)).const_mul (p.κ₃ * C))).congr_deriv ?_
  simp only [field, equilibrium, delta]
  field_simp
  ring

-- Repeat an arbitrary starting point far enough forward to bound a second point.
private theorem periodic_constant {f : ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (hp : Function.Periodic f T) (hm : Monotone f ∨ Antitone f) (a b : ℝ) : f a = f b := by
  have step (x y : ℝ) : ∃ z, y ≤ z ∧ f z = f x := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / T)
    exact ⟨x + n * T, by linarith [(div_lt_iff₀ ht).mp hn], hp.nat_mul n x⟩
  obtain ⟨u, hu, he⟩ := step a b
  obtain ⟨v, hv, hf⟩ := step b a
  rcases hm with h | h
  · exact le_antisymm ((h hv).trans_eq hf) ((h hu).trans_eq he)
  · exact le_antisymm (he.symm.trans_le (h hu)) (hf.symm.trans_le (h hv))

/-- In a nonzero class, a nonconstant periodic solution staying in the physical
domain forces the second and third rates to agree, provided both are positive.
No sign assumption on the discriminant is needed. -/
theorem Params.periodic_rates (h₂ : 0 < p.κ₂) (h₃ : 0 < p.κ₃) (hc : C ≠ 0)
    {γ : ℝ → ℝ × ℝ} (h : IsIntegralCurve γ (fun _ => p.field C))
    (hq : ∀ t, γ t ∈ positiveClass C) {T : ℝ} (ht : 0 < T) (hp : Function.Periodic γ T)
    (hn : ∃ t, γ t ≠ γ 0) : p.κ₂ = p.κ₃ := by
  by_contra hne
  let E := fun s => p.volterra C (γ s)
  let D := fun s => p.κ₂ * (p.κ₂ - p.κ₃) * ((γ s).1 - (p.equilibrium C).1) ^ 2
  have hd (t : ℝ) : HasDerivAt E (D t) t :=
    volterra_derivative h₂.ne' h₃.ne' hc (h.isIntegralCurveAt t) (hq t)
  have hm : Monotone E ∨ Antitone E := by
    rcases le_total p.κ₃ p.κ₂ with hle | hle
    · exact Or.inl (monotone_of_hasDerivAt_nonneg hd fun _ =>
        mul_nonneg (mul_nonneg h₂.le (sub_nonneg.mpr hle)) (sq_nonneg _))
    · exact Or.inr (antitone_of_hasDerivAt_nonpos hd fun _ =>
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h₂.le
          (sub_nonpos.mpr hle)) (sq_nonneg _))
  have he : E = fun _ => E 0 := funext fun t =>
    periodic_constant ht (fun s => congrArg (p.volterra C) (hp s)) hm t 0
  have hv (t : ℝ) : (γ t).1 = p.κ₁ / p.κ₂ := by
    have hz : D t = 0 := (hd t).unique (by rw [he]; exact hasDerivAt_const _ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero h₂.ne' (sub_ne_zero.mpr hne))))
  have hw (t : ℝ) : HasDerivAt (fun s => (γ s).2) 0 t := by
    have hd' : HasDerivAt (fun s => (γ s).2) (p.field C (γ t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (h.isIntegralCurveAt t).hasDerivAt
    exact hd'.congr_deriv (by simp [field, hv t, mul_div_cancel₀ _ h₂.ne'])
  obtain ⟨t, hne'⟩ := hn
  exact hne' (Prod.ext ((hv t).trans (hv 0).symm) (is_const_of_deriv_eq_zero
    (fun s => (hw s).differentiableAt) (fun s => (hw s).deriv) t 0))

end Domains.Biology.Dynamics.LiftedLotkaVolterraAutocatalator
