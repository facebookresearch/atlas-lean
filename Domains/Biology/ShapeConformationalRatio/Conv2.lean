/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Conv

/-! # Semigroup recursion for the exponential convolutions -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Conv

open Domains.Biology.ShapeConformationalRatio.GevCore

variable {lam : ℝ} {k : ℝ → ℝ} {C : ℝ}

theorem integral_Ioi_comp_add (F : ℝ → ℝ) (τ : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), F (x + τ) = ∫ x in Set.Ioi τ, F x := by
  have h := (measurePreserving_add_right volume τ).setIntegral_preimage_emb
    (MeasurableEquiv.addRight τ).measurableEmbedding F (Set.Ioi τ)
  simpa using h

theorem cv0_split (hlam : 0 < lam) (hk : Measurable k) (hC : ∀ x, |k x| ≤ C) {a τ : ℝ}
    (hτ0 : 0 ≤ τ) :
    cv0 lam k (a + τ) = (∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * k (a + τ - s)) +
      Real.exp (-(lam * τ)) * cv0 lam k a := by
  have i1 := integrableOn_w_mul (integrable_cv0 hlam hk hC (a + τ))
  unfold cv0
  rw [integral_w_mul, integral_w_mul]
  set F : ℝ → ℝ := fun s => lam * Real.exp (-(lam * s)) * k (a + τ - s) with hF
  have hu : Set.Ioc 0 τ ∪ Set.Ioi τ = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hτ0
  have hI1 : IntegrableOn F (Set.Ioc 0 τ) := i1.mono_set (fun x hx => hx.1)
  have hI2 : IntegrableOn F (Set.Ioi τ) := i1.mono_set (fun x hx => lt_of_le_of_lt hτ0 hx)
  have e1 : ∫ s in Set.Ioi (0 : ℝ), F s = (∫ s in Set.Ioc 0 τ, F s) + ∫ s in Set.Ioi τ, F s := by
    have := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2
    rw [hu] at this
    exact this
  have e2 : ∫ s in Set.Ioi τ, F s =
      Real.exp (-(lam * τ)) * ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * k (a - s) := by
    rw [← integral_Ioi_comp_add F τ, ← integral_const_mul]
    congr 1; funext x
    simp only [hF]
    have : a + τ - (x + τ) = a - x := by ring
    rw [this, show -(lam * (x + τ)) = -(lam * x) + -(lam * τ) by ring, Real.exp_add]
    ring
  rw [e1, e2, intervalIntegral.integral_of_le hτ0]


theorem cv1_split (hlam : 0 < lam) (hk : Measurable k) (hC : ∀ x, |k x| ≤ C) {a τ : ℝ}
    (hτ0 : 0 ≤ τ) :
    cv1 lam k (a + τ) =
      (∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * (s * k (a + τ - s))) +
      Real.exp (-(lam * τ)) * (cv1 lam k a + τ * cv0 lam k a) := by
  have i1 := integrableOn_w_mul (integrable_cv1 hlam hk hC (a + τ))
  have ia1 := integrableOn_w_mul (integrable_cv1 hlam hk hC a)
  have ia0 := integrableOn_w_mul (integrable_cv0 hlam hk hC a)
  have hcv1 : cv1 lam k a = ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * (s * k (a - s))
      := by
    unfold cv1; rw [integral_w_mul]
  have hcv0 : cv0 lam k a = ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * k (a - s) := by
    unfold cv0; rw [integral_w_mul]
  have hb : cv1 lam k (a + τ) = ∫ s in Set.Ioi (0 : ℝ),
      lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) := by
    unfold cv1; rw [integral_w_mul]
  rw [hb]
  set F : ℝ → ℝ := fun s => lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) with hF
  have hu : Set.Ioc 0 τ ∪ Set.Ioi τ = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hτ0
  have hI1 : IntegrableOn F (Set.Ioc 0 τ) := i1.mono_set (fun x hx => hx.1)
  have hI2 : IntegrableOn F (Set.Ioi τ) := i1.mono_set (fun x hx => lt_of_le_of_lt hτ0 hx)
  have e1 : ∫ s in Set.Ioi (0 : ℝ), F s = (∫ s in Set.Ioc 0 τ, F s) + ∫ s in Set.Ioi τ, F s := by
    have := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2
    rw [hu] at this
    exact this
  have e2 : ∫ s in Set.Ioi τ, F s = Real.exp (-(lam * τ)) *
      ((∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * (s * k (a - s))) +
        τ * ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * k (a - s)) := by
    have hsum : (∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * (s * k (a - s))) +
        τ * ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * k (a - s) =
        ∫ s in Set.Ioi (0 : ℝ), (lam * Real.exp (-(lam * s)) * (s * k (a - s)) +
          τ * (lam * Real.exp (-(lam * s)) * k (a - s))) := by
      rw [integral_add ia1 (ia0.const_mul τ), integral_const_mul]
    rw [hsum, ← integral_Ioi_comp_add F τ, ← integral_const_mul]
    congr 1; funext x
    simp only [hF]
    have : a + τ - (x + τ) = a - x := by ring
    rw [this, show -(lam * (x + τ)) = -(lam * x) + -(lam * τ) by ring, Real.exp_add]
    ring
  rw [e1, e2, intervalIntegral.integral_of_le hτ0, hcv1, hcv0]


theorem integral_exp_panel (_hlam : 0 < lam) (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) = 1 - Real.exp (-(lam * τ)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
    (f := fun s => -Real.exp (-(lam * s))) (f' := fun s => lam * Real.exp (-(lam * s)))
    (fun s _ => by
      have := ((hasDerivAt_id' s).const_mul lam).neg.exp.neg
      exact this.congr_deriv (by simp; ring))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [h]; simp; ring

theorem integral_exp_mul_panel (hlam : 0 < lam) (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * s =
      (1 - Real.exp (-(lam * τ)) * (1 + lam * τ)) / lam := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
    (f := fun s => -(s * Real.exp (-(lam * s))) - Real.exp (-(lam * s)) / lam)
    (f' := fun s => lam * Real.exp (-(lam * s)) * s)
    (fun s _ => by
      have h1 := ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_mul lam).neg.exp).neg
      have h2 := (((hasDerivAt_id' s).const_mul lam).neg.exp.div_const lam).neg
      have := h1.add h2
      exact this.congr_deriv (by simp; field_simp; ring))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [h]; simp; field_simp; ring

theorem panel0_bounds (hlam : 0 < lam) (hk : Continuous k) {a τ klo khi : ℝ} (hτ0 : 0 ≤ τ)
    (hb : ∀ v, a ≤ v → v ≤ a + τ → klo ≤ k v ∧ k v ≤ khi) :
    klo * (1 - Real.exp (-(lam * τ))) ≤
        ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * k (a + τ - s) ∧
      ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * k (a + τ - s) ≤
        khi * (1 - Real.exp (-(lam * τ))) := by
  have hI : ∀ c : ℝ, ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * c =
      c * (1 - Real.exp (-(lam * τ))) := fun c => by
    rw [show (fun s => lam * Real.exp (-(lam * s)) * c) =
      fun s => (lam * Real.exp (-(lam * s))) * c from rfl, intervalIntegral.integral_mul_const,
      integral_exp_panel hlam]; ring
  have hcont : Continuous (fun s => lam * Real.exp (-(lam * s)) * k (a + τ - s)) := by fun_prop
  have hpos : ∀ s, 0 ≤ lam * Real.exp (-(lam * s)) := fun s => by positivity
  constructor
  · rw [← hI]
    refine intervalIntegral.integral_mono_on hτ0 (by apply Continuous.intervalIntegrable; fun_prop)
      (hcont.intervalIntegrable _ _) fun s hs => ?_
    exact mul_le_mul_of_nonneg_left (hb (a + τ - s) (by linarith [hs.2]) (by linarith [hs.1])).1
        (hpos s)
  · rw [← hI]
    refine intervalIntegral.integral_mono_on hτ0 (hcont.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
    exact mul_le_mul_of_nonneg_left (hb (a + τ - s) (by linarith [hs.2]) (by linarith [hs.1])).2
        (hpos s)

theorem panel1_bounds (hlam : 0 < lam) (hk : Continuous k) {a τ klo khi : ℝ} (hτ0 : 0 ≤ τ)
    (hb : ∀ v, a ≤ v → v ≤ a + τ → klo ≤ k v ∧ k v ≤ khi) :
    klo * ((1 - Real.exp (-(lam * τ)) * (1 + lam * τ)) / lam) ≤
        ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) ∧
      ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) ≤
        khi * ((1 - Real.exp (-(lam * τ)) * (1 + lam * τ)) / lam) := by
  have hI : ∀ c : ℝ, ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * (s * c) =
      c * ((1 - Real.exp (-(lam * τ)) * (1 + lam * τ)) / lam) := fun c => by
    have : (fun s : ℝ => lam * Real.exp (-(lam * s)) * (s * c)) =
        fun s => (lam * Real.exp (-(lam * s)) * s) * c := by funext s; ring
    rw [this, intervalIntegral.integral_mul_const, integral_exp_mul_panel hlam]; ring
  have hcont : Continuous (fun s => lam * Real.exp (-(lam * s)) * (s * k (a + τ - s))) := by
    fun_prop
  have hpos : ∀ s ∈ Set.Icc (0 : ℝ) τ, 0 ≤ lam * Real.exp (-(lam * s)) * s := fun s hs => by
    have := hs.1; positivity
  constructor
  · rw [← hI]
    refine intervalIntegral.integral_mono_on hτ0 (by apply Continuous.intervalIntegrable; fun_prop)
      (hcont.intervalIntegrable _ _) fun s hs => ?_
    have := mul_le_mul_of_nonneg_left (hb (a + τ - s) (by linarith [hs.2]) (by linarith [hs.1])).1
        (hpos s hs)
    calc _ = lam * Real.exp (-(lam * s)) * s * klo := by ring
      _ ≤ lam * Real.exp (-(lam * s)) * s * k (a + τ - s) := by linarith
      _ = _ := by ring
  · rw [← hI]
    refine intervalIntegral.integral_mono_on hτ0 (hcont.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
    have := mul_le_mul_of_nonneg_left (hb (a + τ - s) (by linarith [hs.2]) (by linarith [hs.1])).2
        (hpos s hs)
    calc lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) =
        lam * Real.exp (-(lam * s)) * s * k (a + τ - s) := by ring
      _ ≤ lam * Real.exp (-(lam * s)) * s * khi := by linarith
      _ = _ := by ring

end Domains.Biology.ShapeConformationalRatio.Conv
