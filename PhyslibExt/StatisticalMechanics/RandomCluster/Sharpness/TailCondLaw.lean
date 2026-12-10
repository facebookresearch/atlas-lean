/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptCondReduction

/-!
# The tail conditional law at a fixed switch

Fixed-switch versions of the inner expectation, the diagonal, marginal and cross fiber terms, and
the tail conditional law at a fixed switch for monotonic measures.

## i. Overview

With the switch time fixed, the inner expectation reduces to a mean (`atc_innerFixed_eq_mean`). The
diagonal and marginal terms satisfy the tail law exactly, and the cross term does so by monotonicity
(`atc_tailCondLawFixedCross`). This gives `atc_tailCondLawFixed`, unconditional for monotonic
measures. This file is one step of the OSSS chain for monotonic measures: `AdaptMConditional` (OSSS
from `AdaptStepCovBound`) ← `AdaptDisintegration` (`AdaptCondBBB` ⇒ `AdaptStepCovBound`) ←
`AdaptCondReduction` (`acp_TailCondLaw` ⇒ `AdaptCondBBB`) ← `TailCondLawConstant` / `CrossMonotone`
(`acp_TailCondLaw` for monotonic measures), assembled unconditionally in
`MonotoneOSSSAssembly.osss_monotone_sharp`.

## ii. Key results

- `atc_tailCondLawFixed`: the fixed-switch tail conditional law for monotonic measures.

## iii. Table of contents

- A. Fixed-switch fiber terms
- B. Fixed-switch tail law

## iv. References

* R. O'Donnell, M. Saks, O. Schramm, R. Servedio, *Every decision tree has an influential variable*,
  FOCS 2005.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Finset MeasureTheory


namespace StatMech

namespace OSSS

namespace AdaptDisintegration

open OSSS.Monotonic OSSS.Coding OSSS.GrandCoupling OSSS.GrandCouplingAssembly
open StatMech.Probability OSSS.AdaptiveTau OSSS.AdaptMConditional

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Coordinate `i` of `adaptWt (acp_join t A B) V m s` is, uniformly in `A`, `B` and `V`, either
  the fresh label `V i`, or the head label `A i` (then `i < t` and `s ≤ i`), or the tail label
  `B i` (then `¬ i < t`). -/
private lemma atc_adaptWt_join_cases {n : ℕ} (t m s : ℕ) (i : Fin n) :
    (∀ A B V, adaptWt (acp_join t A B) V m s i = V i) ∨
    (∃ h : (i : ℕ) < t, s ≤ i ∧ ∀ A B V, adaptWt (acp_join t A B) V m s i = A ⟨i, h⟩) ∨
    (∃ h : ¬ (i : ℕ) < t, ∀ A B V, adaptWt (acp_join t A B) V m s i = B ⟨i, h⟩) := by
  by_cases hV : (i : ℕ) < s ∨ ¬ (i : ℕ) < m
  · left; intro A B V; unfold adaptWt; split_ifs <;> tauto
  · push Not at hV
    have hjoin : ∀ A B, acp_join t A B i = if h : (i : ℕ) < t then A ⟨i, h⟩ else B ⟨i, h⟩ :=
      fun A B => rfl
    by_cases ht : (i : ℕ) < t
    · exact Or.inr (Or.inl ⟨ht, hV.1, fun A B V => by simp [adaptWt, hV.1, hV.2, hjoin, ht]⟩)
    · exact Or.inr (Or.inr ⟨ht, fun A B V => by simp [adaptWt, hV.1, hV.2, hjoin, ht]⟩)

lemma atc_adaptWt_join_indep_head {n : ℕ} (t s m : ℕ) (hst : t ≤ s)
    (A A' : {i : Fin n // (i : ℕ) < t} → ℝ) (B : {i : Fin n // ¬ (i : ℕ) < t} → ℝ)
    (V : Fin n → ℝ) :
    adaptWt (acp_join t A B) V m s = adaptWt (acp_join t A' B) V m s := by
  funext i
  rcases atc_adaptWt_join_cases t m s i with hV | ⟨hit, hsi, -⟩ | ⟨_, hB⟩
  · rw [hV, hV]
  · omega
  · rw [hB, hB]

/-! ## A. Fixed-switch fiber terms -/

/-- The inner expectation of `g` with the labels of index `< t` fixed to `A` and fixed switch
  parameters `m`, `s`: the expectation of `g` at the configuration coded by `adaptWt U V m s`, where
  `U` joins `A` with tail labels `B`, and `B` and the fresh labels `V` are independent and uniform
  on `[0, 1]`. -/
noncomputable def atc_innerFixed (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (g : ConfigSpace E → ℝ) (t : ℕ) (A : {i : Fin n // (i : ℕ) < t} → ℝ) (m s : ℕ) : ℝ :=
  ∫ B, (∫ V, g (codeMap μ (σ : Fin n → E) (adaptWt (acp_join t A B) V m s)) ∂(Vcube n))
    ∂(ubfTail n t)

lemma atc_innerFixed_const_head (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (g : ConfigSpace E → ℝ) (t s m : ℕ) (hst : t ≤ s)
    (A A' : {i : Fin n // (i : ℕ) < t} → ℝ) :
    atc_innerFixed μ σ g t A m s = atc_innerFixed μ σ g t A' m s := by
  unfold atc_innerFixed
  congr 1; funext B; congr 1; funext V
  rw [atc_adaptWt_join_indep_head t s m hst A A' B V]

/-- If `|g| ≤ Cg` everywhere, then the expectation over fresh labels `V`, uniform on `[0, 1]^n`, of
  `g` at the configuration coded by `adaptWt U V m s` has absolute value at most `Cg`. -/
private lemma atc_abs_integral_le (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    {g : ConfigSpace E → ℝ} {Cg : ℝ} (hgC : ∀ ω, |g ω| ≤ Cg) (U : Fin n → ℝ) (m s : ℕ) :
    |∫ V, g (codeMap μ (σ : Fin n → E) (adaptWt U V m s)) ∂(Vcube n)| ≤ Cg := by
  simpa using norm_integral_le_of_norm_le_const (μ := Vcube n)
    (f := fun V => g (codeMap μ (σ : Fin n → E) (adaptWt U V m s)))
    (Filter.Eventually.of_forall fun V => (Real.norm_eq_abs _).trans_le (hgC _))

lemma atc_avg_innerFixed (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {n : ℕ} (σ : Fin n ≃ E) {g : ConfigSpace E → ℝ} {Cg : ℝ} (hgC : ∀ ω, |g ω| ≤ Cg)
    (t m s : ℕ) :
    (∫ A, atc_innerFixed μ σ g t A m s ∂(ubfHead n t)) = ∑ x, g x * μ x := by
  have hfull := adsD_integral_g_adaptWt_fixed μ hpos hμ1 σ g s m
  have hgmeas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      g (codeMap μ (σ : Fin n → E) (adaptWt p.1 p.2 m s))) :=
    (measurable_g_codeMap μ σ g).comp (measurable_adaptWt_fixed m s)
  have hgbdd : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      |g (codeMap μ (σ : Fin n → E) (adaptWt p.1 p.2 m s))| ≤ Cg := fun p => hgC _
  set φ : (Fin n → ℝ) → ℝ := fun U =>
    ∫ V, g (codeMap μ (σ : Fin n → E) (adaptWt U V m s)) ∂(Vcube n) with hφ
  have hint : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      g (codeMap μ (σ : Fin n → E) (adaptWt p.1 p.2 m s))) ((Vcube n).prod (Vcube n)) :=
    ContinuousFKG.integrable_of_bdd _ hgmeas hgbdd
  have hfubini : (∫ p, g (codeMap μ (σ : Fin n → E) (adaptWt p.1 p.2 m s))
        ∂((Vcube n).prod (Vcube n)))
      = ∫ U, φ U ∂(Vcube n) := by rw [integral_prod _ hint]
  have hφm : Measurable φ := by
    rw [hφ]; exact hgmeas.stronglyMeasurable.integral_prod_right'.measurable
  have hφC : ∀ U, |φ U| ≤ Cg := fun U => atc_abs_integral_le μ σ hgC U m s
  have hsplit : (∫ U, φ U ∂(cube n))
      = ∫ A, (∫ B, φ ((ubfSplit n t).symm (A, B)) ∂(ubfTail n t)) ∂(ubfHead n t) := by
    have h := ubf_integral_factor n t
      (h₀ := fun _ : {i : Fin n // (i : ℕ) < t} → ℝ => (1 : ℝ))
      measurable_const (Ch := 1) (fun _ => by norm_num) hφm hφC
    simpa using h
  rw [hfull] at hfubini
  have key : (∫ A, atc_innerFixed μ σ g t A m s ∂(ubfHead n t))
      = ∫ A, (∫ B, φ ((ubfSplit n t).symm (A, B)) ∂(ubfTail n t)) ∂(ubfHead n t) := rfl
  rw [key, ← hsplit]
  exact hfubini.symm

lemma atc_innerFixed_eq_mean (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {n : ℕ} (σ : Fin n ≃ E) {g : ConfigSpace E → ℝ} {Cg : ℝ}
    (hgC : ∀ ω, |g ω| ≤ Cg) (t s m : ℕ) (hst : t ≤ s)
    (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    atc_innerFixed μ σ g t A m s = Lindeberg.mean μ g := by
  have hconst : ∀ A', atc_innerFixed μ σ g t A' m s = atc_innerFixed μ σ g t A m s :=
    fun A' => atc_innerFixed_const_head μ σ g t s m hst A' A
  have havg : (∫ A', atc_innerFixed μ σ g t A' m s ∂(ubfHead n t)) = ∑ x, g x * μ x :=
    atc_avg_innerFixed μ hpos hμ1 σ hgC t m s
  change atc_innerFixed μ σ g t A m s = ∑ x, g x * μ x
  rw [← havg]
  rw [show (∫ A', atc_innerFixed μ σ g t A' m s ∂(ubfHead n t))
        = ∫ _A', atc_innerFixed μ σ g t A m s ∂(ubfHead n t) from by
    congr 1; funext A'; exact hconst A']
  rw [integral_const, probReal_univ]; simp

/-- The diagonal fiber term for coordinate `e` with fixed switch parameters `m`, `s`: the
  expectation over fresh labels `V`, uniform on `[0, 1]^n`, of `f` times the indicator that `e` is
  open, both at the configuration coded by `adaptWt U V m s`. -/
noncomputable def atc_fiberDiagFixed (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (f : ConfigSpace E → ℝ) (e : E) (m s : ℕ) (U : Fin n → ℝ) : ℝ :=
  ∫ V, f (codeMap μ (σ : Fin n → E) (adaptWt U V m s))
        * Lindeberg.coord e (codeMap μ (σ : Fin n → E) (adaptWt U V m s)) ∂(Vcube n)

/-- The marginal fiber term with fixed switch parameters `m`, `s`: the expectation over fresh
  labels `V`, uniform on `[0, 1]^n`, of `g` at the configuration coded by `adaptWt U V m s`. -/
noncomputable def atc_fiberMargFixed (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (g : ConfigSpace E → ℝ) (m s : ℕ) (U : Fin n → ℝ) : ℝ :=
  ∫ V, g (codeMap μ (σ : Fin n → E) (adaptWt U V m s)) ∂(Vcube n)

lemma atc_tailCondLawFixedDiag (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {n : ℕ} (σ : Fin n ≃ E) {f : ConfigSpace E → ℝ}
    (hfC : ∀ ω, |f ω| ≤ 1) (e : E) (t s m : ℕ) (hst : t ≤ s)
    (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    (∫ B, atc_fiberDiagFixed μ σ f e m s (acp_join t A B) ∂(ubfTail n t))
      = Lindeberg.mean μ (fun ω => f ω * Lindeberg.coord e ω) := by
  have hgC : ∀ ω, |f ω * Lindeberg.coord e ω| ≤ 1 := by
    intro ω; rw [abs_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (hfC _) (GrandCoupling.abs_coord_le_one e _) (abs_nonneg _) (by norm_num)
  have h := atc_innerFixed_eq_mean μ hpos hμ1 σ (g := fun ω => f ω * Lindeberg.coord e ω)
    hgC t s m hst A
  change atc_innerFixed μ σ (fun ω => f ω * Lindeberg.coord e ω) t A m s
      = Lindeberg.mean μ (fun ω => f ω * Lindeberg.coord e ω)
  exact h

lemma atc_tailCondLawFixedMarg (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {n : ℕ} (σ : Fin n ≃ E) {g : ConfigSpace E → ℝ} {Cg : ℝ}
    (hgC : ∀ ω, |g ω| ≤ Cg) (t s m : ℕ) (hst : t ≤ s)
    (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    (∫ B, atc_fiberMargFixed μ σ g m s (acp_join t A B) ∂(ubfTail n t))
      = Lindeberg.mean μ g := by
  change atc_innerFixed μ σ g t A m s = Lindeberg.mean μ g
  exact atc_innerFixed_eq_mean μ hpos hμ1 σ hgC t s m hst A

lemma atc_hasFKG_ubfTail (n t : ℕ) : HasFKG (ubfTail n t) := by
  change HasFKG (Measure.pi (fun _ : {i : Fin n // ¬ (i : ℕ) < t} => unitMeasure))
  set ι := {i : Fin n // ¬ (i : ℕ) < t}
  set k := Fintype.card ι with hk
  set e : ι ≃ Fin k := Fintype.equivFin ι with he
  have hpi : HasFKG (Measure.pi (fun _ : Fin k => unitMeasure)) := hasFKG_pi_unitMeasure k
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e)
      (Measure.pi (fun _ : ι => unitMeasure)) (Measure.pi (fun _ : Fin k => unitMeasure)) := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin k => unitMeasure) e
    convert h using 2
  refine hasFKG_of_orderIso _ _ (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e) hmp ?_ hpi
  intro p q hpq i
  have ep : ∀ (r : Fin k → ℝ),
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e).symm r) i = r (e i) := by
    intro r; simp [MeasurableEquiv.piCongrLeft]
  change ((MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e).symm p) i
      ≤ ((MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e).symm q) i
  rw [ep p, ep q]; exact hpq _

lemma atc_joint_meas_BV (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E) (g : ConfigSpace E → ℝ)
    (t m s : ℕ) (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    Measurable (fun p : ({i : Fin n // ¬ (i : ℕ) < t} → ℝ) × (Fin n → ℝ) =>
      g (codeMap μ (σ : Fin n → E) (adaptWt (acp_join t A p.1) p.2 m s))) := by
  refine (measurable_g_codeMap μ σ g).comp ?_
  apply Measurable.of_eval
  intro i
  rcases atc_adaptWt_join_cases t m s i with hV | ⟨_, _, hA⟩ | ⟨_, hB⟩
  · simp only [hV]; exact (measurable_pi_apply i).comp measurable_snd
  · simp only [hA]; exact measurable_const
  · simp only [hB]; exact (measurable_pi_apply _).comp measurable_fst

lemma atc_marg_meas_B (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E) (g : ConfigSpace E → ℝ)
    (t m s : ℕ) (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    Measurable (fun B : {i : Fin n // ¬ (i : ℕ) < t} → ℝ =>
      ∫ V, g (codeMap μ (σ : Fin n → E) (adaptWt (acp_join t A B) V m s)) ∂(Vcube n)) :=
  (atc_joint_meas_BV μ σ g t m s A).stronglyMeasurable.integral_prod_right'.measurable

lemma atc_marg_mono_B {μ : ConfigSpace E → ℝ} (hpos : ∀ ω, 0 < μ ω)
    (hmono : IsMonotonicMeasure μ) {n : ℕ} (σ : Fin n ≃ E) {g : ConfigSpace E → ℝ}
    (hg : Monotone g) {Cg : ℝ} (hgC : ∀ ω, |g ω| ≤ Cg) (t m s : ℕ)
    (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    Monotone (fun B : {i : Fin n // ¬ (i : ℕ) < t} → ℝ =>
      ∫ V, g (codeMap μ (σ : Fin n → E) (adaptWt (acp_join t A B) V m s)) ∂(Vcube n)) := by
  have hint : ∀ B : {i : Fin n // ¬ (i : ℕ) < t} → ℝ, Integrable (fun V =>
      g (codeMap μ (σ : Fin n → E) (adaptWt (acp_join t A B) V m s))) (Vcube n) :=
    fun B => ContinuousFKG.integrable_of_bdd _
      ((measurable_g_codeMap μ σ g).comp ((measurable_adaptWt_fixed m s).comp
        (measurable_const.prodMk measurable_id))) (fun V => hgC _)
  intro B B' hBB
  refine integral_mono (hint B) (hint B') fun V => ?_
  apply hg; apply codeMap_mono_u hpos hmono
  intro i
  rcases atc_adaptWt_join_cases t m s i with hV | ⟨_, _, hA⟩ | ⟨h, hB⟩
  · rw [hV, hV]
  · rw [hA, hA]
  · rw [hB, hB]; exact hBB ⟨i, h⟩

lemma atc_marg_le_one (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E) {g : ConfigSpace E → ℝ}
    (hgC : ∀ ω, |g ω| ≤ 1) (t m s : ℕ) (A : {i : Fin n // (i : ℕ) < t} → ℝ)
    (B : {i : Fin n // ¬ (i : ℕ) < t} → ℝ) :
    |∫ V, g (codeMap μ (σ : Fin n → E) (adaptWt (acp_join t A B) V m s)) ∂(Vcube n)| ≤ 1 :=
  atc_abs_integral_le μ σ hgC (acp_join t A B) m s

/-- The cross fiber term for coordinate `e` with fixed switch times `s₁` and `s₂`: the expectation
  over fresh labels `V`, uniform on `[0, 1]^n`, of `f` at the configuration coded by
  `adaptWt U V m s₁`, times the expectation over `V` of the indicator that `e` is open at the
  configuration coded by `adaptWt U V m s₂`. -/
noncomputable def atc_fiberCrossFixed (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (f : ConfigSpace E → ℝ) (e : E) (m s₁ s₂ : ℕ) (U : Fin n → ℝ) : ℝ :=
  (∫ V, f (codeMap μ (σ : Fin n → E) (adaptWt U V m s₁)) ∂(Vcube n))
    * (∫ V, Lindeberg.coord e (codeMap μ (σ : Fin n → E) (adaptWt U V m s₂)) ∂(Vcube n))

lemma atc_tailCondLawFixedCross {μ : ConfigSpace E → ℝ} (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (hmono : IsMonotonicMeasure μ) {n : ℕ} (σ : Fin n ≃ E)
    {f : ConfigSpace E → ℝ} (hf : Monotone f) (hfC : ∀ ω, |f ω| ≤ 1) (e : E)
    (t s₁ s₂ m : ℕ) (hst1 : t ≤ s₁) (hst2 : t ≤ s₂)
    (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    Lindeberg.mean μ f * Lindeberg.mean μ (Lindeberg.coord e)
      ≤ ∫ B, atc_fiberCrossFixed μ σ f e m s₁ s₂ (acp_join t A B) ∂(ubfTail n t) := by
  set φ₁ : ({i : Fin n // ¬ (i : ℕ) < t} → ℝ) → ℝ := fun B =>
    ∫ V, f (codeMap μ (σ : Fin n → E) (adaptWt (acp_join t A B) V m s₁)) ∂(Vcube n) with hφ₁
  set φ₂ : ({i : Fin n // ¬ (i : ℕ) < t} → ℝ) → ℝ := fun B =>
    ∫ V, Lindeberg.coord e (codeMap μ (σ : Fin n → E) (adaptWt (acp_join t A B) V m s₂)) ∂(Vcube n)
    with hφ₂
  have hcross : (∫ B, atc_fiberCrossFixed μ σ f e m s₁ s₂ (acp_join t A B) ∂(ubfTail n t))
      = ∫ B, φ₁ B * φ₂ B ∂(ubfTail n t) := rfl
  rw [hcross]
  have hFKG := atc_hasFKG_ubfTail n t φ₁ φ₂
    (atc_marg_meas_B μ σ f t m s₁ A) (atc_marg_meas_B μ σ (Lindeberg.coord e) t m s₂ A)
    ⟨1, fun B => atc_marg_le_one μ σ hfC t m s₁ A B⟩
    ⟨1, fun B => atc_marg_le_one μ σ (fun ω => GrandCoupling.abs_coord_le_one e ω) t m s₂ A B⟩
    (atc_marg_mono_B hpos hmono σ hf hfC t m s₁ A)
    (atc_marg_mono_B hpos hmono σ (Lindeberg.coord_mono e)
      (fun ω => GrandCoupling.abs_coord_le_one e ω) t m s₂ A)
  have hm1 : (∫ B, φ₁ B ∂(ubfTail n t)) = Lindeberg.mean μ f :=
    atc_tailCondLawFixedMarg μ hpos hμ1 σ hfC t s₁ m hst1 A
  have hm2 : (∫ B, φ₂ B ∂(ubfTail n t)) = Lindeberg.mean μ (Lindeberg.coord e) :=
    atc_tailCondLawFixedMarg μ hpos hμ1 σ
      (fun ω => GrandCoupling.abs_coord_le_one e ω) t s₂ m hst2 A
  rw [← hm1, ← hm2]
  exact hFKG

/-! ## B. Fixed-switch tail law -/

/-- The proposition that the tail conditional law holds with a fixed switch time: for every step
  `t < n`, every `m` and all head labels `A` (indices `< t`), writing `e` for the coordinate `σ t`
  revealed at step `t` and averaging over uniform tail labels `B`, the diagonal fiber term with
  switch `t` and with switch `t + 1` averages to the `μ`-weighted sum `∑ ω, f ω 𝟙[e open] μ ω`,
  and the cross fiber term with switches `(t, t + 1)` and with switches `(t + 1, t)` averages to at
  least the product of the `μ`-weighted sums `∑ ω, f ω μ ω` and `∑ ω, 𝟙[e open] μ ω`. -/
def atc_TailCondLawFixed (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (f : ConfigSpace E → ℝ) : Prop :=
  ∀ (t : ℕ) (htn : t < n) (m : ℕ) (A : {i : Fin n // (i : ℕ) < t} → ℝ),
    let e := (σ : Fin n → E) ⟨t, htn⟩
    ((∫ B, atc_fiberDiagFixed μ σ f e m t (acp_join t A B) ∂(ubfTail n t))
        = Lindeberg.mean μ (fun ω => f ω * Lindeberg.coord e ω))
    ∧ ((∫ B, atc_fiberDiagFixed μ σ f e m (t+1) (acp_join t A B) ∂(ubfTail n t))
        = Lindeberg.mean μ (fun ω => f ω * Lindeberg.coord e ω))
    ∧ (Lindeberg.mean μ f * Lindeberg.mean μ (Lindeberg.coord e)
        ≤ ∫ B, atc_fiberCrossFixed μ σ f e m t (t+1) (acp_join t A B) ∂(ubfTail n t))
    ∧ (Lindeberg.mean μ f * Lindeberg.mean μ (Lindeberg.coord e)
        ≤ ∫ B, atc_fiberCrossFixed μ σ f e m (t+1) t (acp_join t A B) ∂(ubfTail n t))

lemma atc_tailCondLawFixed {μ : ConfigSpace E → ℝ} (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (hmono : IsMonotonicMeasure μ) {n : ℕ} (σ : Fin n ≃ E)
    {f : ConfigSpace E → ℝ} (hf : Monotone f) (hfC : ∀ ω, |f ω| ≤ 1) :
    atc_TailCondLawFixed μ σ f := by
  intro t htn m A
  set e := (σ : Fin n → E) ⟨t, htn⟩ with he
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact atc_tailCondLawFixedDiag μ hpos hμ1 σ hfC e t t m (le_refl t) A
  · exact atc_tailCondLawFixedDiag μ hpos hμ1 σ hfC e t (t+1) m (Nat.le_succ t) A
  · exact atc_tailCondLawFixedCross hpos hμ1 hmono σ hf hfC e t t (t+1) m (le_refl t)
      (Nat.le_succ t) A
  · exact atc_tailCondLawFixedCross hpos hμ1 hmono σ hf hfC e t (t+1) t m (Nat.le_succ t)
      (le_refl t) A

end AdaptDisintegration

end OSSS

end StatMech
