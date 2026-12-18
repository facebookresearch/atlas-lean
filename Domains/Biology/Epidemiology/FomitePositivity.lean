/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Fomite transmission excludes a disease-free age profile

The survival factors are strictly positive. Infections acquired on a nonempty part
of the fomite interval therefore persist at every later age. A contact floor near the
terminal age then supplies a strictly positive lower bound for the force of infection.
This argument uses neither compactness nor a fixed-point existence theorem.
-/

namespace WantedExt.Biology.AgeStructuredSIRFomiteWanted

open MeasureTheory Set Filter

/-- Lebesgue measure on the age interval. -/
@[expose] public noncomputable def ageMeasure (aₘ : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 aₘ)

/-- The susceptible proportion S(a) = exp(−∫ over σ ∈ (0, a) of (ψ(σ) + c(σ))) at age a, for force
of infection ψ and fomite infection rate c. -/
@[expose] public noncomputable def susceptible (c ψ : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.exp (-(∫ σ in Ioo 0 a, ψ σ + c σ))

/-- The infected proportion I(a) = ∫ over σ ∈ (0, a) of (ψ(σ) + c(σ)) S(σ) exp(−∫ over τ ∈ (σ, a) of
b(τ)), with S = `susceptible c ψ`: the variation-of-constants expression for I′ = (ψ + c)S − bI,
I(0) = 0. The derivative conditions are imposed separately in `IsAgeSteadyState`. -/
@[expose] public noncomputable def infected (b c ψ : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ σ in Ioo 0 a, (ψ σ + c σ) * susceptible c ψ σ *
    Real.exp (-(∫ τ in Ioo σ a, b τ))

/-- S = `susceptible c ψ` and I = `infected b c ψ` satisfy S(0) = 1, I(0) = 0, S′ = −(ψ + c)S and
I′ = (ψ + c)S − bI at almost every age in (0, aₘ), and ψ(a) = ∫ over η ∈ (0, aₘ) of
r(a, η) U(η) I(η) for almost every a ∈ (0, aₘ). -/
@[expose] public def IsAgeSteadyState (aₘ : ℝ) (U b c : ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    (ψ : ℝ → ℝ) : Prop :=
  susceptible c ψ 0 = 1 ∧ infected b c ψ 0 = 0 ∧
  (∀ᵐ a ∂ageMeasure aₘ,
    HasDerivAt (susceptible c ψ) (-(ψ a + c a) * susceptible c ψ a) a ∧
    HasDerivAt (infected b c ψ)
      ((ψ a + c a) * susceptible c ψ a - b a * infected b c ψ a) a) ∧
  (∀ᵐ a ∂ageMeasure aₘ,
    ψ a = ∫ η in Ioo 0 aₘ, r a η * U η * infected b c ψ η)

variable {A l u : ℝ} {b c ψ : ℝ → ℝ}

private theorem age_finite (A : ℝ) : IsFiniteMeasure (ageMeasure A) := by
  rw [ageMeasure, isFiniteMeasure_restrict, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

private theorem interval_neBot (h : l < u) : (ae (volume.restrict (Ioo l u))).NeBot := by
  rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'

private theorem integral_strict {s : Set ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g s)
    (hn : 0 ≤ᵐ[volume.restrict s] g) (h : l < u) (hs : Ioo l u ⊆ s)
    (hp : ∀ᵐ x ∂volume.restrict (Ioo l u), 0 < g x) : 0 < ∫ x in s, g x := by
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hg).mp he.symm
  have := interval_neBot h
  obtain ⟨x, hx, hx'⟩ := (hp.and (ae_restrict_of_ae_restrict_of_subset hs hz)).exists
  exact hx.ne' hx'

-- Integrate a measurable density between two measurable endpoints. Restricting
-- the integration measure first keeps all statements local to the age interval.
private theorem window_meas {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (ageMeasure A)) {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q)
    (hs : ∀ᵐ x ∂μ, Ioo (p x) (q x) ⊆ Ioo 0 A) :
    AEStronglyMeasurable (fun x => Real.exp (-(∫ t in Ioo (p x) (q x), f t))) μ := by
  let _ := age_finite A
  have hm : MeasurableSet {z : X × ℝ | p z.1 < z.2 ∧ z.2 < q z.1} :=
    (measurableSet_lt (hp.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hq.comp measurable_fst))
  have hi := ((hf.comp_snd (μ := μ)).indicator hm).integral_prod_right'
  apply Real.continuous_exp.comp_aestronglyMeasurable
  apply AEStronglyMeasurable.neg
  apply hi.congr
  filter_upwards [hs] with x hx
  change (∫ t, (Ioo (p x) (q x)).indicator f t ∂ageMeasure A) = _
  rw [integral_indicator measurableSet_Ioo, ageMeasure, Measure.restrict_restrict_of_subset hx]

private theorem susceptible_meas (hf : Integrable (fun t => ψ t + c t) (ageMeasure A)) :
    AEStronglyMeasurable (susceptible c ψ) (ageMeasure A) := by
  apply window_meas hf.aestronglyMeasurable (p := fun _ => 0) (q := id)
    measurable_const measurable_id
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := A))]
    with a ha using Ioo_subset_Ioo le_rfl ha.2.le

private theorem susceptible_le_one (hn : ∀ᵐ t ∂ageMeasure A, 0 ≤ ψ t + c t) {a : ℝ}
    (ha : a ≤ A) : susceptible c ψ a ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (integral_nonneg_of_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl ha) hn))

private theorem infected_integrable (hb : AEStronglyMeasurable b (ageMeasure A))
    (hb₀ : 0 ≤ᵐ[ageMeasure A] b) (hf : Integrable (fun t => ψ t + c t) (ageMeasure A))
    (hn : ∀ᵐ t ∂ageMeasure A, 0 ≤ ψ t + c t) {a : ℝ} (ha : a ≤ A) :
    Integrable (fun σ => (ψ σ + c σ) * susceptible c ψ σ *
      Real.exp (-(∫ τ in Ioo σ a, b τ))) (ageMeasure A) := by
  have hmem : ∀ᵐ x ∂ageMeasure A, x ∈ Ioo 0 A := ae_restrict_mem measurableSet_Ioo
  have hsub : ∀ᵐ x ∂ageMeasure A, Ioo x a ⊆ Ioo 0 A :=
    hmem.mono fun _ h => Ioo_subset_Ioo h.1.le ha
  have hi := hf.mul_bdd (susceptible_meas hf) (c := 1) (by
    filter_upwards [hmem] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ susceptible c ψ x from (Real.exp_pos _).le)]
    exact susceptible_le_one hn hx.2.le)
  apply hi.mul_bdd (window_meas hb (p := id) (q := fun _ => a)
    measurable_id measurable_const hsub) (c := 1)
  filter_upwards [hsub] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hx hb₀))

/-- A positive fomite rate almost everywhere on `(l,u)` forces a strictly positive
infected proportion at **every** age after `l` up to and including the terminal age.
Derived here from the integral formula, without a steady-state hypothesis. -/
public theorem infected_pos_of_fomite (hl : 0 ≤ l) (hlu : l < u)
    (hb : AEStronglyMeasurable b (ageMeasure A)) (hb₀ : 0 ≤ᵐ[ageMeasure A] b)
    (hc : Integrable c (ageMeasure A)) (hc₀ : 0 ≤ᵐ[ageMeasure A] c)
    (hp : ∀ᵐ x ∂volume.restrict (Ioo l u), 0 < c x)
    (hψ : Integrable ψ (ageMeasure A)) (hψ₀ : 0 ≤ᵐ[ageMeasure A] ψ)
    {a : ℝ} (hla : l < a) (ha : a ≤ A) : 0 < infected b c ψ a := by
  have hn : ∀ᵐ t ∂ageMeasure A, 0 ≤ ψ t + c t :=
    (hψ₀.and hc₀).mono fun _ h => add_nonneg h.1 h.2
  have hs := Ioo_subset_Ioo (le_refl (0 : ℝ)) ha
  have ht := Ioo_subset_Ioo hl (min_le_left a u)
  refine integral_strict ((infected_integrable hb hb₀ (hψ.add hc) hn ha).mono_measure
    (Measure.restrict_mono hs le_rfl)) ?_ (lt_min hla hlu) ht ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hn] with t ht'
    exact mul_nonneg (mul_nonneg ht' (Real.exp_pos _).le) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (ht.trans hs) hψ₀,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl (min_le_right a u)) hp]
      with t ht' hp'
    exact mul_pos (mul_pos (add_pos_of_nonneg_of_pos ht' hp') (Real.exp_pos _)) (Real.exp_pos _)

private theorem infected_bound (hb₀ : 0 ≤ᵐ[ageMeasure A] b)
    (hf : Integrable (fun t => ψ t + c t) (ageMeasure A))
    (hn : ∀ᵐ t ∂ageMeasure A, 0 ≤ ψ t + c t) {a : ℝ} (ha : a ≤ A) :
    0 ≤ infected b c ψ a ∧ infected b c ψ a ≤ ∫ t, ψ t + c t ∂ageMeasure A := by
  have hs := Ioo_subset_Ioo (le_refl (0 : ℝ)) ha
  have hna := ae_restrict_of_ae_restrict_of_subset hs hn
  have hi : 0 ≤ᵐ[volume.restrict (Ioo 0 a)] fun t =>
      (ψ t + c t) * susceptible c ψ t * Real.exp (-(∫ τ in Ioo t a, b τ)) := by
    filter_upwards [hna] with t ht
    exact mul_nonneg (mul_nonneg ht (Real.exp_pos _).le) (Real.exp_pos _).le
  refine ⟨integral_nonneg_of_ae hi, le_trans ?_ (setIntegral_mono_set hf hn
    (Eventually.of_forall fun _ h => hs h))⟩
  apply integral_mono_of_nonneg hi (hf.mono_measure (Measure.restrict_mono hs le_rfl))
  filter_upwards [hna, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have he : Real.exp (-(∫ τ in Ioo t a, b τ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (integral_nonneg_of_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ht'.1.le ha) hb₀)))
  exact (mul_le_of_le_one_right (mul_nonneg ht (Real.exp_pos _).le) he).trans
    (mul_le_of_le_one_right ht (susceptible_le_one hn (ht'.2.le.trans ha)))

private theorem infected_meas (hb : AEStronglyMeasurable b (ageMeasure A))
    (hf : Integrable (fun t => ψ t + c t) (ageMeasure A)) :
    AEStronglyMeasurable (infected b c ψ) (ageMeasure A) := by
  let _ := age_finite A
  have hmem : ∀ᵐ x ∂ageMeasure A, x ∈ Ioo 0 A := ae_restrict_mem measurableSet_Ioo
  have hs : ∀ᵐ z ∂(ageMeasure A).prod (ageMeasure A), Ioo z.2 z.1 ⊆ Ioo 0 A := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
      Measure.quasiMeasurePreserving_snd.ae hmem] with z hx hy
    exact Ioo_subset_Ioo hy.1.le hx.2.le
  have hm := window_meas hb measurable_snd measurable_fst hs
  have hi := (((hf.aestronglyMeasurable.mul (susceptible_meas hf)).comp_snd.mul hm).indicator
    (measurableSet_lt measurable_snd measurable_fst)).integral_prod_right'
  apply hi.congr
  filter_upwards [hmem] with a ha
  change (∫ t, (Iio a).indicator (fun s => (ψ s + c s) * susceptible c ψ s *
    Real.exp (-(∫ τ in Ioo s a, b τ))) t ∂ageMeasure A) = _
  rw [integral_indicator measurableSet_Iio, ageMeasure, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioo, min_eq_left ha.2.le]
  rfl

variable {U : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {α m : ℝ}

private theorem contact_floor {g : ℝ → ℝ} (hm : 0 < m) (hα : α ≤ A)
    (hg : Integrable g (ageMeasure A)) (hg₀ : 0 ≤ᵐ[ageMeasure A] g)
    (hr : MemLp (fun p : ℝ × ℝ => r p.1 p.2) ⊤ ((ageMeasure A).prod (ageMeasure A)))
    (hr₀ : ∀ᵐ p ∂(ageMeasure A).prod (ageMeasure A), 0 ≤ r p.1 p.2)
    (hA2 : ∀ᵐ a ∂ageMeasure A, ∀ᵐ t ∂volume.restrict (Ioo (A - α) A), m ≤ r a t) :
    ∀ᵐ a ∂ageMeasure A, m * (∫ t in Ioo (A - α) A, g t) ≤ ∫ t, r a t * g t ∂ageMeasure A := by
  let _ := age_finite A
  have hs := Ioo_subset_Ioo (sub_nonneg.mpr hα) (le_refl A)
  have hi := hr.integrable_mul (memLp_one_iff_integrable.mpr (hg.comp_snd (ageMeasure A)))
  filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod hr₀, hA2] with a ha h₀ hfloor
  have hn : 0 ≤ᵐ[ageMeasure A] fun t => r a t * g t := by
    filter_upwards [h₀, hg₀] with t ht ht' using mul_nonneg ht ht'
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set ha hn (Eventually.of_forall fun _ h => hs h))
  apply integral_mono_of_nonneg _ (ha.mono_measure (Measure.restrict_mono hs le_rfl))
  · filter_upwards [hfloor, ae_restrict_of_ae_restrict_of_subset hs hg₀] with t ht ht'
    exact mul_le_mul_of_nonneg_right ht ht'
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hg₀] with t ht using mul_nonneg hm.le ht

/-- Positive fomite exposure and a terminal contact floor give a strictly positive,
age-independent lower bound on the contact integral of any nonnegative integrable
force profile. Derived here by restricting to terminal ages after exposure begins. -/
public theorem fomite_force_lower (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ A)
    (hα : 0 < α) (hαA : α ≤ A) (hm : 0 < m)
    (hU : Integrable U (ageMeasure A)) (hU₀ : ∀ᵐ a ∂ageMeasure A, 0 < U a)
    (hb : AEStronglyMeasurable b (ageMeasure A)) (hb₀ : 0 ≤ᵐ[ageMeasure A] b)
    (hc : Integrable c (ageMeasure A)) (hc₀ : 0 ≤ᵐ[ageMeasure A] c)
    (hp : ∀ᵐ x ∂volume.restrict (Ioo l u), 0 < c x)
    (hr : MemLp (fun p : ℝ × ℝ => r p.1 p.2) ⊤ ((ageMeasure A).prod (ageMeasure A)))
    (hr₀ : ∀ᵐ p ∂(ageMeasure A).prod (ageMeasure A), 0 ≤ r p.1 p.2)
    (hA2 : ∀ᵐ a ∂ageMeasure A, ∀ᵐ t ∂volume.restrict (Ioo (A - α) A), m ≤ r a t)
    (hψ : Integrable ψ (ageMeasure A)) (hψ₀ : 0 ≤ᵐ[ageMeasure A] ψ) :
    let L := m * (∫ t in Ioo (A - α) A, U t * infected b c ψ t)
    0 < L ∧ ∀ᵐ a ∂ageMeasure A, L ≤ ∫ t in Ioo 0 A, r a t * U t * infected b c ψ t := by
  have hf : Integrable (fun t => ψ t + c t) (ageMeasure A) := hψ.add hc
  have hn : ∀ᵐ t ∂ageMeasure A, 0 ≤ ψ t + c t :=
    (hψ₀.and hc₀).mono fun _ h => add_nonneg h.1 h.2
  have hmem : ∀ᵐ x ∂ageMeasure A, x ∈ Ioo 0 A := ae_restrict_mem measurableSet_Ioo
  have hg := hU.mul_bdd (infected_meas hb hf) (c := ∫ t, ψ t + c t ∂ageMeasure A) (by
    filter_upwards [hmem] with t ht
    have hi := infected_bound hb₀ hf hn ht.2.le
    rw [Real.norm_of_nonneg hi.1]
    exact hi.2)
  have hg₀ : 0 ≤ᵐ[ageMeasure A] fun t => U t * infected b c ψ t := by
    filter_upwards [hmem, hU₀] with t ht ht'
    exact mul_nonneg ht'.le (infected_bound hb₀ hf hn ht.2.le).1
  constructor
  · apply mul_pos hm
    have hs := Ioo_subset_Ioo (sub_nonneg.mpr hαA) (le_refl A)
    have ht := Ioo_subset_Ioo (le_max_left (A - α) l) (le_refl A)
    refine integral_strict (hg.mono_measure (Measure.restrict_mono hs le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hs hg₀)
      (max_lt (sub_lt_self A hα) (hlu.trans_le hu)) ht ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ht.trans hs) hU₀,
      ae_restrict_mem measurableSet_Ioo] with t ht' ht''
    exact mul_pos ht' (infected_pos_of_fomite hl hlu hb hb₀ hc hc₀ hp hψ hψ₀
      (lt_of_le_of_lt (le_max_right _ _) ht''.1) ht''.2.le)
  · simpa only [ageMeasure, mul_assoc] using contact_floor hm hαA hg hg₀ hr hr₀ hA2

/-- The identically zero force cannot satisfy the age-structured steady-state equations
when fomites transmit on a nonempty interval and contact persists at terminal ages.
Derived here without assuming existence of a fixed point. -/
public theorem no_zero_fomite_state (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ A)
    (hα : 0 < α) (hαA : α ≤ A) (hm : 0 < m)
    (hU : Integrable U (ageMeasure A)) (hU₀ : ∀ᵐ a ∂ageMeasure A, 0 < U a)
    (hb : AEStronglyMeasurable b (ageMeasure A)) (hb₀ : 0 ≤ᵐ[ageMeasure A] b)
    (hc : Integrable c (ageMeasure A)) (hc₀ : 0 ≤ᵐ[ageMeasure A] c)
    (hp : ∀ᵐ x ∂volume.restrict (Ioo l u), 0 < c x)
    (hr : MemLp (fun p : ℝ × ℝ => r p.1 p.2) ⊤ ((ageMeasure A).prod (ageMeasure A)))
    (hr₀ : ∀ᵐ p ∂(ageMeasure A).prod (ageMeasure A), 0 ≤ r p.1 p.2)
    (hA2 : ∀ᵐ a ∂ageMeasure A, ∀ᵐ t ∂volume.restrict (Ioo (A - α) A), m ≤ r a t) :
    ¬ IsAgeSteadyState A U b c r 0 := by
  intro hz
  obtain ⟨hpos, hbound⟩ := fomite_force_lower (ψ := 0) hl hlu hu hα hαA hm hU hU₀ hb hb₀
    hc hc₀ hp hr hr₀ hA2 (integrable_zero _ _ _) (Eventually.of_forall fun _ => le_rfl)
  have : (ae (ageMeasure A)).NeBot := interval_neBot (hα.trans_le hαA)
  obtain ⟨a, ha, he⟩ := (hbound.and hz.2.2.2).exists
  exact (hpos.trans_le ha).ne he

end WantedExt.Biology.AgeStructuredSIRFomiteWanted
