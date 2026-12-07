/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DirichletProcessMoments
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Ferguson's Dirichlet-process conjugacy

The urn can be restarted after any finite history by using its predictive measure as the new
base. Together with the mixed-moment formula, this identifies the moments of the two measures
in the disintegration formula. Finite evaluation vectors lie in unit cubes almost surely, where
coordinate monomials determine the law. The evaluation cylinders then determine the law on the
space of measures, without any countability assumption on the state space.

* T. S. Ferguson, *A Bayesian analysis of some nonparametric problems*,
  Ann. Statist. 1 (1973), 209–230, DOI 10.1214/aos/1176342360, Theorem 1.
-/

open MeasureTheory Finset MeasurableSpace
open scoped ENNReal

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

private theorem measurable_iid {Y : Type*} [MeasurableSpace Y] {P : Y → Measure X}
    [∀ y, IsProbabilityMeasure (P y)] (hP : Measurable P) :
    Measurable fun y ↦ Measure.infinitePi fun _ : ℕ ↦ P y := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ isPiSystem_measurableSet) fun _ ↦ MeasurableSet.univ) ?_
  rintro _ ⟨s, A, hA, rfl⟩
  rw [Set.mem_univ_pi] at hA
  simp_rw [Measure.infinitePi_pi _ fun i _ ↦ hA i]
  exact Finset.measurable_fun_prod _ fun i _ ↦ (Measure.measurable_coe (hA i)).comp hP

private theorem measurable_productLaw {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Z → Measure X} {Q : Z → Measure Y} [∀ z, IsProbabilityMeasure (P z)]
    [∀ z, IsProbabilityMeasure (Q z)] (hP : Measurable P) (hQ : Measurable Q) :
    Measurable fun z ↦ (P z).prod (Q z) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_prod.symm isPiSystem_prod ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩
  simp_rw [Measure.prod_prod]
  exact ((Measure.measurable_coe hs).comp hP).mul ((Measure.measurable_coe ht).comp hQ)

private theorem measurable_paramMap {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Y → Measure X} [∀ y, IsProbabilityMeasure (P y)] (hP : Measurable P)
    {f : Y × X → Z} (hf : Measurable f) :
    Measurable fun y ↦ (P y).map fun x ↦ f (y, x) := by
  have heq (y : Y) : ((Measure.dirac y).prod (P y)).map f = (P y).map (fun x ↦ f (y, x)) := by
    rw [Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  have h : Measurable fun y ↦ ((Measure.dirac y).prod (P y)).map f :=
    (Measure.measurable_map f hf).comp (measurable_productLaw Measure.measurable_dirac hP)
  simpa only [heq] using h

private theorem measurable_dirichletProcess {Y : Type*} [MeasurableSpace Y] {P : Y → Measure X}
    [∀ y, IsProbabilityMeasure (P y)] (hP : Measurable P) (α : ℝ) (hα : 0 < α) :
    Measurable fun y ↦ dirichletProcess α hα (P y) := by
  have := isProbabilityMeasureBeta zero_lt_one hα
  exact (Measure.measurable_map _ measurable_stickBreakingMeasure).comp
    (measurable_productLaw measurable_const (measurable_iid hP))

private theorem measurable_blackwellMacQueen {Y : Type*} [MeasurableSpace Y] {P : Y → Measure X}
    [∀ y, IsProbabilityMeasure (P y)] (hP : Measurable P) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Measurable fun y ↦ blackwellMacQueen α (P y) n := by
  let _ (y : Y) : IsProbabilityMeasure (blackwellMacQueen α (P y) n) :=
    isProbabilityMeasure_blackwellMacQueen hα _ _
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨A, hA, rfl⟩
  rw [Set.mem_univ_pi] at hA
  simp_rw [← lintegral_dirichletProcess_prod α hα _ A hA]
  exact (Measure.measurable_lintegral
    (Finset.measurable_fun_prod _ fun i _ ↦ Measure.measurable_coe (hA i))).comp
      (measurable_dirichletProcess hP α hα)

private theorem measurable_urnStep {α : ℝ} (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] (n : ℕ) :
    Measurable fun xs : Fin n → X ↦
      (polyaUrnPredictive α H xs).map (Fin.snoc (α := fun _ ↦ X) xs) := by
  let _ (xs : Fin n → X) := isProbabilityMeasure_polyaUrnPredictive hα (H := H) xs
  apply measurable_paramMap (measurable_polyaUrnPredictive α H n)
    (f := fun p ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2)
  refine measurable_pi_iff.2 (Fin.lastCases ?_ fun i ↦ ?_)
  · simpa only [Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : (Fin n → X) × X → X))
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_fst

private theorem measurable_append (n m : ℕ) :
    Measurable fun p : (Fin n → X) × (Fin m → X) ↦ Fin.append p.1 p.2 := by
  refine measurable_pi_iff.2 (Fin.addCases (fun i ↦ ?_) fun j ↦ ?_)
  · simpa only [Fin.append_left, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_fst
  · simpa only [Fin.append_right, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_snd

private theorem polyaUrnPredictive_append {α : ℝ} (hα : 0 < α) (H : Measure X) {n m : ℕ}
    (xs : Fin n → X) (ys : Fin m → X) :
    polyaUrnPredictive α H (Fin.append xs ys) =
      polyaUrnPredictive (α + n) (polyaUrnPredictive α H xs) ys := by
  have hn : 0 < α + (n : ℝ) := by positivity
  have hmass : ENNReal.ofReal (α + n) • polyaUrnPredictive α H xs =
      ENNReal.ofReal α • H + ∑ i, Measure.dirac (xs i) := by
    rw [polyaUrnPredictive, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hn).ne' ENNReal.ofReal_ne_top, one_smul]
  change (ENNReal.ofReal (α + (n + m : ℕ)))⁻¹ •
      (ENNReal.ofReal α • H + ∑ i : Fin (n + m), Measure.dirac (Fin.append xs ys i)) =
    (ENNReal.ofReal (α + n + m))⁻¹ •
      (ENNReal.ofReal (α + n) • polyaUrnPredictive α H xs + ∑ i, Measure.dirac (ys i))
  rw [hmass, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Nat.cast_add, add_assoc]

-- Restart the urn with the unnormalised mass of the prior plus the past draws.
private theorem blackwellMacQueen_append (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] (n m : ℕ) :
    blackwellMacQueen α H (n + m) = (blackwellMacQueen α H n).bind fun xs ↦
      (blackwellMacQueen (α + n) (polyaUrnPredictive α H xs) m).map (Fin.append xs) := by
  let P := polyaUrnPredictive α H (n := n)
  have hP : Measurable P := measurable_polyaUrnPredictive α H n
  have hn : 0 < α + (n : ℝ) := by positivity
  let _ (xs : Fin n → X) : IsProbabilityMeasure (P xs) :=
    isProbabilityMeasure_polyaUrnPredictive hα (H := H) xs
  let _ (k : ℕ) (xs : Fin n → X) : IsProbabilityMeasure (blackwellMacQueen (α + n) (P xs) k) :=
    isProbabilityMeasure_blackwellMacQueen hn _ _
  induction m with
  | zero =>
    have ha (xs : Fin n → X) : Measurable (Fin.append xs : (Fin 0 → X) → _) :=
      (measurable_append n 0).comp measurable_prodMk_left
    have hz (xs : Fin n → X) :
        (blackwellMacQueen (α + n) (P xs) 0).map (Fin.append xs) = Measure.dirac xs := by
      rw [blackwellMacQueen, Measure.map_dirac' (ha xs)]
      change Measure.dirac (Fin.append xs Fin.elim0) = Measure.dirac xs
      rw [Fin.append_elim0, Fin.cast_refl, Function.comp_id]
    change blackwellMacQueen α H n = (blackwellMacQueen α H n).bind fun xs ↦
      (blackwellMacQueen (α + n) (P xs) 0).map (Fin.append xs)
    simp only [hz, Measure.bind_dirac]
  | succ m ih =>
    let g (z : Fin (n + m) → X) :=
      (polyaUrnPredictive α H z).map (Fin.snoc (α := fun _ ↦ X) z)
    have hg : Measurable g := measurable_urnStep hα H _
    have ha (xs : Fin n → X) : Measurable (Fin.append xs : (Fin m → X) → _) :=
      (measurable_append n m).comp measurable_prodMk_left
    have hb (xs : Fin n → X) : Measurable (Fin.append xs : (Fin (m + 1) → X) → _) :=
      (measurable_append n (m + 1)).comp measurable_prodMk_left
    have hk := measurable_paramMap (measurable_blackwellMacQueen hP hn m) (measurable_append n m)
    change (blackwellMacQueen α H (n + m)).bind g = _
    rw [ih, Measure.bind_bind hk.aemeasurable hg.aemeasurable]
    congr 1
    funext xs
    let q (ys : Fin m → X) :=
      (polyaUrnPredictive (α + n) (P xs) ys).map (Fin.snoc (α := fun _ ↦ X) ys)
    have hq : Measurable q := measurable_urnStep hn (P xs) _
    change ((blackwellMacQueen (α + n) (P xs) m).map (Fin.append xs)).bind g =
      ((blackwellMacQueen (α + n) (P xs) m).bind q).map (Fin.append xs)
    rw [Measure.bind_map (ha xs).aemeasurable hg.aemeasurable,
      Measure.map_bind hq.aemeasurable (hb xs).aemeasurable]
    congr 1
    funext ys
    have hys : Measurable (Fin.snoc (α := fun _ ↦ X) ys) := by
      refine measurable_pi_iff.2 (Fin.lastCases ?_ fun i ↦ ?_)
      · simpa only [Fin.snoc_last] using (show Measurable (fun x : X ↦ x) from measurable_id)
      · simpa only [Fin.snoc_castSucc] using (measurable_const : Measurable fun _ : X ↦ ys i)
    simp only [g, q, polyaUrnPredictive_append hα H, Measure.map_map (hb xs) hys]
    congr 1
    funext x
    exact (Fin.append_snoc xs ys x).symm

private theorem blackwellMacQueen_append_pi (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {n m : ℕ} (A : Fin n → Set X) (D : Fin m → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (hD : ∀ i, MeasurableSet (D i)) :
    blackwellMacQueen α H (n + m) (Set.univ.pi (Fin.append A D)) =
      ∫⁻ xs in Set.univ.pi A,
        blackwellMacQueen (α + n) (polyaUrnPredictive α H xs) m (Set.univ.pi D)
        ∂blackwellMacQueen α H n := by
  have hn : 0 < α + (n : ℝ) := by positivity
  let _ (xs : Fin n → X) := isProbabilityMeasure_polyaUrnPredictive hα (H := H) xs
  let _ (xs : Fin n → X) := isProbabilityMeasure_blackwellMacQueen hn (polyaUrnPredictive α H xs) m
  have hAD : MeasurableSet (Set.univ.pi (Fin.append A D)) :=
    MeasurableSet.univ_pi (Fin.addCases (fun i ↦ by simpa only [Fin.append_left] using hA i)
      (fun i ↦ by simpa only [Fin.append_right] using hD i))
  have hK := measurable_blackwellMacQueen (measurable_polyaUrnPredictive α H n) hn m
  rw [blackwellMacQueen_append α hα H n m,
    Measure.bind_apply hAD (measurable_paramMap hK (measurable_append n m)).aemeasurable,
    ← lintegral_indicator (MeasurableSet.univ_pi hA)]
  refine lintegral_congr fun xs ↦ ?_
  have hm : Measurable (Fin.append xs : (Fin m → X) → _) :=
    (measurable_append n m).comp measurable_prodMk_left
  change ((blackwellMacQueen (α + n) (polyaUrnPredictive α H xs) m).map (Fin.append xs))
    (Set.univ.pi (Fin.append A D)) = _
  rw [Measure.map_apply hm hAD]
  have hmem (ys : Fin m → X) : Fin.append xs ys ∈ Set.univ.pi (Fin.append A D) ↔
      xs ∈ Set.univ.pi A ∧ ys ∈ Set.univ.pi D := by
    simp only [Set.mem_univ_pi]
    constructor
    · exact fun h ↦ ⟨fun i ↦ by simpa only [Fin.append_left] using h (Fin.castAdd m i),
        fun i ↦ by simpa only [Fin.append_right] using h (Fin.natAdd n i)⟩
    · rintro ⟨hx, hy⟩
      exact Fin.addCases (fun i ↦ by simpa only [Fin.append_left] using hx i)
        (fun i ↦ by simpa only [Fin.append_right] using hy i)
  by_cases hx : xs ∈ Set.univ.pi A
  · rw [Set.indicator_of_mem hx]
    congr 1
    ext ys
    simp [Set.mem_preimage, hmem, hx]
  · rw [Set.indicator_of_notMem hx]
    have he : Fin.append xs ⁻¹' Set.univ.pi (Fin.append A D) = ∅ := by
      ext ys
      simp [Set.mem_preimage, hmem, hx]
    rw [he, measure_empty]

private noncomputable def integralOnCompact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ] :
    C(K, ℝ) →L[ℝ] ℝ :=
  let e := ContinuousMap.equivBoundedOfCompact K ℝ
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ integral_add ((e f).integrable μ) ((e g).integrable μ)
      map_smul' := fun r f ↦ integral_smul r (⇑f) }
    (μ.real Set.univ) fun f ↦ (e f).norm_integral_le_mul_norm μ

-- The coordinate monomials span a dense subalgebra of the continuous functions on a finite cube.
private theorem eq_of_cube_moments {ι : Type*} [Finite ι]
    {μ ν : Measure (ι → Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ {m : ℕ} (w : Fin m → ι),
      (∫⁻ x, ∏ j, ENNReal.ofReal (x (w j)).1 ∂μ) =
        ∫⁻ x, ∏ j, ENNReal.ofReal (x (w j)).1 ∂ν) : μ = ν := by
  let K := ι → Set.Icc (0 : ℝ) 1
  let c (i : ι) : C(K, ℝ) := ⟨fun x ↦ (x i).1, continuous_subtype_val.comp (continuous_apply i)⟩
  let A := Algebra.adjoin ℝ (Set.range c)
  let L := integralOnCompact μ - integralOnCompact ν
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, (x i).1 = (y i).1 from
      fun h ↦ hxy (funext fun i ↦ Subtype.ext (h i)))
    have hi' : c i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    exact ⟨c i, ⟨c i, hi', rfl⟩, hi⟩
  have hzero (m : ℕ) (w : Fin m → ι) : L (∏ j, c (w j)) = 0 := by
    let f : C(K, ℝ) := ∏ j, c (w j)
    have hf (x : K) : 0 ≤ f x := by
      simp only [f, ContinuousMap.prod_apply]
      exact Finset.prod_nonneg fun j _ ↦ (x (w j)).2.1
    have hprod (x : K) : ENNReal.ofReal (f x) = ∏ j, ENNReal.ofReal (x (w j)).1 := by
      simp only [f, ContinuousMap.prod_apply]
      exact ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (x (w j)).2.1
    change (∫ x, f x ∂μ) - (∫ x, f x ∂ν) = 0
    rw [sub_eq_zero,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf)
        f.continuous.measurable.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf)
        f.continuous.measurable.aestronglyMeasurable]
    simpa only [hprod] using congrArg ENNReal.toReal (hm w)
  have hspan : A.toSubmodule ≤ LinearMap.ker L.toLinearMap := by
    apply (Algebra.adjoin_toSubmodule_le ℝ).2
    intro f hf
    have hw : ∃ (m : ℕ) (w : Fin m → ι), f = ∏ j, c (w j) := by
      induction hf using Submonoid.closure_induction_left with
      | one => exact ⟨0, Fin.elim0, by simp⟩
      | mul_left _ hg _ _ ih =>
        obtain ⟨i, rfl⟩ := hg
        obtain ⟨m, w, rfl⟩ := ih
        exact ⟨m + 1, Fin.snoc w i, by simp [Fin.prod_univ_castSucc, mul_comm]⟩
    obtain ⟨m, w, rfl⟩ := hw
    exact hzero m w
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply sub_eq_zero.mp
  change L f.toContinuousMap = 0
  exact closure_minimal (fun g hg ↦ hspan hg) (isClosed_eq L.continuous continuous_const)
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hsep f.toContinuousMap)

private theorem eq_of_measure_moments {μ ν : Measure (Measure X)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ∀ᵐ p ∂μ, p Set.univ = 1)
    (hν : ∀ᵐ p ∂ν, p Set.univ = 1)
    (hm : ∀ {m : ℕ} (D : Fin m → Set X), (∀ i, MeasurableSet (D i)) →
      (∫⁻ p, ∏ i, p (D i) ∂μ) = ∫⁻ p, ∏ i, p (D i) ∂ν) : μ = ν := by
  let J := {B : Set X // MeasurableSet B}
  let ev (p : Measure X) (j : J) := p j.1
  have hev : Measurable ev := measurable_pi_iff.2 fun j ↦ Measure.measurable_coe j.2
  have hmass : μ Set.univ = ν Set.univ := by
    simpa using hm (m := 0) Fin.elim0 (fun j ↦ j.elim0)
  have hmap : μ.map ev = ν.map ev := by
    refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders ?_ ?_
    · intro T hT
      obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders T).1 hT
      let E (p : Measure X) (i : s) : Set.Icc (0 : ℝ) 1 :=
        ⟨(min (ev p i) 1).toReal, ENNReal.toReal_nonneg, by
          simpa only [ENNReal.toReal_one] using
            ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right _ _)⟩
      let F (x : s → Set.Icc (0 : ℝ) 1) (i : s) := ENNReal.ofReal (x i).1
      have hE : Measurable E := measurable_pi_iff.2 fun i ↦
        (((Measure.measurable_coe i.1.2).min measurable_const).ennreal_toReal).subtype_mk
      have hF : Measurable F := measurable_pi_iff.2 fun i ↦
        ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp (measurable_pi_apply i))
      have hFE {ρ : Measure (Measure X)} (hρ : ∀ᵐ p ∂ρ, p Set.univ = 1) :
          F ∘ E =ᵐ[ρ] fun p ↦ s.restrict (ev p) := by
        filter_upwards [hρ] with p hp
        funext i
        have hi : ev p i ≤ 1 := hp ▸ measure_mono (Set.subset_univ _)
        change ENNReal.ofReal ((min (ev p i) 1).toReal) = ev p i
        rw [min_eq_left hi, ENNReal.ofReal_toReal (hi.trans_lt ENNReal.one_lt_top).ne]
      have hc : μ.map E = ν.map E := by
        apply eq_of_cube_moments
        intro m w
        have hmeas : Measurable fun x : s → Set.Icc (0 : ℝ) 1 ↦ ∏ j, F x (w j) :=
          Finset.measurable_fun_prod _ fun j _ ↦ (measurable_pi_apply (w j)).comp hF
        rw [lintegral_map hmeas hE, lintegral_map hmeas hE]
        refine (lintegral_congr_ae ?_).trans ((hm (fun j ↦ (w j).1.1) fun j ↦ (w j).1.2).trans
          (lintegral_congr_ae ?_).symm)
        · filter_upwards [hFE hμ] with p hp
          exact Finset.prod_congr rfl fun j _ ↦ congrFun hp (w j)
        · filter_upwards [hFE hν] with p hp
          exact Finset.prod_congr rfl fun j _ ↦ congrFun hp (w j)
      have heq : μ.map (fun p ↦ s.restrict (ev p)) = ν.map (fun p ↦ s.restrict (ev p)) := by
        rw [← Measure.map_congr (hFE hμ), ← Measure.map_congr (hFE hν),
          ← Measure.map_map hF hE, ← Measure.map_map hF hE, hc]
      have hr : Measurable (s.restrict : (J → ℝ≥0∞) → s → ℝ≥0∞) := measurable_restrict s
      change μ.map (s.restrict ∘ ev) = ν.map (s.restrict ∘ ev) at heq
      rw [← Measure.map_map hr hev, ← Measure.map_map hr hev] at heq
      simpa only [Measure.map_apply hr hB, cylinder] using
        congrArg (fun (ρ : Measure (s → ℝ≥0∞)) ↦ ρ B) heq
    · simpa only [Measure.map_apply hev MeasurableSet.univ, Set.preimage_univ] using hmass
  have hspace : (MeasurableSpace.pi (X := fun _ : J ↦ ℝ≥0∞)).comap ev =
      Measure.instMeasurableSpace := by
    refine le_antisymm (measurable_iff_comap_le.1 hev) ?_
    rw [Measure.instMeasurableSpace, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    have hborel : ENNReal.measurableSpace = borel ℝ≥0∞ := BorelSpace.measurable_eq
    simp only [hborel, MeasurableSpace.comap_comp, Function.comp_def]
    exact iSup₂_le fun B hB ↦ le_iSup
      (fun j : J ↦ (borel ℝ≥0∞).comap (fun p : Measure X ↦ ev p j)) ⟨B, hB⟩
  ext T hT
  change MeasurableSet[Measure.instMeasurableSpace] T at hT
  rw [← hspace, MeasurableSpace.measurableSet_comap] at hT
  obtain ⟨B, hB, rfl⟩ := hT
  simpa only [Measure.map_apply hev hB] using congrArg (fun ρ : Measure (J → ℝ≥0∞) ↦ ρ B) hmap

private theorem ae_dirichletProcess_probability (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] : ∀ᵐ p ∂dirichletProcess α hα H, p Set.univ = 1 := by
  rw [dirichletProcess, ae_map_iff measurable_stickBreakingMeasure.aemeasurable
    (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const)]
  exact (StickBreakingProcess.isDirichlet_sethuraman α hα H).ae_isProbabilityMeasure_G.mono
    fun _ h ↦ h.measure_univ

public section

/-- **Ferguson's conjugacy** (Ferguson 1973, Theorem 1): given `n` observations `xs` from
`G ∼ DP(α, H)`, the posterior of `G` is `DP(α + n, (α H + ∑ᵢ δ_{xsᵢ}) / (α + n))`. Stated as
the disintegration `P(G ∈ S, X₀ ∈ A₀, …) = ∫_{∏ Aᵢ} DP(α + n, posterior base)(S) dP(xs)` over
the urn law of the observations. -/
theorem setLIntegral_dirichletProcess_prod (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {n : ℕ} (A : Fin n → Set X) (hA : ∀ i, MeasurableSet (A i))
    {S : Set (Measure X)} (hS : MeasurableSet S) :
    ∫⁻ ν in S, ∏ i, ν (A i) ∂dirichletProcess α hα H =
      ∫⁻ xs in Set.univ.pi A,
        (haveI := isProbabilityMeasure_polyaUrnPredictive hα (H := H) xs;
          dirichletProcess (α + n) (add_pos_of_pos_of_nonneg hα n.cast_nonneg)
            (polyaUrnPredictive α H xs)) S ∂blackwellMacQueen α H n := by
  let P := polyaUrnPredictive α H (n := n)
  let _ (xs : Fin n → X) : IsProbabilityMeasure (P xs) :=
    isProbabilityMeasure_polyaUrnPredictive hα (H := H) xs
  have hn : 0 < α + (n : ℝ) := by positivity
  let K (xs : Fin n → X) := dirichletProcess (α + n) hn (P xs)
  have hK : Measurable K := measurable_dirichletProcess (measurable_polyaUrnPredictive α H n) _ hn
  let π := dirichletProcess α hα H
  let f (p : Measure X) := ∏ i, p (A i)
  have hf : Measurable f := Finset.measurable_fun_prod _ fun i _ ↦ Measure.measurable_coe (hA i)
  let τ := (blackwellMacQueen α H n).restrict (Set.univ.pi A)
  let L := π.withDensity f
  let R := τ.bind K
  have := isProbabilityMeasure_blackwellMacQueen hα H n
  have hL : ∀ᵐ p ∂L, p Set.univ = 1 :=
    (withDensity_absolutelyContinuous π f).ae_le (ae_dirichletProcess_probability α hα H)
  have hR : ∀ᵐ p ∂R, p Set.univ = 1 := by
    have hbad : MeasurableSet {p : Measure X | ¬p Set.univ = 1} :=
      (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const).compl
    rw [ae_iff]
    change τ.bind K {p | ¬p Set.univ = 1} = 0
    rw [Measure.bind_apply hbad hK.aemeasurable]
    have hzero (xs : Fin n → X) : K xs {p | ¬p Set.univ = 1} = 0 :=
      ae_iff.1 (ae_dirichletProcess_probability _ hn (P xs))
    simp only [hzero, lintegral_zero]
  have : IsFiniteMeasure L := ⟨by
    change π.withDensity f Set.univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_dirichletProcess_prod α hα H A hA).trans_lt (measure_lt_top _ _)⟩
  have : IsFiniteMeasure R := ⟨by
    change τ.bind K Set.univ < ∞
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    simp only [K, measure_univ, lintegral_const, one_mul]
    exact measure_lt_top _ _⟩
  have hLR : L = R := by
    apply eq_of_measure_moments hL hR
    intro m D hD
    have hd : Measurable fun p : Measure X ↦ ∏ i, p (D i) :=
      Finset.measurable_fun_prod _ fun i _ ↦ Measure.measurable_coe (hD i)
    have hAD : ∀ i, MeasurableSet (Fin.append A D i) :=
      Fin.addCases (fun i ↦ by simpa only [Fin.append_left] using hA i)
        (fun i ↦ by simpa only [Fin.append_right] using hD i)
    change (∫⁻ p, ∏ i, p (D i) ∂π.withDensity f) = ∫⁻ p, ∏ i, p (D i) ∂τ.bind K
    rw [lintegral_withDensity_eq_lintegral_mul _ hf hd,
      Measure.lintegral_bind hK.aemeasurable hd.aemeasurable]
    simp_rw [K, lintegral_dirichletProcess_prod _ hn _ D hD]
    change (∫⁻ p, f p * (∏ i, p (D i)) ∂π) = _
    rw [← blackwellMacQueen_append_pi α hα H A D hA hD,
      ← lintegral_dirichletProcess_prod α hα H _ hAD]
    congr 1
    funext p
    simp only [f, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  simpa only [L, R, τ, withDensity_apply _ hS, Measure.bind_apply hS hK.aemeasurable] using
    congrArg (fun ρ : Measure (Measure X) ↦ ρ S) hLR

end

end ProbabilityTheory
