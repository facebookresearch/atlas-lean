/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20
import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Preprocessing
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The hybrid virtual objective during a pass of DIMINISH

Jin, Lu, Qi, Tang and Xiao, *Tight Approximation Ratio of Anonymous Pricing*,
arXiv:1811.00763, §5.5, Lemma 20. The integrals are the hybrid objective of Program (P1),
not a separately defined mechanism-level optimal-revenue benchmark. In the region between
the new and old cutoffs, the true continuum penalty has a CDF product as a multiplier.
Bounding that product by one suffices for the implication from (E1). There is no need
for that product to equal one on the intervening interval.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant RevenueCurveLaw

/-- For a finite buyer set `s` and revenue curves `r i`, the left virtual-CDF product `∏ i ∈ s,
virtualCDF (r i) x` at `x`. -/
noncomputable def hybridCDFProduct {ι : Type*} (s : Finset ι) (r : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∏ i ∈ s, virtualCDF (r i) x

/-- For a finite buyer set `s`, revenue curves `r i`, and cutoff `γ`, the hybrid Program (P1)
virtual-surplus objective `2 + ∫ x in Ioi 1, (1 - hybridCDFProduct s r x * Real.exp (-Q (max x
γ)))`. -/
noncomputable def hybridP1Objective {ι : Type*} (s : Finset ι) (r : ι → ℝ → ℝ)
    (γ : ℝ) : ℝ :=
  2 + ∫ x in Ioi (1 : ℝ), (1 - hybridCDFProduct s r x * Real.exp (-Q (max x γ)))

private theorem hybridCDFProduct_mem {ι : Type*} (s : Finset ι) (r : ι → ℝ → ℝ) (x : ℝ) :
    hybridCDFProduct s r x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => virtualCDF_nonneg (r i) x),
    Finset.prod_le_one₀ (fun i _ => virtualCDF_nonneg (r i) x)
      (fun i _ => show virtualCDF (r i) x ≤ 1 from measureReal_le_one)⟩

private theorem measurable_hybridCDFProduct {ι : Type*} (s : Finset ι) (r : ι → ℝ → ℝ) :
    Measurable (hybridCDFProduct s r) :=
  Finset.measurable_prod s fun i _ => (virtualCDF_monotone (r i)).measurable

/-- For any finite buyer set `s`, cutoff `γ`, and revenue curves `r i` that are concave and
continuous on `[0, 1]` for all `i ∈ s`, the hybrid integrand `fun x => 1 - hybridCDFProduct s r
x * Real.exp (-Q (max x γ))` is integrable on `(1, ∞)`. -/
theorem integrableOn_hybridP1Integrand {ι : Type*} (s : Finset ι) (r : ι → ℝ → ℝ) (γ : ℝ)
    (hr : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (r i))
    (hc : ∀ i ∈ s, ContinuousOn (r i) (Icc 0 1)) :
    IntegrableOn (fun x => 1 - hybridCDFProduct s r x * Real.exp (-Q (max x γ))) (Ioi 1) := by
  let e (x : ℝ) := Real.exp (-Q (max x γ))
  let C := hybridCDFProduct s r
  have hE : IntegrableOn (fun x => 1 - e x) (Ioi 1) := integrableOn_contIntegrand γ
  have hme : AEStronglyMeasurable e (volume.restrict (Ioi (1 : ℝ))) := by
    have h1 : AEStronglyMeasurable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Ioi (1 : ℝ))) := aestronglyMeasurable_const
    refine (h1.sub hE.aestronglyMeasurable).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, sub_sub_cancel]
  have hme' : AEStronglyMeasurable (fun x => 1 - C x * e x)
      (volume.restrict (Ioi (1 : ℝ))) :=
    aestronglyMeasurable_const.sub ((measurable_hybridCDFProduct s r).aestronglyMeasurable.mul hme)
  have htail (i : ι) (hi : i ∈ s) :
      IntegrableOn (fun x => 1 - virtualCDF (r i) x) (Ioi 1) := by
    refine ((integrableOn_virtualLaw_real_Ici (hr i hi) (hc i hi)).mono_set ?_).congr_fun
      (fun x _ => ?_) measurableSet_Ioi
    · exact Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num)
    · unfold virtualCDF
      rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ, sub_sub_cancel]
  refine (hE.add (integrable_finsetSum s htail)).mono' hme' ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  have hC := hybridCDFProduct_mem s r x
  have he0 : 0 ≤ e x := (Real.exp_pos _).le
  have he1 : e x ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (Q_pos (lt_of_lt_of_le hx (le_max_left _ _))).le
  have hnn : 0 ≤ 1 - C x * e x :=
    sub_nonneg.mpr ((mul_le_of_le_one_left he0 hC.2).trans he1)
  change ‖1 - C x * e x‖ ≤ (1 - e x) + ∑ i ∈ s, (1 - virtualCDF (r i) x)
  rw [Real.norm_of_nonneg hnn]
  have hsum : 1 - C x ≤ ∑ i ∈ s, (1 - virtualCDF (r i) x) := by
    have hcancel (i : ι) : 1 - (1 - virtualCDF (r i) x) = virtualCDF (r i) x := by ring
    change 1 - ∏ i ∈ s, virtualCDF (r i) x ≤ _
    simpa only [hcancel] using SingleItemPricing.one_sub_prod_one_sub_le_sum s
      (t := fun i => 1 - virtualCDF (r i) x) (fun i _ => sub_nonneg.mpr measureReal_le_one)
      (fun i _ => sub_le_self _ (virtualCDF_nonneg (r i) x))
  calc
    1 - C x * e x ≤ (1 - e x) + (1 - C x) := by
      have hC1 : C x ≤ 1 := hC.2
      nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (sub_nonneg.mpr he1)]
    _ ≤ _ := by linarith only [hsum]

private theorem hybridCDFProduct_erase {ι : Type*} [DecidableEq ι] {s : Finset ι} {k : ι}
    (hk : k ∈ s) (r : ι → ℝ → ℝ) (x : ℝ) :
    hybridCDFProduct s r x = hybridCDFProduct (s.erase k) r x * virtualCDF (r k) x := by
  unfold hybridCDFProduct
  rw [mul_comm]
  exact (Finset.mul_prod_erase s (fun i => virtualCDF (r i) x) hk).symm

private theorem integral_Ioi_split {f : ℝ → ℝ} {b : ℝ} (hb : 1 ≤ b)
    (hf : IntegrableOn f (Ioi 1)) :
    ∫ x in Ioi (1 : ℝ), f x = (∫ x in (1 : ℝ)..b, f x) + ∫ x in Ioi b, f x := by
  have hd : Disjoint (Ioc (1 : ℝ) b) (Ioi b) :=
    Set.disjoint_left.2 fun x hx hy => (not_lt_of_ge hx.2) hy
  rw [intervalIntegral.integral_of_le hb, ← Ioc_union_Ioi_eq_Ioi hb,
    setIntegral_union hd measurableSet_Ioi]
  · exact hf.mono_set fun _ hx => hx.1
  · exact hf.mono_set (Ioi_subset_Ioi hb)

private theorem cdf_mul_intervalIntegrable {ι : Type*} (s : Finset ι) (r : ι → ℝ → ℝ)
    (c a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun x => hybridCDFProduct s r x * c) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  refine Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc])
    ((measurable_hybridCDFProduct s r).mul_const c).aestronglyMeasurable
    (M := |c|) (ae_of_all _ fun x => ?_)
  have hx := hybridCDFProduct_mem s r x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_left (abs_nonneg c) hx.2

private theorem continuum_difference_intervalIntegrable {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => Real.exp (-Q x) - Real.exp (-Q a)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  have hi : IntegrableOn integrand (Ioc a b) :=
    integrableOn_integrand.mono_set fun _ hx => ha.trans_lt hx.1
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a b) :=
    integrableOn_const (by simp [Real.volume_Ioc]) (by simp)
  have he : IntegrableOn (fun _ : ℝ => Real.exp (-Q a)) (Ioc a b) :=
    integrableOn_const (by simp [Real.volume_Ioc]) (by simp)
  refine ((h1.sub hi).sub he).congr_fun (fun x _ => ?_) measurableSet_Ioc
  simp only [Pi.sub_apply, integrand, sub_sub_cancel]

/-- **One-step hybrid objective monotonicity from (E1).** Let `k ∈ s` and `1 < γ' ≤ γ`. Suppose
the old curves `r i` and new curves `r' i` are concave and continuous on `[0, 1]` for every `i ∈
s`, `r' i = r i` for `i ≠ k`, `virtualCDF (r k) x = virtualCDF (r' k) x` for all `x > γ`, and
inequality (E1) holds: `∫ x in γ'..γ, (exp (-Q x) - exp (-Q γ')) ≤ ∫ x in 1..γ, hybridCDFProduct
(s.erase k) r x * (virtualCDF (r k) x * exp (-Q γ) - virtualCDF (r' k) x * exp (-Q γ'))`. Then
`hybridP1Objective s r γ ≤ hybridP1Objective s r' γ'`. -/
theorem hybridP1Objective_le_of_E1 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {k : ι} (hk : k ∈ s) {r r' : ι → ℝ → ℝ} {γ γ' : ℝ}
    (hγ' : 1 < γ') (hcut : γ' ≤ γ)
    (hr : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (r i))
    (hc : ∀ i ∈ s, ContinuousOn (r i) (Icc 0 1))
    (hr' : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (r' i))
    (hc' : ∀ i ∈ s, ContinuousOn (r' i) (Icc 0 1))
    (hother : ∀ i ∈ s.erase k, r' i = r i)
    (htail : ∀ x > γ, virtualCDF (r k) x = virtualCDF (r' k) x)
    (hE1 : (∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ'))) ≤
      ∫ x in (1 : ℝ)..γ, hybridCDFProduct (s.erase k) r x *
        (virtualCDF (r k) x * Real.exp (-Q γ) -
          virtualCDF (r' k) x * Real.exp (-Q γ'))) :
    hybridP1Objective s r γ ≤ hybridP1Objective s r' γ' := by
  let A := hybridCDFProduct s r
  let B := hybridCDFProduct s r'
  let e (x : ℝ) := Real.exp (-Q x)
  let U (x : ℝ) := A x * e γ - B x * e γ'
  let K (x : ℝ) := e x - e γ'
  let f (x : ℝ) := 1 - A x * e (max x γ)
  let g (x : ℝ) := 1 - B x * e (max x γ')
  let H (x : ℝ) := g x - f x
  have hγ : 1 ≤ γ := hγ'.le.trans hcut
  have hd : hybridCDFProduct (s.erase k) r' = hybridCDFProduct (s.erase k) r := by
    funext x
    unfold hybridCDFProduct
    exact Finset.prod_congr rfl fun i hi => by rw [hother i hi]
  have hprod (x : ℝ) : B x = hybridCDFProduct (s.erase k) r x * virtualCDF (r' k) x := by
    change hybridCDFProduct s r' x = _
    rw [hybridCDFProduct_erase hk, hd]
  have hU (x : ℝ) : U x = hybridCDFProduct (s.erase k) r x *
      (virtualCDF (r k) x * e γ - virtualCDF (r' k) x * e γ') := by
    change hybridCDFProduct s r x * e γ - B x * e γ' = _
    rw [hybridCDFProduct_erase hk, hprod]
    ring
  have hE : (∫ x in γ'..γ, K x) ≤ ∫ x in (1 : ℝ)..γ, U x := by
    have h := intervalIntegral.integral_congr (μ := volume) (a := 1) (b := γ)
      (fun x _ => hU x)
    rw [h]
    exact hE1
  have hf : IntegrableOn f (Ioi 1) := integrableOn_hybridP1Integrand s r γ hr hc
  have hg : IntegrableOn g (Ioi 1) := integrableOn_hybridP1Integrand s r' γ' hr' hc'
  have hH : IntegrableOn H (Ioi 1) := hg.sub hf
  have htail0 : (∫ x in Ioi γ, H x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hAB : A x = B x := by
      change hybridCDFProduct s r x = B x
      rw [hybridCDFProduct_erase hk, hprod, htail x hx]
    change (1 - B x * e (max x γ')) - (1 - A x * e (max x γ)) = 0
    rw [max_eq_left (hcut.trans hx.le), max_eq_left hx.le, hAB, sub_self]
  have hUi {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable U volume a b :=
    (cdf_mul_intervalIntegrable s r (e γ) a b hab).sub
      (cdf_mul_intervalIntegrable s r' (e γ') a b hab)
  have hHi {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : IntervalIntegrable H volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hH.mono_set fun _ hx => ha.trans_lt hx.1)
  have hLo : (∫ x in (1 : ℝ)..γ', U x) = ∫ x in (1 : ℝ)..γ', H x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hγ'.le]
    intro x hx
    change A x * e γ - B x * e γ' =
      (1 - B x * e (max x γ')) - (1 - A x * e (max x γ))
    rw [max_eq_right hx.2, max_eq_right (hx.2.trans hcut)]
    ring
  have hKi : IntervalIntegrable K volume γ' γ :=
    continuum_difference_intervalIntegrable hγ'.le hcut
  have hMid : (∫ x in γ'..γ, U x) - (∫ x in γ'..γ, K x) ≤ ∫ x in γ'..γ, H x := by
    rw [← intervalIntegral.integral_sub (hUi hcut) hKi]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hcut ((hUi hcut).sub hKi)
      (hHi hγ'.le hcut) fun x hx => ?_
    have hK : 0 ≤ K x := by
      change 0 ≤ Real.exp (-Q x) - Real.exp (-Q γ')
      refine sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg ?_))
      exact strictAntiOn_Q.antitoneOn hγ' (hγ'.trans hx.1) hx.1.le
    have hb : B x ≤ 1 := (hybridCDFProduct_mem s r' x).2
    change (A x * e γ - B x * e γ') - (e x - e γ') ≤
      (1 - B x * e (max x γ')) - (1 - A x * e (max x γ))
    rw [max_eq_left hx.1.le, max_eq_right hx.2.le]
    change 0 ≤ e x - e γ' at hK
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) hK]
  have hUiSplit := intervalIntegral.integral_add_adjacent_intervals (hUi hγ'.le) (hUi hcut)
  have hHiSplit := intervalIntegral.integral_add_adjacent_intervals
    (hHi le_rfl hγ'.le) (hHi hγ'.le hcut)
  have hp : 0 ≤ ∫ x in (1 : ℝ)..γ, H x := by linarith
  have hnonneg : 0 ≤ ∫ x in Ioi (1 : ℝ), H x := by
    rw [integral_Ioi_split hγ hH, htail0, add_zero]
    exact hp
  change 2 + (∫ x in Ioi (1 : ℝ), f x) ≤ 2 + ∫ x in Ioi (1 : ℝ), g x
  change 0 ≤ ∫ x in Ioi (1 : ℝ), g x - f x at hnonneg
  rw [integral_sub hg hf] at hnonneg
  linarith

/-- A zero share leaves the objective unchanged when the buyer is left unchanged.
For cutoffs above one, equality of their potentials forces equality of the cutoffs. -/
theorem hybridP1Objective_zeroShare {ι : Type*} (s : Finset ι) (r : ι → ℝ → ℝ)
    {γ γ' : ℝ} (hγ' : 1 < γ') (hcut : γ' ≤ γ) (hR : R γ' = R γ) :
    hybridP1Objective s r γ = hybridP1Objective s r γ' := by
  have he : γ' = γ := by
    rcases eq_or_lt_of_le hcut with h | h
    · exact h
    · exact (ne_of_gt (strictAntiOn_R hγ' (hγ'.trans h) h) hR).elim
  rw [he]

/-- **Full-pass hybrid objective monotonicity.** For stages `0, …, n` with `1 < γ k`, `γ (k + 1)
≤ γ k`, every curve `r k i` concave and continuous on `[0, 1]`, only buyer `k` changing at step
`k : Fin n`, `virtualCDF (r k k) x = virtualCDF (r (k + 1) k) x` for all `x > γ k`, and
inequality (E1) holding at each step `k : Fin n`, the hybrid objective does not decrease over
the pass: `hybridP1Objective Finset.univ (r 0) (γ 0) ≤ hybridP1Objective Finset.univ (r n) (γ
n)`. -/
theorem hybridP1Objective_le_after_pass {n : ℕ} (r : ℕ → Fin n → ℝ → ℝ) (γ : ℕ → ℝ)
    (hγ : ∀ k ≤ n, 1 < γ k)
    (hcut : ∀ k < n, γ (k + 1) ≤ γ k)
    (hr : ∀ k ≤ n, ∀ i, ConcaveOn ℝ (Icc 0 1) (r k i))
    (hc : ∀ k ≤ n, ∀ i, ContinuousOn (r k i) (Icc 0 1))
    (hother : ∀ k : Fin n, ∀ i, i ≠ k → r (k.val + 1) i = r k.val i)
    (htail : ∀ k : Fin n, ∀ x > γ k.val,
      virtualCDF (r k.val k) x = virtualCDF (r (k.val + 1) k) x)
    (hE1 : ∀ k : Fin n,
      (∫ x in γ (k.val + 1)..γ k.val, (Real.exp (-Q x) - Real.exp (-Q (γ (k.val + 1))))) ≤
        ∫ x in (1 : ℝ)..γ k.val, hybridCDFProduct (Finset.univ.erase k) (r k.val) x *
          (virtualCDF (r k.val k) x * Real.exp (-Q (γ k.val)) -
            virtualCDF (r (k.val + 1) k) x * Real.exp (-Q (γ (k.val + 1))))) :
    hybridP1Objective Finset.univ (r 0) (γ 0) ≤ hybridP1Objective Finset.univ (r n) (γ n) := by
  have pass (m : ℕ) (hm : m ≤ n) :
      hybridP1Objective Finset.univ (r 0) (γ 0) ≤
        hybridP1Objective Finset.univ (r m) (γ m) := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hlt : m < n := Nat.lt_of_succ_le hm
      let k : Fin n := ⟨m, hlt⟩
      refine (ih hlt.le).trans ?_
      exact hybridP1Objective_le_of_E1 Finset.univ (k := k) (Finset.mem_univ k)
        (hγ _ hm) (hcut m hlt) (fun i _ => hr m hlt.le i) (fun i _ => hc m hlt.le i)
        (fun i _ => hr _ hm i) (fun i _ => hc _ hm i)
        (fun i hi => hother k i (Finset.ne_of_mem_erase hi)) (htail k) (hE1 k)
  exact pass n le_rfl

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
