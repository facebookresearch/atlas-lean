/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Robot forward dynamics as a control-affine system

Inverting the mass matrix gives the acceleration and separates the drift from the applied torque.
At torque jumps we use the integral equation: the state is continuous even when its derivative is
not. A local Picard contraction and agreement on overlapping intervals give the maximal solution.

## References

* [K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*
  (Chapter 8)][lynchPark2017modernRobotics] gives the mechanical model and the forward acceleration.
  [K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*
  (May 2017 preprint, equations (8.1)–(8.2), p. 271)][lynchPark2017modernRoboticsPreprint]
  gives both equations on one page. The state-space, regularity, solution and equilibrium results
  below are derived here.
-/

open Filter Matrix MeasureTheory Metric Set
open scoped Matrix.Norms.Elementwise Topology NNReal

namespace WantedExt.Physics

-- An increment records integrability as well as the value of the integral.
private def Increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (x : ℝ → E) (s t : ℝ) : Prop :=
  IntervalIntegrable (fun u => F u (x u)) volume s t ∧ x t = x s + ∫ u in s..t, F u (x u)

section IntegralEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E → E}
  {x y : ℝ → E} {s t u : ℝ}

private lemma Increment.symm (h : Increment F x s t) : Increment F x t s := by
  refine ⟨h.1.symm, ?_⟩
  rw [intervalIntegral.integral_symm, h.2, add_neg_cancel_right]

private lemma Increment.trans (h : Increment F x s t) (k : Increment F x t u) :
    Increment F x s u := by
  refine ⟨h.1.trans k.1, ?_⟩
  rw [k.2, h.2, add_assoc, intervalIntegral.integral_add_adjacent_intervals h.1 k.1]

private lemma Increment.congr (h : Increment F x s t) (e : EqOn x y (uIcc s t)) :
    Increment F y s t := by
  have eqF : EqOn (fun u => F u (x u)) (fun u => F u (y u)) (uIcc s t) :=
    fun u hu => congrArg (F u) (e hu)
  exact ⟨h.1.congr (eqF.mono uIoc_subset_uIcc), by
    rw [← e left_mem_uIcc, ← e right_mem_uIcc, ← intervalIntegral.integral_congr eqF, h.2]⟩

-- On a short interval the integral operator maps continuous curves in the unit ball back into
-- that ball. The sup metric makes it a contraction, without any continuity assumption in time.
private lemma solveBox [CompleteSpace E] (t₀ a b d : ℝ) (p : E) (ht : t₀ ∈ Icc a b)
    (hd : 0 ≤ d) (hlen : ∀ t ∈ Icc a b, |t - t₀| ≤ d) (L K : ℝ≥0)
    (hL : L * d ≤ 1) (hK : K * d < 1)
    (hm : ∀ z : ℝ → E, Continuous z → AEStronglyMeasurable (fun t => F t (z t)) volume)
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall p 1, ‖F t z‖ ≤ L)
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (F t) (closedBall p 1)) :
    ∃ z : ℝ → E, Continuous z ∧ z t₀ = p ∧ (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Increment F z s t) ∧
      ∀ y : ℝ → E, ContinuousOn y (Icc a b) → MapsTo y (Icc a b) (closedBall p 1) → y t₀ = p →
        (∀ t ∈ Icc a b, Increment F y t₀ t) → EqOn y z (Icc a b) := by
  classical
  let D := Icc a b
  let A := C(D, closedBall p 1)
  have hab := ht.1.trans ht.2
  let extCurve (c : A) (t : ℝ) : E := (c (projIcc a b hab t)).1
  have hc (c : A) : Continuous (extCurve c) :=
    continuous_subtype_val.comp (c.continuous.comp continuous_projIcc)
  let v (c : A) (t : ℝ) := F t (extCurve c t)
  have bound (c : A) (t : ℝ) (ht' : t ∈ D) : ‖v c t‖ ≤ L :=
    hb t ht' _ (c (projIcc a b hab t)).2
  have int (c : A) {s t : ℝ} (hs : s ∈ D) (ht' : t ∈ D) : IntervalIntegrable (v c) volume s t := by
    apply IntegrableOn.intervalIntegrable
    apply (integrableOn_const (C := (L : ℝ)) (s := uIcc s t) (μ := volume)
      (hs := isCompact_uIcc.measure_lt_top.ne)).mono'
      ((hm _ (hc c)).restrict)
    exact (ae_restrict_mem measurableSet_uIcc).mono fun u hu =>
      bound c u (uIcc_subset_Icc hs ht' hu)
  let P (c : A) (t : ℝ) := p + ∫ u in t₀..t, v c u
  have hP (c : A) : ContinuousOn (P c) D := by
    apply continuousOn_const.add
    simpa [uIcc_of_le hab, D] using intervalIntegral.continuousOn_primitive_interval'
      (int c (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)) (Icc_subset_uIcc ht)
  have hball (c : A) {t : ℝ} (ht' : t ∈ D) : P c t ∈ closedBall p 1 := by
    rw [mem_closedBall_iff_norm, show P c t - p = _ from add_sub_cancel_left _ _]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
      bound c u (uIcc_subset_Icc ht ht' (uIoc_subset_uIcc hu))).trans
      ((mul_le_mul_of_nonneg_left (hlen t ht') L.2).trans hL)
  let step (c : A) : A := ⟨fun t => ⟨P c t, hball c t.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp (hP c)).subtype_mk _⟩
  let k : ℝ≥0 := ⟨K * d, mul_nonneg K.2 hd⟩
  have contr : ContractingWith k step := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun c e =>
      (ContinuousMap.dist_le (by positivity)).2 ?_⟩
    intro t
    change dist (P c t) (P e t) ≤ _
    rw [dist_eq_norm, show P c t - P e t = _ from add_sub_add_left_eq_sub _ _ _,
      ← intervalIntegral.integral_sub (int c ht t.2) (int e ht t.2)]
    calc
      _ ≤ ((K : ℝ) * dist c e) * |(t : ℝ) - t₀| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu
        have huD := uIcc_subset_Icc ht t.2 (uIoc_subset_uIcc hu)
        rw [← dist_eq_norm]
        exact ((hl u huD).dist_le_mul _ (c (projIcc a b hab u)).2 _
          (e (projIcc a b hab u)).2).trans (mul_le_mul_of_nonneg_left
            (ContinuousMap.dist_apply_le_dist (f := c) (g := e) (projIcc a b hab u)) K.2)
      _ ≤ ((K : ℝ) * dist c e) * d := by gcongr; exact hlen _ t.2
      _ = k * dist c e := by change _ = ((K : ℝ) * d) * _; ring
  have : CompleteSpace (closedBall p 1) := isClosed_closedBall.completeSpace_coe
  have : Nonempty A := ⟨ContinuousMap.const _ ⟨p, mem_closedBall_self zero_le_one⟩⟩
  let c := contr.fixedPoint step
  have fixed (t : ℝ) (ht' : t ∈ D) : extCurve c t = P c t := by
    simp only [extCurve, projIcc_of_mem _ ht']
    exact congrArg (fun e : A => (e ⟨t, ht'⟩).1)
      (show c = step c from contr.fixedPoint_isFixedPt.symm)
  have hinit : extCurve c t₀ = p := by simp [fixed t₀ ht, P]
  have inc (t : ℝ) (ht' : t ∈ D) : Increment F (extCurve c) t₀ t :=
    ⟨int c ht ht', by rw [hinit]; exact fixed t ht'⟩
  refine ⟨extCurve c, hc c, hinit, fun s hs t ht' => (inc s hs).symm.trans (inc t ht'), ?_⟩
  intro y hy hym hy₀ hyi
  let e : A := ⟨fun t => ⟨y t, hym t.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp hy).subtype_mk _⟩
  have ey : EqOn (extCurve e) y D := fun t ht' => by simp only [extCurve, projIcc_of_mem _ ht']; rfl
  have he : Function.IsFixedPt step e := by
    ext t
    change P e t = y t
    have eqv := intervalIntegral.integral_congr (μ := volume) (a := t₀) (b := (t : ℝ))
      (g := fun u => F u (y u)) (f := v e) fun u hu =>
        congrArg (F u) (ey (uIcc_subset_Icc ht t.2 hu))
    simpa only [P, eqv, hy₀] using (hyi t t.2).2.symm
  have hec : e = c := contr.fixedPoint_unique he
  exact fun t ht' => (ey ht').symm.trans (congrArg (fun c' => extCurve c' t) hec)

-- The time interval can be chosen inside any prescribed neighborhood. This also lets us compare
-- with an existing trajectory by first restricting it to where it stays in the state ball.
private def LocalBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E → E) : Prop :=
  ∀ (t₀ : ℝ) (p : E) (S : Set ℝ), S ∈ 𝓝 t₀ → ∃ a b : ℝ, t₀ ∈ Ioo a b ∧ Icc a b ⊆ S ∧
    ∃ z : ℝ → E, Continuous z ∧ z t₀ = p ∧ (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Increment F z s t) ∧
      ∀ y : ℝ → E, ContinuousOn y (Icc a b) → MapsTo y (Icc a b) (closedBall p 1) → y t₀ = p →
        (∀ t ∈ Icc a b, Increment F y t₀ t) → EqOn y z (Icc a b)

private lemma localBox_of_bounds [CompleteSpace E]
    (hm : ∀ z : ℝ → E, Continuous z → AEStronglyMeasurable (fun t => F t (z t)) volume)
    (hb : ∀ (t : ℝ) (p : E), ∃ L K : ℝ≥0, ∀ᶠ s in 𝓝 t,
      (∀ z ∈ closedBall p 1, ‖F s z‖ ≤ L) ∧ LipschitzOnWith K (F s) (closedBall p 1)) :
    LocalBox F := by
  intro t p S hS
  obtain ⟨L, K, he⟩ := hb t p
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hS he)
  let C : ℝ := L + K + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let d := min r (1 / C)
  have hd : 0 < d := lt_min hr (one_div_pos.mpr hC)
  have hlen (s : ℝ) (hs : s ∈ Icc (t - d) (t + d)) : |s - t| ≤ d :=
    abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have sub (s : ℝ) (hs : s ∈ Icc (t - d) (t + d)) :=
    hsub (show s ∈ closedBall t r from (hlen s hs).trans (min_le_left ..))
  have hCd : C * d ≤ 1 := (le_div_iff₀' hC).mp (min_le_right ..)
  have hLC : (L : ℝ) ≤ C := (le_add_of_nonneg_right K.2).trans (le_add_of_nonneg_right zero_le_one)
  have hKC : (K : ℝ) < C := (le_add_of_nonneg_left L.2).trans_lt (lt_add_one _)
  have ht : t ∈ Ioo (t - d) (t + d) := ⟨by linarith, by linarith⟩
  exact ⟨_, _, ht, fun s hs => (sub s hs).1, solveBox t _ _ d p (Ioo_subset_Icc_self ht)
    hd.le hlen L K ((mul_le_mul_of_nonneg_right hLC hd.le).trans hCd)
    ((mul_lt_mul_of_pos_right hKC hd).trans_le hCd) hm
    (fun s hs => (sub s hs).2.1) (fun s hs => (sub s hs).2.2)⟩

private def IntegralSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ ContinuousOn x I ∧ ∀ s ∈ I, ∀ t ∈ I, Increment F x s t

-- Within the overlap, the equality set is closed by continuity and open by local uniqueness.
private lemma overlap_unique (box : LocalBox F) {I J : Set ℝ} (hx : IntegralSolution F I x)
    (hy : IntegralSolution F J y) {t₀ : ℝ} (ht : t₀ ∈ I ∩ J) (heq : x t₀ = y t₀) :
    EqOn x y (I ∩ J) := by
  let D := I ∩ J
  let A : Set D := {t | x t = y t}
  have hD : IsOpen D := hx.1.inter hy.1
  have : PreconnectedSpace D := Subtype.preconnectedSpace (hx.2.1.inter hy.2.1).isPreconnected
  have hclosed : IsClosed A := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp (hx.2.2.1.mono inter_subset_left))
    (continuousOn_iff_continuous_domRestrict.mp (hy.2.2.1.mono inter_subset_right))
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t (hxy : x t = y t)
    have hxc := hx.2.2.1.continuousAt (hx.1.mem_nhds t.2.1)
    have hyc := hy.2.2.1.continuousAt (hy.1.mem_nhds t.2.2)
    have hball : closedBall (x t) 1 ∈ 𝓝 (x t) := closedBall_mem_nhds _ zero_lt_one
    obtain ⟨a, b, ht', hsub, z, _, _, _, hu⟩ := box t (x t) _
      (inter_mem (hD.mem_nhds t.2) (inter_mem (hxc hball) (hyc (hxy ▸ hball))))
    have hI : Icc a b ⊆ I := fun u h => (hsub h).1.1
    have hJ : Icc a b ⊆ J := fun u h => (hsub h).1.2
    have ex := hu x (hx.2.2.1.mono hI) (fun u h => (hsub h).2.1) rfl
      (fun u h => hx.2.2.2 _ t.2.1 u (hI h))
    have ey := hu y (hy.2.2.1.mono hJ) (fun u h => hxy.symm ▸ (hsub h).2.2) hxy.symm
      (fun u h => hy.2.2.2 _ t.2.2 u (hJ h))
    filter_upwards [continuousAt_subtype_val (Icc_mem_nhds ht'.1 ht'.2)] with u hu'
    exact (ex hu').trans (ey hu').symm
  have allA := IsClopen.eq_univ (s := A) ⟨hclosed, hopen⟩ ⟨⟨t₀, ht⟩, heq⟩
  intro t ht'
  exact (show (⟨t, ht'⟩ : D) ∈ A by rw [allA]; trivial)

private structure Trajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (t₀ : ℝ) (p : E) where
  domain : Set ℝ
  curve : ℝ → E
  solution : IntegralSolution F domain curve
  contains : t₀ ∈ domain
  initial : curve t₀ = p

-- All candidates through the initial state agree. Glue them on the union of their domains;
-- for increments joining different domains, split the integral at the common initial time.
private lemma greatest_solution (box : LocalBox F) (t₀ : ℝ) (p : E) :
    ∃ I x, IntegralSolution F I x ∧ t₀ ∈ I ∧ x t₀ = p ∧
      ∀ J y, IntegralSolution F J y → t₀ ∈ J → y t₀ = p → J ⊆ I ∧ EqOn y x J := by
  classical
  let T := Trajectory F t₀ p
  let U (c : T) := c.domain
  let I := ⋃ c, U c
  let f (c : T) (t : U c) := c.curve t
  have compat (c e : T) (t : ℝ) (hc : t ∈ U c) (he : t ∈ U e) : f c ⟨t, hc⟩ = f e ⟨t, he⟩ :=
    overlap_unique box c.solution e.solution ⟨c.contains, e.contains⟩
      (c.initial.trans e.initial.symm)
      ⟨hc, he⟩
  let x (t : ℝ) := if ht : t ∈ I then iUnionLift U f compat I Subset.rfl ⟨t, ht⟩ else p
  have eqc (c : T) : EqOn x c.curve (U c) := by
    intro t ht
    have hi : t ∈ I := mem_iUnion.mpr ⟨c, ht⟩
    exact (dite_eq_left hi).trans (iUnionLift_of_mem (hf := compat) ⟨t, hi⟩ ht)
  obtain ⟨a, b, ht, _, z, hz, hzp, hzi, _⟩ := box t₀ p univ univ_mem
  let c₀ : T := ⟨Ioo a b, z, ⟨isOpen_Ioo, ordConnected_Ioo, hz.continuousOn,
    fun s hs t ht' => hzi s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht')⟩, ht, hzp⟩
  have hpre : IsPreconnected I := isPreconnected_iUnion ⟨t₀, mem_iInter.mpr fun c => c.contains⟩
    fun c => c.solution.2.1.isPreconnected
  have inc (t : ℝ) (ht : t ∈ I) : Increment F x t₀ t := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp ht
    exact (c.solution.2.2.2 _ c.contains _ hc).congr
      ((eqc c).symm.mono (c.solution.2.1.uIcc_subset c.contains hc))
  refine ⟨I, x, ⟨isOpen_iUnion (fun c => c.solution.1), hpre.ordConnected, ?_,
    fun s hs t ht' => (inc s hs).symm.trans (inc t ht')⟩, mem_iUnion.mpr ⟨c₀, c₀.contains⟩,
    (eqc c₀ c₀.contains).trans c₀.initial, ?_⟩
  · intro t ht'
    obtain ⟨c, hc⟩ := mem_iUnion.mp ht'
    have hU := c.solution.1.mem_nhds hc
    exact ((c.solution.2.2.1.continuousAt hU).congr_of_eventuallyEq
      (mem_of_superset hU fun u hu => eqc c hu)).continuousWithinAt
  · intro J y hJ htJ hyp
    let c : T := ⟨J, y, hJ, htJ, hyp⟩
    exact ⟨subset_iUnion U c, (eqc c).symm⟩

private lemma solution_derivative [CompleteSpace E] {I : Set ℝ} (hx : IntegralSolution F I x)
    (ht : t ∈ I) (hc : ContinuousAt (fun u => F u (x u)) t) : HasDerivAt x (F t (x t)) t := by
  obtain ⟨l, r, hlr, hnh, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hx.1.mem_nhds ht)
  have hle := hlr.1.trans hlr.2
  have inc := hx.2.2.2 l (hsub (left_mem_Icc.mpr hle)) r (hsub (right_mem_Icc.mpr hle))
  have meas : StronglyMeasurableAtFilter (fun u => F u (x u)) (𝓝 t) :=
    ⟨uIcc l r, mem_of_superset hnh Icc_subset_uIcc,
      ((intervalIntegrable_iff').mp inc.1).aestronglyMeasurable⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (a := t) IntervalIntegrable.refl meas hc
  apply (hd.const_add (x t)).congr_of_eventuallyEq
  exact mem_of_superset (hx.1.mem_nhds ht) fun u hu => (hx.2.2.2 t ht u hu).2

end IntegralEquation

section Input

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

-- Local finiteness makes the exceptional set countable and isolated. At an exceptional time
-- the two limiting values and the actual value all enter the local bound.
private lemma input_regular {τ : ℝ → V} {B : Set ℝ} (hB : ∀ a b, (B ∩ Icc a b).Finite)
    (hc : ContinuousOn τ Bᶜ) (hj : ∀ t ∈ B, ∃ l r : V,
      Tendsto τ (𝓝[<] t) (𝓝 l) ∧ Tendsto τ (𝓝[>] t) (𝓝 r)) :
    Measurable τ ∧ ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖τ s‖ ≤ C := by
  have cnt : B.Countable := by
    apply (countable_iUnion fun n : ℕ => (hB (-(n : ℝ)) n).countable).mono
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact mem_iUnion.mpr ⟨n, ht, abs_le.mp hn.le⟩
  refine ⟨hc.measurable_of_countable_compl (by simpa using cnt), ?_⟩
  intro t
  by_cases ht : t ∈ B
  · obtain ⟨l, r, hl, hr⟩ := hj t ht
    refine ⟨max (‖τ t‖) (max (‖l‖ + 1) (‖r‖ + 1)), ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp (hl.norm.eventually_lt_const (lt_add_one _)),
      eventually_nhdsWithin_iff.mp (hr.norm.eventually_lt_const (lt_add_one _))] with s hleft hright
    rcases lt_trichotomy s t with h | rfl | h
    · exact (hleft h).le.trans ((le_max_left ..).trans (le_max_right ..))
    · exact le_max_left ..
    · exact (hright h).le.trans ((le_max_right ..).trans (le_max_right ..))
  · have hnb : Bᶜ ∈ 𝓝 t := by
      filter_upwards [(hB (t - 1) (t + 1)).isClosed.compl_mem_nhds (by simp [ht]),
        Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with s hs hs'
      exact fun h => hs ⟨h, hs'⟩
    exact ⟨‖τ t‖ + 1, ((hc.continuousAt hnb).norm.tendsto.eventually_lt_const
      (lt_add_one _)).mono fun _ hs => hs.le⟩

private lemma input_box [ProperSpace V] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [SecondCountableTopology V] {v : E × V → E} (hv : LocallyLipschitz v) {τ : ℝ → V}
    (hτ : Measurable τ) (hb : ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖τ s‖ ≤ C) :
    LocalBox (fun t x => v (x, τ t)) := by
  apply localBox_of_bounds
  · intro z hz
    exact (hv.continuous.measurable.comp (hz.measurable.prodMk hτ)).aestronglyMeasurable
  intro t p
  obtain ⟨C, hC⟩ := hb t
  have hcomp := (isCompact_closedBall p 1).prod (isCompact_closedBall (0 : V) C)
  obtain ⟨K, hK⟩ := hv.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp
  obtain ⟨L, hL⟩ := hcomp.exists_bound_of_continuousOn hv.continuous.continuousOn
  refine ⟨L.toNNReal, K, ?_⟩
  filter_upwards [hC] with u hu
  have hm : τ u ∈ closedBall 0 C := mem_closedBall_zero_iff.mpr hu
  refine ⟨fun x hx => (hL (x, τ u) ⟨hx, hm⟩).trans (Real.le_coe_toNNReal _),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  simpa [Prod.dist_eq] using hK.dist_le_mul (x, τ u) ⟨hx, hm⟩ (y, τ u) ⟨hy, hm⟩

end Input

-- Treat the mass matrix as an operator: inversion on invertible continuous linear maps is smooth.
private lemma invMass_regular {n : ℕ} (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ContDiff ℝ 1 M) (hp : ∀ q, (M q).PosDef) :
    ContDiff ℝ 1 (fun q => (Matrix.toLin' (M q)⁻¹).toContinuousLinearMap) := by
  let Q := Fin n → ℝ
  let A : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Q →L[ℝ] Q) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have hu (q) := (M q).isUnit_iff_isUnit_det.mp (hp q).isUnit
  let e (q) : Q ≃L[ℝ] Q := (Matrix.toLin'OfInv ((M q).nonsing_inv_mul (hu q))
    ((M q).mul_nonsing_inv (hu q))).toContinuousLinearEquiv
  have hInv (q) : (A (M q)).inverse = (Matrix.toLin' (M q)⁻¹).toContinuousLinearMap :=
    ContinuousLinearMap.inverse_equiv (e q)
  simp_rw [← hInv]
  rw [contDiff_iff_contDiffAt]
  intro q
  exact (contDiffAt_map_inverse (e q)).comp q ((A.contDiff.comp hM).contDiffAt)

-- The same cancellation of the mass matrix serves both the motion and equilibrium equations.
private lemma force_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosDef)
    (u b a : Fin n → ℝ) : u = A *ᵥ a + b ↔ a = -(A⁻¹ *ᵥ b) + A⁻¹ *ᵥ u := by
  have hu := A.isUnit_iff_isUnit_det.mp hp.isUnit
  constructor
  · rintro rfl
    rw [mulVec_add, mulVec_mulVec, A.nonsing_inv_mul hu, one_mulVec]
    abel
  · intro ha
    rw [ha, mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec, A.mul_nonsing_inv hu, one_mulVec,
      one_mulVec]
    abel

/-- Let an `n`-joint robot have equations of motion
`τ = M(θ) θ'' + h(θ, θ')`, with a continuously differentiable mass matrix `M` that is
symmetric positive definite everywhere and a continuously differentiable lumped force `h`.
Configurations are `Fin n → ℝ`, and states are pairs `(θ, ω)`.

1. For a twice-differentiable configuration curve on an open time interval, the equations of
   motion hold exactly when its state `(θ, θ')` solves `x' = f(x) + G(x)τ`, where
   `f(θ, ω) = (ω, -M(θ)⁻¹ h(θ, ω))` and `G(θ, ω)u = (0, M(θ)⁻¹ u)`.
2. Both `f` and the continuous-linear-map-valued `G` are continuously differentiable and
   locally Lipschitz. Every initial state and piecewise-continuous torque signal has a unique
   maximal solution. Every locally Lipschitz feedback gives a locally Lipschitz closed loop.
3. For constant torque `τ₀`, an equilibrium is exactly a state `(θ, 0)` with `h(θ, 0) = τ₀`.
   If `h(θ, 0) = g(θ)`, holding a configuration at rest requires exactly its gravity torque.

Here piecewise continuity means continuity outside a breakpoint set meeting each compact
interval in finitely many points, with finite left and right limits at every breakpoint.
Solutions satisfy the integral equation and are continuous across torque jumps; the classical
ODE holds wherever the torque is continuous. Maximality and uniqueness concern the interval
and the restriction of the curve to it, rather than its arbitrary values outside the interval.
The continuous-input existence prerequisite is `ode_maximal_solution_exit_compact`.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press (2017), Chapter 8, equations (8.1)–(8.2), p. 271;
preprint at http://modernrobotics.org. The state-space, regularity, and equilibrium conclusions
are the derived forward-dynamics result. -/
public theorem robot_forward_dynamics_control_affine {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (h : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (hM : ContDiff ℝ 1 M) (hM_pos : ∀ θ, (M θ).PosDef) (hh : ContDiff ℝ 1 h) :
    let Q := Fin n → ℝ
    let X := Q × Q
    let f : X → X := fun x => (x.2, -((M x.1)⁻¹ *ᵥ h x))
    let G : X → Q →L[ℝ] X := fun x =>
      (0 : Q →L[ℝ] Q).prod (Matrix.toLin' (M x.1)⁻¹).toContinuousLinearMap
    let piecewiseContinuous : (ℝ → Q) → Prop := fun τ =>
      ∃ B : Set ℝ, (∀ a b : ℝ, (B ∩ Icc a b).Finite) ∧ ContinuousOn τ Bᶜ ∧
        ∀ t ∈ B, ∃ l r : Q,
          Tendsto τ (𝓝[Iio t] t) (𝓝 l) ∧ Tendsto τ (𝓝[Ioi t] t) (𝓝 r)
    let solution : (ℝ → Q) → Set ℝ → (ℝ → X) → Prop := fun τ I x =>
      IsOpen I ∧ I.OrdConnected ∧ ContinuousOn x I ∧
        ∀ s ∈ I, ∀ t ∈ I,
          IntervalIntegrable (fun u => f (x u) + G (x u) (τ u)) volume s t ∧
          x t = x s + ∫ u in s..t, f (x u) + G (x u) (τ u)
    (∀ (I : Set ℝ), IsOpen I → ∀ (θ : ℝ → Q),
      DifferentiableOn ℝ θ I → DifferentiableOn ℝ (deriv θ) I → ∀ (τ : ℝ → Q),
        (∀ t ∈ I, τ t = M (θ t) *ᵥ deriv (deriv θ) t + h (θ t, deriv θ t)) ↔
        ∀ t ∈ I, HasDerivAt (fun u => (θ u, deriv θ u))
          (f (θ t, deriv θ t) + G (θ t, deriv θ t) (τ t)) t) ∧
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 G ∧ LocallyLipschitz f ∧ LocallyLipschitz G ∧
    (∀ (τ : ℝ → Q), piecewiseContinuous τ → ∀ (t₀ : ℝ) (x₀ : X),
      ∃ (I : Set ℝ) (x : ℝ → X), solution τ I x ∧ t₀ ∈ I ∧ x t₀ = x₀ ∧
        (∀ (J : Set ℝ) (y : ℝ → X), solution τ J y → t₀ ∈ J → y t₀ = x₀ →
          J ⊆ I ∧ EqOn y x J)) ∧
    (∀ (τ : ℝ → Q) (I : Set ℝ) (x : ℝ → X), solution τ I x →
      ∀ t ∈ I, ContinuousAt τ t → HasDerivAt x (f (x t) + G (x t) (τ t)) t) ∧
    (∀ k : X → Q, LocallyLipschitz k →
      LocallyLipschitz (fun x => f x + G x (k x))) ∧
    (∀ (τ₀ : Q) (x : X), f x + G x τ₀ = 0 ↔ x.2 = 0 ∧ h (x.1, 0) = τ₀) ∧
    ∀ (g : Q → Q), (∀ θ : Q, h (θ, 0) = g θ) → ∀ (θ : Q) (τ₀ : Q),
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (θ, (0 : Q)))
        (f (θ, 0) + G (θ, 0) τ₀) t) ↔ τ₀ = g θ := by
  intro Q X f G piecewiseContinuous solution
  let A (x : X) := (Matrix.toLin' (M x.1)⁻¹).toContinuousLinearMap
  have hA : ContDiff ℝ 1 A := (invMass_regular M hM hM_pos).comp contDiff_fst
  have hf : ContDiff ℝ 1 f := contDiff_snd.prodMk (hA.clm_apply hh).neg
  have hG : ContDiff ℝ 1 G :=
    (contDiff_const (c := ContinuousLinearMap.inr ℝ Q Q)).clm_comp hA
  let v (z : X × Q) := f z.1 + G z.1 z.2
  have hv : ContDiff ℝ 1 v :=
    (hf.comp contDiff_fst).add ((hG.comp contDiff_fst).clm_apply contDiff_snd)
  have field (x : X) (u : Q) : f x + G x u = (x.2, -((M x.1)⁻¹ *ᵥ h x) + (M x.1)⁻¹ *ᵥ u) :=
    Prod.ext (add_zero _) rfl
  have eqm (u : Q) (x : X) : f x + G x u = 0 ↔ x.2 = 0 ∧ h (x.1, 0) = u := by
    rw [field, Prod.ext_iff]
    change (_ = 0 ∧ _ = 0) ↔ _
    have cancel := force_iff (M x.1) (hM_pos _) u (h x) 0
    simp only [mulVec_zero, zero_add] at cancel
    rcases x with ⟨q, w⟩
    constructor
    · rintro ⟨rfl, hd⟩
      exact ⟨rfl, (cancel.mpr hd.symm).symm⟩
    · rintro ⟨rfl, hd⟩
      exact ⟨rfl, (cancel.mp hd.symm).symm⟩
  refine ⟨?_, hf, hG, hf.locallyLipschitz, hG.locallyLipschitz, ?_, ?_, ?_, eqm, ?_⟩
  · intro I hI θ hθ hω τ
    have derivPair (t : ℝ) (ht : t ∈ I) :=
      ((hθ.differentiableAt (hI.mem_nhds ht)).hasDerivAt).prodMk
        (hω.differentiableAt (hI.mem_nhds ht)).hasDerivAt
    constructor
    · intro hm t ht
      rw [field, ← (force_iff _ (hM_pos _) _ _ _).mp (hm t ht)]
      exact derivPair t ht
    · intro hs t ht
      apply (force_iff _ (hM_pos _) _ _ _).mpr
      exact congrArg Prod.snd (((derivPair t ht).unique (hs t ht)).trans (field _ _))
  · rintro τ ⟨B, hB, hc, hj⟩
    obtain ⟨hm, hb⟩ := input_regular hB hc hj
    exact greatest_solution (input_box hv.locallyLipschitz hm hb)
  · intro τ I x hx t ht hτ
    change IntegralSolution (fun u z => v (z, τ u)) I x at hx
    exact solution_derivative hx ht (hv.continuous.continuousAt.comp
      ((hx.2.2.1.continuousAt (hx.1.mem_nhds ht)).prodMk hτ))
  · intro k hk
    change LocallyLipschitz (v ∘ fun x => (x, k x))
    exact hv.locallyLipschitz.comp (LocallyLipschitz.id.prodMk hk)
  · intro g hg θ u
    rw [← hg]
    constructor
    · intro hrest
      exact ((eqm u (θ, 0)).mp ((hrest 0).unique (hasDerivAt_const 0 _))).2.symm
    · intro hu t
      rw [(eqm u (θ, 0)).mpr ⟨rfl, hu.symm⟩]
      exact hasDerivAt_const t _

end WantedExt.Physics
