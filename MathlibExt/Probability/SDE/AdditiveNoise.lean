/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Jointly measurable additive-noise solutions

A drift that is measurable in time and state, uniformly Lipschitz in state, and locally integrable
in time at the origin determines a unique continuous solution against each continuous forcing path.
The solution on a finite horizon is a measurable function of the starting time, horizon, and
forcing; it only uses the forcing up to that horizon. The continuous forcing can later be taken to
be a Brownian path, but none of the existence, uniqueness or causality arguments require a law.

The proof finds a contracting iterate of the Picard integral operator using the factorial bound in
uniform norm. Grönwall gives uniqueness up to the horizon. Measurability follows by applying the
Lusin–Souslin theorem to the injective map that subtracts the accumulated drift from a path.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MetaMathlibExt.Probability.SDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {F : ℝ≥0 → E → E}

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
private lemma drift_measurable (hF : Measurable (Function.uncurry F)) (a : ℝ≥0) (x : ℝ≥0 → E)
    (hx : Continuous x) :
    Measurable (fun r : ℝ => F (a + r.toNNReal) (x r.toNNReal)) :=
  hF.comp ((measurable_const.add measurable_real_toNNReal).prodMk
    (hx.measurable.comp measurable_real_toNNReal))

omit [NormedSpace ℝ E] in
/-- Under a jointly measurable drift with one spatial Lipschitz constant, time integrability
along a continuous path on a compact interval implies time integrability at the origin.

Source: derived here. -/
theorem integrable_at_origin_of_path (hF : Measurable (Function.uncurry F))
    (K : ℝ≥0) (hK : ∀ s, LipschitzWith K (F s)) {x : ℝ≥0 → E} (hx : Continuous x)
    {T : ℝ≥0} (hi : IntervalIntegrable (fun r : ℝ => F r.toNNReal (x r.toNNReal)) volume 0 T) :
    IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T := by
  have hx' : Continuous (fun r : ℝ => ‖x r.toNNReal‖) :=
    (hx.comp continuous_real_toNNReal).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).image hx' |>.bddAbove
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) T.2).mp hi
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) T.2).mpr
  refine (hi'.norm.add (integrable_const ((K : ℝ) * B))).mono' ?_ ?_
  · exact (drift_measurable hF 0 (fun _ => 0) continuous_const).aestronglyMeasurable.congr
      (ae_of_all _ fun r => by simp)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := (T : ℝ)))]
      with r hr
    have hLip : ‖F r.toNNReal 0 - F r.toNNReal (x r.toNNReal)‖ ≤ (K : ℝ) * ‖x r.toNNReal‖ := by
      simpa [dist_eq_norm, norm_neg] using (hK r.toNNReal).dist_le_mul 0 (x r.toNNReal)
    calc
      _ ≤ ‖F r.toNNReal (x r.toNNReal)‖ + ‖F r.toNNReal 0 - F r.toNNReal (x r.toNNReal)‖ := by
        simpa [add_comm] using norm_sub_le (F r.toNNReal 0 - F r.toNNReal (x r.toNNReal))
          (-F r.toNNReal (x r.toNNReal))
      _ ≤ _ := by
        exact add_le_add_right (hLip.trans (mul_le_mul_of_nonneg_left (hB ⟨r, hr, rfl⟩) K.2)) _




omit [NormedSpace ℝ E] in
private lemma integrable_drift_of_origin (hF : Measurable (Function.uncurry F))
    (K : ℝ≥0) (hK : ∀ s, LipschitzWith K (F s)) {a T : ℝ≥0} {x : ℝ≥0 → E}
    (hx : Continuous x)
    (hi : IntervalIntegrable (fun r : ℝ => F (a + r.toNNReal) 0) volume 0 T) :
    IntervalIntegrable (fun r : ℝ => F (a + r.toNNReal) (x r.toNNReal)) volume 0 T := by
  have hx' : Continuous (fun r : ℝ => (K : ℝ) * ‖x r.toNNReal‖) :=
    continuous_const.mul (hx.comp continuous_real_toNNReal).norm
  have hib : IntervalIntegrable (fun r : ℝ => ‖F (a + r.toNNReal) 0‖ + (K : ℝ) * ‖x r.toNNReal‖)
      volume 0 T := hi.norm.add (hx'.intervalIntegrable ..)
  have hib' := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) T.2).mp hib
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) T.2).mpr
  refine hib'.mono' (drift_measurable hF a x hx).aestronglyMeasurable ?_
  refine ae_of_all _ fun r => ?_
  have hLip : ‖F (a + r.toNNReal) (x r.toNNReal) - F (a + r.toNNReal) 0‖ ≤
      (K : ℝ) * ‖x r.toNNReal‖ := by
    simpa [dist_eq_norm] using (hK (a + r.toNNReal)).dist_le_mul (x r.toNNReal) 0
  calc
    _ ≤ ‖F (a + r.toNNReal) 0‖ + ‖F (a + r.toNNReal) (x r.toNNReal) - F (a + r.toNNReal) 0‖ := by
      simpa [add_comm] using norm_sub_le (F (a + r.toNNReal) (x r.toNNReal) - F (a + r.toNNReal) 0)
        (-F (a + r.toNNReal) 0)
    _ ≤ _ := add_le_add_right hLip _

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma shifted_origin_integrable (h0 : ∀ T : ℝ≥0,
    IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T) (a T : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => F (a + r.toNNReal) 0) volume 0 T := by
  let f : ℝ → E := fun r => F r.toNNReal 0
  have hit : IntervalIntegrable f volume a (a + T : ℝ≥0) :=
    (h0 a).symm.trans (h0 (a + T))
  have hshift : IntervalIntegrable (fun r => f (r + (a : ℝ))) volume 0 T := by
    simpa only [sub_self, NNReal.coe_add, add_sub_cancel_left] using hit.comp_add_right (a : ℝ)
  refine hshift.congr_uIoo fun r hr => ?_
  have hr' : r ∈ Ioo (0 : ℝ) (T : ℝ) := (uIoo_of_le T.2) ▸ hr
  change F (r + (a : ℝ)).toNNReal 0 = F (a + r.toNNReal) 0
  congr 2
  apply NNReal.eq
  calc
    _ = r + (a : ℝ) := Real.coe_toNNReal _ (add_nonneg hr'.1.le a.2)
    _ = (a : ℝ) + r := add_comm ..
    _ = _ := by rw [NNReal.coe_add, Real.coe_toNNReal _ hr'.1.le]

omit [NormedSpace ℝ E] in
/-- A spatially Lipschitz drift integrable at the origin is integrable along every continuous path
started at any absolute time `a`, on every bounded age interval.

Source: derived here. -/
theorem shifted_drift_intervalIntegrable (hF : Measurable (Function.uncurry F))
    (K : ℝ≥0) (hK : ∀ s, LipschitzWith K (F s))
    (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)
    (a : ℝ≥0) (x : C(ℝ≥0, E)) :
    ∀ p q : ℝ, IntervalIntegrable (fun r : ℝ => F (a + r.toNNReal) (x r.toNNReal)) volume p q := by
  have h (t : ℝ) :
      IntervalIntegrable (fun r : ℝ => F (a + r.toNNReal) (x r.toNNReal)) volume 0 t := by
    by_cases ht : 0 ≤ t
    · simpa [Real.coe_toNNReal _ ht] using
        integrable_drift_of_origin hF K hK x.continuous (shifted_origin_integrable h0 a t.toNNReal)
    · refine (intervalIntegrable_const (c := F a (x 0))).congr_uIoo fun r hr => ?_
      rw [uIoo_of_ge (le_of_not_ge ht)] at hr
      rw [Real.toNNReal_of_nonpos hr.2.le, add_zero]
  exact fun p q => (h p).symm.trans (h q)

section Inverse

private abbrev Inputs (E : Type*) [TopologicalSpace E] := ℝ≥0 × ℝ≥0 × C(ℝ≥0, E)

private noncomputable def cumulativeDrift (F : ℝ≥0 → E → E) (p : Inputs E) (u : ℝ≥0) : E :=
  ∫ r in (0 : ℝ)..((min u p.2.1 : ℝ≥0) : ℝ), F (p.1 + r.toNNReal) (p.2.2 r.toNNReal)

private lemma measurable_cumulativeDrift (hF : Measurable (Function.uncurry F)) (u : ℝ≥0) :
    Measurable (fun p : Inputs E => cumulativeDrift F p u) := by
  let H : Inputs E × ℝ → E := fun p =>
    if p.2 ∈ Ioc (0 : ℝ) (min u p.1.2.1 : ℝ≥0) then
      F (p.1.1 + p.2.toNNReal) (p.1.2.2 p.2.toNNReal) else 0
  have hev : Measurable (fun p : ℝ≥0 × C(ℝ≥0, E) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun f => f.continuous) ContinuousMap.measurable_eval
  have hz : Measurable (fun p : Inputs E × ℝ => F (p.1.1 + p.2.toNNReal) (p.1.2.2 p.2.toNNReal)) :=
    hF.comp ((measurable_fst.fst.add (measurable_real_toNNReal.comp measurable_snd)).prodMk
      (hev.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd.snd)))
  have hs : MeasurableSet { p : Inputs E × ℝ | p.2 ∈ Ioc (0 : ℝ) (min u p.1.2.1 : ℝ≥0) } :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_subtype_coe.comp
        (measurable_const.min measurable_fst.snd.fst)))
  have hm : Measurable H := hz.ite hs measurable_const
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hi.measurable using 1
  funext p
  let f := fun r : ℝ => F (p.1 + r.toNNReal) (p.2.2 r.toNNReal)
  have e : (fun y => H (p, y)) = (Ioc (0 : ℝ) (min u p.2.1 : ℝ≥0)).indicator f := by
    funext r
    by_cases h : r ∈ Ioc (0 : ℝ) (min u p.2.1 : ℝ≥0)
    · rw [indicator_of_mem h]
      exact ite_eq_left h
    · rw [indicator_of_notMem h]
      exact ite_eq_right h
  calc
    _ = ∫ r in Ioc (0 : ℝ) (min u p.2.1 : ℝ≥0), f r :=
      intervalIntegral.integral_of_le (min u p.2.1).2
    _ = _ := (integral_indicator measurableSet_Ioc).symm.trans (congrArg (integral volume) e.symm)

variable (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
  (hK : ∀ s, LipschitzWith K (F s))
  (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)

private noncomputable def removeDrift (p : Inputs E) : Inputs E :=
  (p.1, p.2.1, ⟨fun u => p.2.2 u - cumulativeDrift F p u, by
    apply p.2.2.continuous.sub
    exact (intervalIntegral.continuous_primitive
      (shifted_drift_intervalIntegrable hF K hK h0 p.1 p.2.2) 0).comp
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const))⟩)

private lemma measurable_removeDrift : Measurable (removeDrift hF K hK h0) := by
  refine measurable_fst.prodMk (measurable_snd.fst.prodMk ?_)
  refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  exact ((ContinuousMap.measurable_eval u).comp measurable_snd.snd).sub
    (measurable_cumulativeDrift hF u)

private lemma sub_eq_cumulativeDrift_sub {a T : ℝ≥0} {x y : C(ℝ≥0, E)}
    (he : removeDrift hF K hK h0 (a, T, x) = removeDrift hF K hK h0 (a, T, y))
    (u : ℝ≥0) : x u - y u = cumulativeDrift F (a, T, x) u - cumulativeDrift F (a, T, y) u := by
  have hu : x u - cumulativeDrift F (a, T, x) u = y u - cumulativeDrift F (a, T, y) u :=
    congrArg (fun p : Inputs E => p.2.2 u) he
  calc
    _ = (x u - cumulativeDrift F (a, T, x) u - (y u - cumulativeDrift F (a, T, y) u)) +
        (cumulativeDrift F (a, T, x) u - cumulativeDrift F (a, T, y) u) := by abel
    _ = _ := by rw [hu, sub_self, zero_add]

private lemma removeDrift_eqOn {a T : ℝ≥0} {x y : C(ℝ≥0, E)}
    (he : removeDrift hF K hK h0 (a, T, x) = removeDrift hF K hK h0 (a, T, y)) :
    ∀ u ≤ T, x u = y u := by
  let q : ℝ → ℝ := fun r => ‖x r.toNNReal - y r.toNNReal‖
  have hq : Continuous q := ((x.continuous.sub y.continuous).comp continuous_real_toNNReal).norm
  have hq_int : IntegrableOn q (Icc 0 (T : ℝ)) := hq.continuousOn.integrableOn_compact isCompact_Icc
  have hbound (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : q r ≤ 0 + (K : ℝ) * ∫ s in 0..r, q s := by
    let u := r.toNNReal
    have er : (u : ℝ) = r := Real.coe_toNNReal _ hr.1
    have hu : u ≤ T := by exact_mod_cast (er.symm ▸ hr.2 : (u : ℝ) ≤ (T : ℝ))
    have hx := shifted_drift_intervalIntegrable hF K hK h0 a x 0 r
    have hy := shifted_drift_intervalIntegrable hF K hK h0 a y 0 r
    have heq := sub_eq_cumulativeDrift_sub hF K hK h0 he u
    simp only [cumulativeDrift, min_eq_left hu, er] at heq
    change ‖x u - y u‖ ≤ _
    rw [heq, ← intervalIntegral.integral_sub hx hy, zero_add, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_
      ((continuous_const.mul hq).intervalIntegrable _ _)
    refine ae_of_all _ fun s _ => ?_
    simpa only [Pi.mul_apply, q, dist_eq_norm] using
      (hK (a + s.toNNReal)).dist_le_mul (x s.toNNReal) (y s.toNNReal)
  intro u hu
  have hr : (u : ℝ) ∈ Icc (0 : ℝ) T := ⟨u.2, by exact_mod_cast hu⟩
  have hle := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral K.2 hq_int
    (fun _ _ => norm_nonneg _) hbound (u : ℝ) hr
  have hu' : ‖x u - y u‖ ≤ 0 := by simpa [q] using hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hu' (norm_nonneg _)))

private lemma removeDrift_injective : Function.Injective (removeDrift hF K hK h0) := by
  rintro ⟨a, T, x⟩ ⟨b, S, y⟩ eh
  have e1 : a = b := congrArg Prod.fst eh
  have e2 : T = S := congrArg (fun p : Inputs E => p.2.1) eh
  subst b
  subst S
  suffices exy : x = y by rw [exy]
  ext u
  have hxy := removeDrift_eqOn hF K hK h0 eh
  have he := sub_eq_cumulativeDrift_sub hF K hK h0 eh u
  apply sub_eq_zero.mp
  rw [he, sub_eq_zero]
  unfold cumulativeDrift
  refine intervalIntegral.integral_congr fun r hr => ?_
  change r ∈ uIcc (0 : ℝ) (min u T : ℝ≥0) at hr
  have hr' := (show uIcc (0 : ℝ) (min u T : ℝ≥0) = Icc (0 : ℝ) (min u T : ℝ≥0) from
    uIcc_of_le (min u T).2) ▸ hr
  change F (a + r.toNNReal) (x r.toNNReal) = F (a + r.toNNReal) (y r.toNNReal)
  congr 1
  apply hxy
  have hn : ((r.toNNReal : ℝ≥0) : ℝ) ≤ (T : ℝ) :=
    (Real.coe_toNNReal _ hr'.1).trans_le (hr'.2.trans (min_le_right u T))
  exact_mod_cast hn

variable [StandardBorelSpace C(ℝ≥0, E)]

private noncomputable def recover (p : Inputs E) : C(ℝ≥0, E) :=
  Function.extend (removeDrift hF K hK h0) (fun z => z.2.2) (fun _ => 0) p

private lemma measurable_recover : Measurable (recover hF K hK h0) :=
  ((measurable_removeDrift hF K hK h0).measurableEmbedding
    (removeDrift_injective hF K hK h0)).measurable_extend measurable_snd.snd measurable_const

omit [StandardBorelSpace C(ℝ≥0, E)] in
private lemma recover_removeDrift (p : Inputs E) :
    recover hF K hK h0 (removeDrift hF K hK h0 p) = p.2.2 :=
  (removeDrift_injective hF K hK h0).extend_apply (fun z => z.2.2) (fun _ => 0) p

/-- Keep a continuous path through `T` and extend it constantly at its value at `T`.

Source: derived here. -/
def truncatePath (T : ℝ≥0) (x : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  ⟨fun u => x (min u T), x.continuous.comp (continuous_id.min continuous_const)⟩

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace C(ℝ≥0, E)] in
@[simp] lemma truncatePath_apply (T u : ℝ≥0) (w : C(ℝ≥0, E)) :
    truncatePath T w u = w (min u T) := by
  unfold truncatePath
  rfl

omit [NormedSpace ℝ E] [StandardBorelSpace C(ℝ≥0, E)] in
/- Path truncation is jointly measurable in the horizon and the path. -/
lemma measurable_truncatePath : Measurable (fun p : ℝ≥0 × C(ℝ≥0, E) =>
    truncatePath p.1 p.2) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  have hev : Measurable (fun p : ℝ≥0 × C(ℝ≥0, E) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun f => f.continuous) ContinuousMap.measurable_eval
  exact hev.comp ((measurable_const.min measurable_fst).prodMk measurable_snd)

omit [StandardBorelSpace C(ℝ≥0, E)] in
private lemma recover_truncatePath {a T : ℝ≥0} (w x : C(ℝ≥0, E))
    (hx : ∀ u ≤ T, x u = w u + cumulativeDrift F (a, T, x) u) :
    recover hF K hK h0 (a, T, truncatePath T w) = truncatePath T x := by
  have he : removeDrift hF K hK h0 (a, T, truncatePath T x) = (a, T, truncatePath T w) := by
    refine congrArg (fun y : C(ℝ≥0, E) => (a, T, y)) ?_
    ext u
    change x (min u T) - cumulativeDrift F (a, T, truncatePath T x) u = w (min u T)
    rw [hx _ (min_le_right u T)]
    have hc : cumulativeDrift F (a, T, truncatePath T x) u =
        cumulativeDrift F (a, T, x) (min u T) := by
      unfold cumulativeDrift
      simp only [min_assoc, min_self]
      refine intervalIntegral.integral_congr fun r hr => ?_
      change r ∈ uIcc (0 : ℝ) (min u T : ℝ≥0) at hr
      have hr' := (show uIcc (0 : ℝ) (min u T : ℝ≥0) = Icc (0 : ℝ) (min u T : ℝ≥0) from
        uIcc_of_le (min u T).2) ▸ hr
      have hrt : r.toNNReal ≤ T := by
        have hn : (r.toNNReal : ℝ) ≤ (T : ℝ) :=
          (Real.coe_toNNReal _ hr'.1).trans_le (hr'.2.trans (min_le_right u T))
        exact_mod_cast hn
      change F (a + r.toNNReal) (x (min r.toNNReal T)) = F (a + r.toNNReal) (x r.toNNReal)
      rw [min_eq_left hrt]
    rw [hc, add_sub_cancel_right]
  rw [← he, recover_removeDrift]

private noncomputable def pathSamples (x : C(ℝ≥0, E)) (n : ℕ) : E :=
  x (TopologicalSpace.denseSeq ℝ≥0 n)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace C(ℝ≥0, E)] in
private lemma pathSamples_injective : Function.Injective (pathSamples (E := E)) := by
  intro x y hxy
  have h : EqOn x y (range (TopologicalSpace.denseSeq ℝ≥0)) := by
    rintro _ ⟨n, rfl⟩
    exact congrFun hxy n
  ext t
  apply h.closure x.continuous y.continuous
  rw [(TopologicalSpace.denseRange_denseSeq ℝ≥0).closure_range]
  exact mem_univ _

omit [NormedSpace ℝ E] in
private lemma pathSamples_embedding : MeasurableEmbedding (pathSamples (E := E)) :=
  (measurable_pi_iff.2 fun n =>
    ContinuousMap.measurable_eval (TopologicalSpace.denseSeq ℝ≥0 n)).measurableEmbedding
    pathSamples_injective

/-- Reconstruct a continuous path from its values on a fixed countable dense sequence. If no
continuous path has those samples, return the zero path.

Source: derived here. -/
noncomputable def liftPath (f : ℝ≥0 → E) : C(ℝ≥0, E) :=
  Function.extend (pathSamples (E := E)) id (fun _ => 0)
    (fun n => f (TopologicalSpace.denseSeq ℝ≥0 n))

omit [NormedSpace ℝ E] in
/- Reconstruction is measurable for the product σ-algebra on the space of samples. -/
lemma measurable_liftPath : Measurable (liftPath (E := E)) :=
  (pathSamples_embedding.measurable_extend measurable_id measurable_const).comp
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace C(ℝ≥0, E)] in
/- Reconstruction returns the original path on continuous inputs. -/
lemma liftPath_of_continuous (f : ℝ≥0 → E) (hf : Continuous f) :
    liftPath f = (⟨f, hf⟩ : C(ℝ≥0, E)) :=
  pathSamples_injective.extend_apply id (fun _ => 0) ⟨f, hf⟩

omit [NormedSpace ℝ E] in
/-- If each sample of a process is almost everywhere measurable, its continuous-path
reconstruction is almost everywhere measurable. Only countably many samples are required.

Source: derived here. -/
theorem aemeasurable_liftPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → E} (hB : ∀ t, AEMeasurable (B t) P) :
    AEMeasurable (fun ω => liftPath (B · ω)) P := by
  have hs : AEMeasurable (fun ω n => B (TopologicalSpace.denseSeq ℝ≥0 n) ω) P :=
    aemeasurable_pi_iff.2 fun n => hB (TopologicalSpace.denseSeq ℝ≥0 n)
  have hm := (pathSamples_embedding (E := E)).measurable_extend
    (g := id) (g' := fun _ => (0 : C(ℝ≥0, E))) measurable_id measurable_const
  exact hm.comp_aemeasurable hs

omit [NormedSpace ℝ E] in
private lemma measurable_liftPath_stopped {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (X : ℝ≥0 → Ω → E) (hX : ∀ t ≤ T, Measurable (X t)) :
    Measurable (fun ω => liftPath (fun t => X (min t T) ω)) :=
  measurable_liftPath.comp (measurable_pi_iff.2 fun t => hX _ (min_le_right t T))

private lemma measurable_recover_stopped {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (a : Ω → ℝ≥0) (ha : Measurable a) (w : ℝ≥0 → Ω → E)
    (hw : ∀ t ≤ T, Measurable (w t)) :
    Measurable (fun ω => recover hF K hK h0
      (a ω, T, liftPath (fun t => w (min t T) ω))) :=
  (measurable_recover hF K hK h0).comp
    (ha.prodMk (measurable_const.prodMk (measurable_liftPath_stopped T w hw)))

omit [StandardBorelSpace C(ℝ≥0, E)] in
private lemma recover_stopped_agrees {a T : ℝ≥0} {w : ℝ≥0 → E} (hw : Continuous w)
    (x : C(ℝ≥0, E)) (hx : ∀ u ≤ T,
      x u = w u + ∫ r in (0 : ℝ)..(u : ℝ), F (a + r.toNNReal) (x r.toNNReal)) :
    recover hF K hK h0 (a, T, liftPath (fun t => w (min t T))) = truncatePath T x := by
  let v : C(ℝ≥0, E) := ⟨w, hw⟩
  have hs : liftPath (fun t => w (min t T)) = truncatePath T v :=
    liftPath_of_continuous (fun t => w (min t T)) (truncatePath T v).continuous
  rw [hs]
  apply recover_truncatePath
  intro u hu
  simpa only [cumulativeDrift, min_eq_left hu, v, ContinuousMap.coe_mk] using hx u hu

end Inverse

section Existence

private abbrev Before (T : ℝ≥0) := Icc (0 : ℝ≥0) T

private def clipped (T : ℝ≥0) (t : ℝ≥0) : Before T :=
  ⟨min t T, ⟨zero_le, min_le_right _ _⟩⟩

private lemma continuous_clipped (T : ℝ≥0) : Continuous (clipped T) :=
  (continuous_id.min continuous_const).subtype_mk _

private def extendPath (T : ℝ≥0) (x : C(Before T, E)) : C(ℝ≥0, E) :=
  ⟨fun t => x (clipped T t), x.continuous.comp (continuous_clipped T)⟩

variable (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
  (hK : ∀ s, LipschitzWith K (F s))
  (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)

private noncomputable def picardStep (a T : ℝ≥0) (w : C(ℝ≥0, E))
    (x : C(Before T, E)) : C(Before T, E) :=
  ⟨fun t => w t.1 + ∫ r in (0 : ℝ)..(t.1 : ℝ), F (a + r.toNNReal) (extendPath T x r.toNNReal), by
    refine (w.continuous.comp continuous_subtype_val).add ?_
    exact (intervalIntegral.continuous_primitive
      (shifted_drift_intervalIntegrable hF K hK h0 a (extendPath T x)) 0).comp
        (NNReal.continuous_coe.comp continuous_subtype_val)⟩

private lemma picard_iterate_bound (a T : ℝ≥0) (w : C(ℝ≥0, E)) (x y : C(Before T, E))
    (n : ℕ) (t : Before T) :
    ‖((picardStep hF K hK h0 a T w)^[n] x) t - ((picardStep hF K hK h0 a T w)^[n] y) t‖ ≤
      (‖x - y‖ * (K : ℝ) ^ n / (n.factorial : ℝ)) * (t.1 : ℝ) ^ n := by
  let p := picardStep hF K hK h0 a T w
  change ‖(p^[n] x) t - (p^[n] y) t‖ ≤ _
  induction n generalizing t with
  | zero => simpa using (x - y).norm_coe_le_norm t
  | succ n ih =>
    let xn := extendPath T (p^[n] x)
    let yn := extendPath T (p^[n] y)
    let f := fun r : ℝ => F (a + r.toNNReal) (xn r.toNNReal)
    let k := fun r : ℝ => F (a + r.toNNReal) (yn r.toNNReal)
    have hfi : IntervalIntegrable f volume 0 t.1 :=
      shifted_drift_intervalIntegrable hF K hK h0 a xn 0 t.1
    have hki : IntervalIntegrable k volume 0 t.1 :=
      shifted_drift_intervalIntegrable hF K hK h0 a yn 0 t.1
    have hp : ((p^[n + 1] x) t - (p^[n + 1] y) t) = ∫ r in (0 : ℝ)..(t.1 : ℝ), f r - k r := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change w t.1 + (∫ r in (0 : ℝ)..(t.1 : ℝ), f r) -
          (w t.1 + (∫ r in (0 : ℝ)..(t.1 : ℝ), k r)) = _
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub hfi hki]
    rw [hp]
    let C : ℝ := (K : ℝ) * (‖x - y‖ * (K : ℝ) ^ n / (n.factorial : ℝ))
    have hcont : Continuous (fun r : ℝ => C * r ^ n) := continuous_const.mul (continuous_id.pow _)
    calc
      _ ≤ ∫ r in (0 : ℝ)..(t.1 : ℝ), C * r ^ n := by
        apply intervalIntegral.norm_integral_le_of_norm_le t.1.2 ?_ (hcont.intervalIntegrable _ _)
        refine ae_of_all _ fun r hr => ?_
        change r ∈ Ioc (0 : ℝ) (t.1 : ℝ) at hr
        let s := clipped T r.toNNReal
        have hrT : r.toNNReal ≤ T := by
          have hreal : (r.toNNReal : ℝ) ≤ (T : ℝ) :=
            (Real.coe_toNNReal _ hr.1.le).trans_le (hr.2.trans t.2.2)
          exact_mod_cast hreal
        have hs : (s.1 : ℝ) = r := by
          change ((min r.toNNReal T : ℝ≥0) : ℝ) = r
          rw [min_eq_left hrT]
          exact Real.coe_toNNReal _ hr.1.le
        calc
          _ ≤ (K : ℝ) * ‖(p^[n] x) s - (p^[n] y) s‖ := by
            change ‖F (a + r.toNNReal) ((p^[n] x) s) - F (a + r.toNNReal) ((p^[n] y) s)‖ ≤ _
            simpa only [dist_eq_norm] using
              (hK (a + r.toNNReal)).dist_le_mul ((p^[n] x) s) ((p^[n] y) s)
          _ ≤ (K : ℝ) * ((‖x - y‖ * (K : ℝ) ^ n / (n.factorial : ℝ)) * (s.1 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (ih s) K.2
          _ = _ := by rw [hs, mul_assoc]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        simp only [C, pow_succ (K : ℝ)]
        have hn : (n.factorial : ℝ) ≠ 0 := by positivity
        have hs : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp

include hF K hK h0 in
private lemma picard_exists (a T : ℝ≥0) (w : C(ℝ≥0, E)) [CompleteSpace E] :
    ∃ x : C(ℝ≥0, E), ∀ t ≤ T,
      x t = w t + ∫ r in (0 : ℝ)..(t : ℝ), F (a + r.toNNReal) (x r.toNNReal) := by
  let p := picardStep hF K hK h0 a T w
  have hlim : Tendsto (fun n : ℕ => ((K : ℝ) * (T : ℝ)) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial _).tendsto_atTop_zero
  have hpos : (0 : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hpos).exists
  have hcontr : ContractingWith (1 / 2) p^[n] := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg hpos.le (norm_nonneg _))).mpr
    intro t
    change ‖(p^[n] x) t - (p^[n] y) t‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖x - y‖
    calc
      _ ≤ (‖x - y‖ * (K : ℝ) ^ n / (n.factorial : ℝ)) * (t.1 : ℝ) ^ n :=
        picard_iterate_bound hF K hK h0 a T w x y n t
      _ ≤ (‖x - y‖ * (K : ℝ) ^ n / (n.factorial : ℝ)) * (T : ℝ) ^ n := by gcongr; exact t.2.2
      _ = (((K : ℝ) * (T : ℝ)) ^ n / (n.factorial : ℝ)) * ‖x - y‖ := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
  let x := hcontr.fixedPoint p^[n]
  have hx : p x = x := hcontr.isFixedPt_fixedPoint_iterate
  refine ⟨extendPath T x, fun t ht => ?_⟩
  have he := congrArg (fun y : C(Before T, E) => y ⟨t, ⟨zero_le, ht⟩⟩) hx.symm
  have hcl : clipped T t = (⟨t, ⟨zero_le, ht⟩⟩ : Before T) := Subtype.ext (min_eq_left ht)
  simpa only [p, picardStep, extendPath, ContinuousMap.coe_mk, hcl] using he

include hF K hK h0 in
private lemma recover_isSolution [CompleteSpace E] (a T : ℝ≥0) (w : C(ℝ≥0, E)) :
    let x := recover hF K hK h0 (a, T, truncatePath T w)
    ∀ t ≤ T, x t = w t + ∫ r in (0 : ℝ)..(t : ℝ), F (a + r.toNNReal) (x r.toNNReal) := by
  obtain ⟨y, hy⟩ := picard_exists hF K hK h0 a T w
  have hrec := recover_stopped_agrees hF K hK h0 w.continuous y hy
  have hlift : liftPath (fun t => w (min t T)) = truncatePath T w :=
    liftPath_of_continuous _ (truncatePath T w).continuous
  rw [hlift] at hrec
  dsimp only
  rw [hrec]
  intro t ht
  change y (min t T) = w t + ∫ r in (0 : ℝ)..(t : ℝ),
    F (a + r.toNNReal) (y (min r.toNNReal T))
  rw [min_eq_left ht, hy t ht]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le t.2 fun r hr => ?_
  have hrt : r.toNNReal ≤ T := by
    have hn : (r.toNNReal : ℝ) ≤ (T : ℝ) := (Real.coe_toNNReal _ hr.1.le).trans_le
      (hr.2.le.trans ht)
    exact_mod_cast hn
  rw [min_eq_left hrt]

end Existence

section Solution

variable [CompleteSpace E]
variable (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
  (hK : ∀ s, LipschitzWith K (F s))
  (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)

/-- The solution of the additive integral equation from starting time `a` through age `T`, with
continuous forcing `w` including the initial state `w 0`. The path is constant after age `T`.

Source: derived here. -/
noncomputable def solutionThrough (a T : ℝ≥0) (w : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  recover hF K hK h0 (a, T, truncatePath T w)

/-- The solution through a finite horizon is jointly measurable in start time, horizon and
continuous forcing.

Source: derived here. -/
theorem measurable_solutionThrough :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, E) => solutionThrough hF K hK h0 p.1 p.2.1 p.2.2) := by
  exact (measurable_recover hF K hK h0).comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk (measurable_truncatePath.comp measurable_snd)))

/-- The recovered path solves the integral equation at every age `u ≤ T`.

Source: derived here. -/
theorem solutionThrough_eq (a T : ℝ≥0) (w : C(ℝ≥0, E)) (u : ℝ≥0) (hu : u ≤ T) :
    solutionThrough hF K hK h0 a T w u = w u + ∫ r in (0 : ℝ)..(u : ℝ),
      F (a + r.toNNReal) (solutionThrough hF K hK h0 a T w r.toNNReal) :=
  recover_isSolution hF K hK h0 a T w u hu

omit [CompleteSpace E] in
/-- Uniqueness through `T`: any continuous solution of the integral equation on that interval
has the same truncated path as the recovered solution.

Source: derived here. -/
theorem solutionThrough_eq_truncate_of_solution {a T : ℝ≥0} {w x : C(ℝ≥0, E)}
    (hx : ∀ u ≤ T, x u = w u + ∫ r in (0 : ℝ)..(u : ℝ), F (a + r.toNNReal) (x r.toNNReal)) :
    solutionThrough hF K hK h0 a T w = truncatePath T x := by
  apply recover_truncatePath
  intro u hu
  simpa only [cumulativeDrift, min_eq_left hu] using hx u hu

omit [CompleteSpace E] in
/-- Agreement of the forcing through `T` gives identical recovered paths through `T`, including
their constant continuations.

Source: derived here. -/
theorem solutionThrough_eq_of_eqOn {a T : ℝ≥0} {w v : C(ℝ≥0, E)}
    (h : ∀ u ≤ T, w u = v u) :
    solutionThrough hF K hK h0 a T w = solutionThrough hF K hK h0 a T v := by
  have htrunc : truncatePath T w = truncatePath T v := by
    ext u
    exact h _ (min_le_right _ _)
  unfold solutionThrough
  rw [htrunc]

/-- The short-horizon solution is the truncated long-horizon solution.

Source: derived here. -/
theorem solutionThrough_eq_truncate {a S T : ℝ≥0} (hST : S ≤ T) (w : C(ℝ≥0, E)) :
    solutionThrough hF K hK h0 a S w = truncatePath S (solutionThrough hF K hK h0 a T w) := by
  apply solutionThrough_eq_truncate_of_solution
  intro u hu
  exact solutionThrough_eq hF K hK h0 a T w u (hu.trans hST)

private lemma solutionThrough_apply_of_le {a S T : ℝ≥0} (hST : S ≤ T) (w : C(ℝ≥0, E))
    {u : ℝ≥0} (hu : u ≤ S) :
    solutionThrough hF K hK h0 a S w u = solutionThrough hF K hK h0 a T w u := by
  rw [solutionThrough_eq_truncate hF K hK h0 hST w]
  change solutionThrough hF K hK h0 a T w (min u S) = _
  rw [min_eq_left hu]

private noncomputable def solutionFromPath (a : ℝ≥0) (w : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  ⟨fun u => solutionThrough hF K hK h0 a u w u, by
    apply continuous_iff_continuousAt.2
    intro u
    have he : (fun s => solutionThrough hF K hK h0 a s w s) =ᶠ[𝓝 u]
        fun s => solutionThrough hF K hK h0 a (u + 1) w s := by
      filter_upwards [eventually_lt_nhds (lt_add_of_pos_right u zero_lt_one)] with s hs
      exact solutionThrough_apply_of_le hF K hK h0 hs.le w le_rfl
    exact (solutionThrough hF K hK h0 a (u + 1) w).continuous.continuousAt.congr he.symm⟩

private lemma measurable_solutionFromPath :
    Measurable (fun p : ℝ≥0 × C(ℝ≥0, E) => solutionFromPath hF K hK h0 p.1 p.2) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  change Measurable (fun p : ℝ≥0 × C(ℝ≥0, E) => solutionThrough hF K hK h0 p.1 u p.2 u)
  exact (ContinuousMap.measurable_eval u).comp ((measurable_solutionThrough hF K hK h0).comp
    (measurable_fst.prodMk ((measurable_const (a := u)).prodMk measurable_snd)))

private lemma solutionFromPath_apply_of_le (a T : ℝ≥0) (w : C(ℝ≥0, E))
    (u : ℝ≥0) (hu : u ≤ T) :
    solutionFromPath hF K hK h0 a w u = solutionThrough hF K hK h0 a T w u :=
  solutionThrough_apply_of_le hF K hK h0 hu w le_rfl

private def withInitial (x : E) (w : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  ⟨fun u => x + (w u - w 0), continuous_const.add (w.continuous.sub continuous_const)⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma measurable_withInitial :
    Measurable (fun p : E × C(ℝ≥0, E) => withInitial p.1 p.2) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  exact measurable_fst.add (((ContinuousMap.measurable_eval u).comp measurable_snd).sub
    ((ContinuousMap.measurable_eval 0).comp measurable_snd))

/-- The all-time continuous solution started at position `x` at time `a`, driven by the continuous
noise `w`. The noise itself need not start at zero: the equation uses `w u − w 0`.

Source: derived here. -/
noncomputable def additiveNoiseSolution (a : ℝ≥0) (x : E) (w : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  solutionFromPath hF K hK h0 a (withInitial x w)

/-- The all-time solution is jointly measurable in starting time, position and noise path.

Source: derived here. -/
theorem measurable_additiveNoiseSolution :
    Measurable (fun p : ℝ≥0 × E × C(ℝ≥0, E) => additiveNoiseSolution hF K hK h0 p.1 p.2.1 p.2.2) :=
  (measurable_solutionFromPath hF K hK h0).comp
    (measurable_fst.prodMk (measurable_withInitial.comp measurable_snd))

/-- The all-time solution satisfies the integral equation at every nonnegative age.

Source: derived here. -/
theorem additiveNoiseSolution_eq (a : ℝ≥0) (x : E) (w : C(ℝ≥0, E)) (u : ℝ≥0) :
    additiveNoiseSolution hF K hK h0 a x w u = x + (w u - w 0) + ∫ r in (0 : ℝ)..(u : ℝ),
      F (a + r.toNNReal) (additiveNoiseSolution hF K hK h0 a x w r.toNNReal) := by
  let y := withInitial x w
  change solutionFromPath hF K hK h0 a y u = y u + ∫ r in (0 : ℝ)..(u : ℝ),
    F (a + r.toNNReal) (solutionFromPath hF K hK h0 a y r.toNNReal)
  rw [solutionFromPath_apply_of_le hF K hK h0 a u y u le_rfl,
    solutionThrough_eq hF K hK h0 a u y u le_rfl]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le u.2
  intro r hr
  have hru : r.toNNReal ≤ u := by
    have hle : (r.toNNReal : ℝ) ≤ (u : ℝ) := (Real.coe_toNNReal _ hr.1.le).trans_le hr.2.le
    exact_mod_cast hle
  exact congrArg (F (a + r.toNNReal))
    (solutionFromPath_apply_of_le hF K hK h0 a u y r.toNNReal hru).symm

/-- The solution through `T` only uses noise samples at ages up to `T`: pointwise agreement of
those samples for two continuous inputs implies agreement of the solutions through that age.

Source: derived here. -/
theorem additiveNoiseSolution_eq_of_eqOn {a T : ℝ≥0} {x : E} {w v : C(ℝ≥0, E)}
    (h : ∀ u ≤ T, w u = v u) (u : ℝ≥0) (hu : u ≤ T) :
    additiveNoiseSolution hF K hK h0 a x w u = additiveNoiseSolution hF K hK h0 a x v u := by
  unfold additiveNoiseSolution
  rw [solutionFromPath_apply_of_le hF K hK h0 a T _ u hu,
    solutionFromPath_apply_of_le hF K hK h0 a T _ u hu]
  apply congrArg (fun z : C(ℝ≥0, E) => z u)
  apply solutionThrough_eq_of_eqOn
  intro s hs
  change x + (w s - w 0) = x + (v s - v 0)
  rw [h s hs, h 0 zero_le]

/- The solution starts at the prescribed position even if the noise is nonzero at zero. -/
@[simp] lemma additiveNoiseSolution_zero (a : ℝ≥0) (x : E) (w : C(ℝ≥0, E)) :
    additiveNoiseSolution hF K hK h0 a x w 0 = x := by
  rw [additiveNoiseSolution_eq hF K hK h0]
  simp

/-- Any continuous solution driven by the same noise, starting at the same time and position,
is the recovered all-time solution.

Source: derived here. -/
theorem additiveNoiseSolution_unique {a : ℝ≥0} {x : E} {w y : C(ℝ≥0, E)}
    (hy : ∀ u, y u = x + (w u - w 0) +
      ∫ r in (0 : ℝ)..(u : ℝ), F (a + r.toNNReal) (y r.toNNReal)) :
    additiveNoiseSolution hF K hK h0 a x w = y := by
  ext u
  change solutionThrough hF K hK h0 a u (withInitial x w) u = y u
  have he : solutionThrough hF K hK h0 a u (withInitial x w) = truncatePath u y :=
    solutionThrough_eq_truncate_of_solution hF K hK h0 (fun t _ => hy t)
  rw [he]
  change y (min u u) = y u
  rw [min_self]

end Solution

end MetaMathlibExt.Probability.SDE
