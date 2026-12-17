/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Dynamics.Ergodic.MeanErgodic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The mean ergodic theorem for measure-preserving flows

For a jointly measurable, measure-preserving real flow whose Koopman orbits are
continuous in `L²`, the Bochner time averages converge in `L²` to the orthogonal
projection onto the functions fixed by every time map. The proof splits the time
integral into unit intervals and uses the discrete mean ergodic theorem on the
integral of the orbit over the first unit interval. Comparing an average to its
time translate identifies the correct fixed subspace, which can be smaller than
the fixed subspace of the time-one map alone.

## References

* J. von Neumann, *Proof of the Quasi-Ergodic Hypothesis*, PNAS 18 (1932),
  70–82, <https://doi.org/10.1073/pnas.18.1.70>.
* B. O. Koopman, *Hamiltonian Systems and Transformation in Hilbert Space*,
  PNAS 17 (1931), 315–318, <https://doi.org/10.1073/pnas.17.5.315>.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathlibExt.Dynamics.Ergodic.MeanErgodicFlow

open MathlibExt.Dynamics.Ergodic.MeanErgodic

/-- A jointly measurable real flow on a measure space, with every time map preserving the
same measure. Strong continuity of the corresponding Koopman operators is a separate hypothesis. -/
structure MeasurePreservingFlow (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  /-- The time maps. -/
  timeMap : ℝ → X → X
  /-- Time zero acts as the identity. -/
  timeMap_zero : timeMap 0 = id
  /-- Adding times composes time maps. -/
  timeMap_add (s t : ℝ) : timeMap (s + t) = timeMap s ∘ timeMap t
  /-- The evaluation map is jointly measurable in time and phase. -/
  measurable_timeMap : Measurable (fun z : ℝ × X => timeMap z.1 z.2)
  /-- Every time map preserves the measure. -/
  measurePreserving_timeMap (t : ℝ) : MeasurePreserving (timeMap t) μ μ

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace MeasurePreservingFlow

local notation "H" => Lp ℝ 2 μ

/-- The Koopman operator of the time-`t` map, acting by composition on `L²`. -/
noncomputable def koopmanAt (F : MeasurePreservingFlow X μ) (t : ℝ) : H →L[ℝ] H :=
  koopman (F.measurePreserving_timeMap t)

/-- A Koopman operator preserves the norm of an observable. -/
theorem norm_koopmanAt (F : MeasurePreservingFlow X μ) (t : ℝ) (f : H) :
    ‖F.koopmanAt t f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (F.timeMap t) (F.measurePreserving_timeMap t)).norm_map f

private theorem koopmanAt_zero_apply (F : MeasurePreservingFlow X μ) (f : H) :
    F.koopmanAt 0 f = f := by
  unfold koopmanAt koopman
  change Lp.compMeasurePreserving (F.timeMap 0) _ f = f
  simp [F.timeMap_zero]

private theorem koopmanAt_add_apply (F : MeasurePreservingFlow X μ) (s t : ℝ) (f : H) :
    F.koopmanAt (s + t) f = F.koopmanAt s (F.koopmanAt t f) := by
  unfold koopmanAt koopman
  change Lp.compMeasurePreserving (F.timeMap (s + t)) _ f =
    Lp.compMeasurePreserving (F.timeMap s) _ (Lp.compMeasurePreserving (F.timeMap t) _ f)
  simpa only [add_comm s t, F.timeMap_add t s] using
    (Lp.compMeasurePreserving_comp_apply f (F.measurePreserving_timeMap t)
      (F.measurePreserving_timeMap s))

/-- The closed subspace of `L²` consisting of the observables fixed by every time map. -/
noncomputable def invariants (F : MeasurePreservingFlow X μ) : Submodule ℝ H :=
  ⨅ t : ℝ, (F.koopmanAt t).eqLocus (1 : H →L[ℝ] H)

/-- An observable belongs to the invariant subspace exactly when every Koopman operator
fixes it. -/
theorem mem_invariants (F : MeasurePreservingFlow X μ) (f : H) :
    f ∈ F.invariants ↔ ∀ t : ℝ, F.koopmanAt t f = f := by
  rw [invariants, Submodule.mem_iInf]
  change (∀ t : ℝ, F.koopmanAt t f = (1 : H →L[ℝ] H) f) ↔ _
  simp

/-- The invariant subspace is closed in the `L²` norm. -/
theorem isClosed_invariants (F : MeasurePreservingFlow X μ) :
    IsClosed (F.invariants : Set H) := by
  rw [invariants, Submodule.coe_iInf]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

/-- The invariant subspace admits an orthogonal projection. -/
instance (F : MeasurePreservingFlow X μ) : F.invariants.HasOrthogonalProjection :=
  letI := F.isClosed_invariants.completeSpace_coe
  inferInstance

/-- The Bochner time average over `[0,T]` of a Koopman orbit. The theorem about its limit
uses positive times tending to infinity. -/
noncomputable def timeAverage (F : MeasurePreservingFlow X μ) (f : H) (T : ℝ) : H :=
  T⁻¹ • ∫ t in 0..T, F.koopmanAt t f

private theorem norm_orbit_integral_le (F : MeasurePreservingFlow X μ) (f : H) (a b : ℝ) :
    ‖∫ t in a..b, F.koopmanAt t f‖ ≤ ‖f‖ * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => (F.norm_koopmanAt t f).le

private theorem integral_koopman_shift (F : MeasurePreservingFlow X μ) (f : H)
    (h : Continuous fun t => F.koopmanAt t f) (s a b : ℝ) :
    F.koopmanAt s (∫ t in a..b, F.koopmanAt t f) =
      ∫ t in a + s..b + s, F.koopmanAt t f := by
  rw [← (F.koopmanAt s).intervalIntegral_comp_comm (h.intervalIntegrable _ _),
    ← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro t _
  change F.koopmanAt s (F.koopmanAt t f) = F.koopmanAt (t + s) f
  rw [add_comm t s, F.koopmanAt_add_apply]

private theorem koopmanAt_nat_apply (F : MeasurePreservingFlow X μ) (n : ℕ) (f : H) :
    F.koopmanAt (n : ℝ) f = ((F.koopmanAt 1)^[n]) f := by
  induction n with
  | zero => simpa only [Nat.cast_zero, Function.iterate_zero_apply] using F.koopmanAt_zero_apply f
  | succ n ih =>
    rw [Nat.cast_succ, add_comm (n : ℝ) 1, F.koopmanAt_add_apply, ih,
      Function.iterate_succ_apply']

private theorem timeAverage_nat_eq (F : MeasurePreservingFlow X μ) (f : H)
    (h : Continuous fun t => F.koopmanAt t f) (n : ℕ) :
    F.timeAverage f n = birkhoffAverage ℝ (F.koopmanAt 1) id n
      (∫ t in 0..1, F.koopmanAt t f) := by
  unfold timeAverage birkhoffAverage birkhoffSum
  congr 1
  calc
    (∫ t in 0..(n : ℝ), F.koopmanAt t f) =
        ∑ k ∈ Finset.range n, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), F.koopmanAt t f := by
      symm
      simpa only [Nat.cast_zero] using
        (intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (k : ℝ))
          (n := n) fun k _ => h.intervalIntegrable (k : ℝ) ((k + 1 : ℕ) : ℝ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← F.koopmanAt_nat_apply]
      simpa only [zero_add, Nat.cast_add, Nat.cast_one, add_comm (k : ℝ) 1, id_eq] using
        (F.integral_koopman_shift f h k 0 1).symm

private theorem tendsto_timeAverage_some (F : MeasurePreservingFlow X μ) (f : H)
    (h : Continuous fun t => F.koopmanAt t f) :
    ∃ L : H, Tendsto (F.timeAverage f) atTop (𝓝 L) := by
  let g := ∫ t in 0..1, F.koopmanAt t f
  let K := (F.koopmanAt 1).eqLocus (1 : H →L[ℝ] H)
  let L := (K.orthogonalProjectionOnto g : H)
  have hn : Tendsto (fun n : ℕ => F.timeAverage f (n : ℝ)) atTop (𝓝 L) := by
    have hd := tendsto_birkhoffAverage_koopman (F.measurePreserving_timeMap 1) g
    change Tendsto (fun n : ℕ => birkhoffAverage ℝ (F.koopmanAt 1) id n g) atTop (𝓝 L) at hd
    refine hd.congr' ?_
    filter_upwards with n
    exact (F.timeAverage_nat_eq f h n).symm
  have hf : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
    exact Nat.le_floor ht
  let r : ℝ → ℝ := fun T => T - (⌊T⌋₊ : ℕ)
  have hf₀ : ∀ᶠ T : ℝ in atTop, 1 ≤ T := eventually_ge_atTop 1
  have hpos : ∀ᶠ T : ℝ in atTop, 0 < T := hf₀.mono fun _ ht => zero_lt_one.trans_le ht
  have hr : Tendsto (fun T : ℝ => T⁻¹ * r T) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [hpos] with T ht
      exact mul_nonneg (inv_nonneg.mpr ht.le) (Nat.zero_le_self_sub_floor ht.le)
    · filter_upwards [hpos] with T ht
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Nat.self_sub_floor_lt_one T).le (inv_nonneg.mpr ht.le)
  have hratio : Tendsto (fun T : ℝ => T⁻¹ * (⌊T⌋₊ : ℕ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hpos] with T ht
    dsimp [r]
    rw [mul_sub, inv_mul_cancel₀ ht.ne', sub_sub_cancel]
  let rem : ℝ → H := fun T => T⁻¹ • ∫ t in (⌊T⌋₊ : ℕ)..T, F.koopmanAt t f
  have hrem : Tendsto rem atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun T : ℝ => T⁻¹ * ‖f‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hpos] with T ht
      have hT := Nat.floor_le ht.le
      dsimp [rem]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le)]
      calc
        _ ≤ T⁻¹ * (‖f‖ * |T - (⌊T⌋₊ : ℕ)|) :=
          mul_le_mul_of_nonneg_left (F.norm_orbit_integral_le f _ _) (inv_nonneg.mpr ht.le)
        _ ≤ T⁻¹ * ‖f‖ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hT)]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (Nat.self_sub_floor_lt_one T).le (norm_nonneg f)
    · simpa only [zero_mul] using (tendsto_inv_atTop_zero.mul_const ‖f‖)
  refine ⟨L, ?_⟩
  have hh := (hratio.smul (hn.comp hf)).add hrem
  rw [one_smul, add_zero] at hh
  apply hh.congr'
  filter_upwards [hf₀] with T ht
  have hh₀ : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using ht)
  have hN : (⌊T⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh₀)
  have hs : ((∫ t in (0 : ℝ)..(⌊T⌋₊ : ℝ), F.koopmanAt t f) +
      ∫ t in (⌊T⌋₊ : ℝ)..T, F.koopmanAt t f) = ∫ t in (0 : ℝ)..T, F.koopmanAt t f :=
    intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable 0 (⌊T⌋₊ : ℝ)) (h.intervalIntegrable (⌊T⌋₊ : ℝ) T)
  change (T⁻¹ * (⌊T⌋₊ : ℝ)) • F.timeAverage f (⌊T⌋₊ : ℝ) + rem T = F.timeAverage f T
  simp only [rem, timeAverage, smul_smul, mul_assoc, mul_inv_cancel₀ hN, mul_one, ← smul_add, hs]

private theorem timeAverage_shift_difference (F : MeasurePreservingFlow X μ) (f : H)
    (h : Continuous fun t => F.koopmanAt t f) (s T : ℝ) :
    F.koopmanAt s (F.timeAverage f T) - F.timeAverage f T =
      T⁻¹ • ((∫ t in T..T + s, F.koopmanAt t f) - ∫ t in 0..s, F.koopmanAt t f) := by
  rw [timeAverage, map_smul, F.integral_koopman_shift f h, zero_add, ← smul_sub]
  congr 1
  exact intervalIntegral.integral_interval_sub_interval_comm'
    (h.intervalIntegrable s (T + s)) (h.intervalIntegrable 0 T) (h.intervalIntegrable s 0)

private theorem norm_shift_difference_le (F : MeasurePreservingFlow X μ) (f : H)
    (h : Continuous fun t => F.koopmanAt t f) (s : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ‖F.koopmanAt s (F.timeAverage f T) - F.timeAverage f T‖ ≤ T⁻¹ * (2 * (‖f‖ * |s|)) := by
  rw [F.timeAverage_shift_difference f h, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hT)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖∫ t in T..T + s, F.koopmanAt t f‖ + ‖∫ t in 0..s, F.koopmanAt t f‖ := norm_sub_le _ _
    _ ≤ ‖f‖ * |s| + ‖f‖ * |s| := by
      refine add_le_add ?_ ?_
      · simpa only [add_sub_cancel_left] using F.norm_orbit_integral_le f T (T + s)
      · simpa only [sub_zero] using F.norm_orbit_integral_le f 0 s
    _ = _ := (two_mul _).symm

private theorem inner_timeAverage_of_mem (F : MeasurePreservingFlow X μ) (f v : H)
    (h : Continuous fun t => F.koopmanAt t f) (hv : v ∈ F.invariants)
    {T : ℝ} (hT : T ≠ 0) : inner ℝ v (F.timeAverage f T) = inner ℝ v f := by
  have hv' := (F.mem_invariants v).1 hv
  have he (t : ℝ) : inner ℝ v (F.koopmanAt t f) = inner ℝ v f := by
    have ee := (Lp.compMeasurePreservingₗᵢ ℝ (F.timeMap t)
      (F.measurePreserving_timeMap t)).inner_map_map v f
    change inner ℝ (F.koopmanAt t v) (F.koopmanAt t f) = inner ℝ v f at ee
    simpa only [hv' t] using ee
  change (innerSL ℝ v) (F.timeAverage f T) = inner ℝ v f
  rw [timeAverage, map_smul, ← (innerSL ℝ v).intervalIntegral_comp_comm (h.intervalIntegrable _ _)]
  change T⁻¹ • (∫ t in 0..T, inner ℝ v (F.koopmanAt t f)) = inner ℝ v f
  simp_rw [he, intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hT, one_smul]

/-- **Mean convergence of the Koopman time averages.** For a measure-preserving real flow
and an observable with a continuous Koopman orbit, the Bochner time averages tend in `L²`
to the orthogonal projection onto the subspace fixed by every time map. -/
theorem tendsto_timeAverage_koopman (F : MeasurePreservingFlow X μ) (f : H)
    (h : Continuous fun t => F.koopmanAt t f) :
    Tendsto (F.timeAverage f) atTop (𝓝 (F.invariants.starProjection f)) := by
  obtain ⟨L, hL⟩ := F.tendsto_timeAverage_some f h
  have hfixed : L ∈ F.invariants := by
    rw [F.mem_invariants]
    intro s
    have hdiff : Tendsto (fun T => F.koopmanAt s (F.timeAverage f T) - F.timeAverage f T)
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun T : ℝ => T⁻¹ * (2 * (‖f‖ * |s|)))
        (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        exact F.norm_shift_difference_le f h s hT
      · simpa only [zero_mul] using (tendsto_inv_atTop_zero.mul_const (2 * (‖f‖ * |s|)))
    have ht := ((F.koopmanAt s).continuous.tendsto L).comp hL
    exact sub_eq_zero.mp (tendsto_nhds_unique (ht.sub hL) hdiff)
  have hproj : F.invariants.starProjection f = L := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hfixed
    intro v hv
    have hlim := ((innerSL ℝ v).continuous.tendsto L).comp hL
    have hconst : Tendsto (fun T => (innerSL ℝ v) (F.timeAverage f T)) atTop
        (𝓝 (inner ℝ v f)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (F.inner_timeAverage_of_mem f v h hv hT.ne').symm
    have eq : inner ℝ v L = inner ℝ v f := tendsto_nhds_unique hlim hconst
    rw [real_inner_comm, inner_sub_right, eq, sub_self]
  rwa [hproj]

/-- A measure-preserving flow is ergodic if every measurable set invariant modulo
null sets under every time map is null or conull. On a probability space this is the
zero-or-one measure criterion. -/
def IsErgodic (F : MeasurePreservingFlow X μ) : Prop :=
  ∀ s : Set X, MeasurableSet s → (∀ t : ℝ, F.timeMap t ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0

section Probability

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem invariant_ae (F : MeasurePreservingFlow X μ) {f : H} (hf : f ∈ F.invariants)
    (t : ℝ) : (f : X → ℝ) ∘ F.timeMap t =ᵐ[μ] f := by
  have h := (F.mem_invariants f).1 hf t
  have e := Lp.coeFn_compMeasurePreserving f (F.measurePreserving_timeMap t)
  change (F.koopmanAt t f : X → ℝ) =ᵐ[μ] (f : X → ℝ) ∘ F.timeMap t at e
  rw [h] at e
  exact e.symm

private theorem const_mem_invariants (F : MeasurePreservingFlow X μ) (c : ℝ) :
    Lp.const 2 μ c ∈ F.invariants := by
  rw [F.mem_invariants]
  intro t
  apply Lp.ext
  have hf := Lp.coeFn_const (p := 2) (μ := μ) c
  refine (Lp.coeFn_compMeasurePreserving (Lp.const 2 μ c)
    (F.measurePreserving_timeMap t)).trans ?_
  exact ((F.measurePreserving_timeMap t).quasiMeasurePreserving.ae_eq_comp hf).trans hf.symm

private theorem indicator_mem_invariants (F : MeasurePreservingFlow X μ) {s : Set X}
    (hs : MeasurableSet s) (hinv : ∀ t : ℝ, F.timeMap t ⁻¹' s =ᵐ[μ] s) :
    indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ) ∈ F.invariants := by
  let f : H := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)
  have h : (f : X → ℝ) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  rw [F.mem_invariants]
  intro t
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving f (F.measurePreserving_timeMap t)).trans ?_
  refine ((F.measurePreserving_timeMap t).quasiMeasurePreserving.ae_eq_comp h).trans ?_
  refine (show (s.indicator (fun _ => (1 : ℝ))) ∘ F.timeMap t =ᵐ[μ]
    s.indicator (fun _ => (1 : ℝ)) from ?_).trans h.symm
  filter_upwards [hinv t] with x hx
  change F.timeMap t x ∈ s ↔ x ∈ s at hx
  by_cases hm : x ∈ s
  · simp [Function.comp_apply, Set.indicator_of_mem hm, Set.indicator_of_mem (hx.mpr hm)]
  · simp [Function.comp_apply, Set.indicator_of_notMem hm,
      Set.indicator_of_notMem (fun hm' => hm (hx.mp hm'))]

omit [IsProbabilityMeasure μ] in
private theorem ae_const_of_invariant (F : MeasurePreservingFlow X μ) (he : F.IsErgodic)
    {f : H} (hf : f ∈ F.invariants) : ∃ c : ℝ, (f : X → ℝ) =ᵐ[μ] Function.const X c := by
  have hfm : Measurable (f : X → ℝ) := (Lp.stronglyMeasurable f).measurable
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have hpre (t : ℝ) : F.timeMap t ⁻¹' ((f : X → ℝ) ⁻¹' U) =ᵐ[μ] (f : X → ℝ) ⁻¹' U := by
    filter_upwards [F.invariant_ae hf t] with x hx
    change (f (F.timeMap t x) ∈ U) ↔ (f x ∈ U)
    rw [show f (F.timeMap t x) = f x from hx]
  rcases he ((f : X → ℝ) ⁻¹' U) (hfm hU) hpre with z | zc
  · right
    have hz := ae_eq_empty.mpr z
    filter_upwards [hz] with x hx
    simpa using hx
  · left
    have ho : (f : X → ℝ) ⁻¹' U =ᵐ[μ] (univ : Set X) := ae_eq_univ.mpr zc
    filter_upwards [ho] with x hx
    simpa using hx

private theorem isErgodic_iff_invariants_eq_const (F : MeasurePreservingFlow X μ) :
    F.IsErgodic ↔ ∀ f : H, f ∈ F.invariants ↔ ∃ c : ℝ, f = Lp.const 2 μ c := by
  constructor
  · intro he f
    constructor
    · intro hf
      obtain ⟨c, hc⟩ := F.ae_const_of_invariant he hf
      exact ⟨c, Lp.ext (hc.trans (Lp.coeFn_const 2 μ c).symm)⟩
    · rintro ⟨c, rfl⟩
      exact F.const_mem_invariants c
  · intro h s hs hi
    let f : H := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)
    obtain ⟨c, hc⟩ := (h f).1 (F.indicator_mem_invariants hs hi)
    have hf : (f : X → ℝ) =ᵐ[μ] Function.const X c := hc ▸ Lp.coeFn_const 2 μ c
    have hfi : (f : X → ℝ) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    have he := hfi.symm.trans hf
    by_cases h₁ : c = 1
    · right
      apply ae_eq_univ.mp
      filter_upwards [he] with x hx
      by_cases hm : x ∈ s
      · simp [hm]
      · simp [hm, h₁] at hx
    · left
      apply ae_eq_empty.mp
      filter_upwards [he] with x hx
      by_cases hm : x ∈ s
      · exact (h₁ (by simpa [hm] using hx.symm)).elim
      · simp [hm]

private theorem inner_const_one (f : H) :
    inner ℝ (Lp.const 2 μ (1 : ℝ)) f = ∫ x, f x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((Lp.coeFn_const 2 μ (1 : ℝ)).mono fun x hx => ?_)
  change (Lp.const 2 μ (1 : ℝ) : H) x = 1 at hx
  change inner ℝ ((Lp.const 2 μ (1 : ℝ) : H) x) (f x) = f x
  rw [hx]
  simp

private theorem starProjection_eq_mean_of_const (F : MeasurePreservingFlow X μ)
    (h : ∀ f : H, f ∈ F.invariants ↔ ∃ c : ℝ, f = Lp.const 2 μ c)
    (f : H) : F.invariants.starProjection f = Lp.const 2 μ (∫ x, f x ∂μ) := by
  have hp := F.invariants.starProjection_apply_mem f
  obtain ⟨c, hc⟩ := (h _).1 hp
  have ho := (Submodule.mem_orthogonal _ _).1 (F.invariants.sub_starProjection_mem_orthogonal f)
    _ (F.const_mem_invariants 1)
  have hc' : c = ∫ x, f x ∂μ := by
    rw [inner_sub_right, sub_eq_zero, hc, inner_const_one, inner_const_one] at ho
    have hcmean : (∫ x, (Lp.const 2 μ c : H) x ∂μ) = c := by
      rw [integral_congr_ae (Lp.coeFn_const 2 μ c)]
      change (∫ _ : X, c ∂μ) = c
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    exact hcmean.symm.trans ho.symm
  rw [hc, hc']

/-- **Mean ergodic theorem for probability-preserving flows.** If all Koopman orbits of a
jointly measurable real flow are continuous in `L²`, their Bochner time averages converge to
the orthogonal projection onto the subspace fixed by every time map. Ergodicity is equivalent
both to that subspace consisting of constants and to the projection of every observable being
the constant given by its integral. No pointwise convergence along individual trajectories
is asserted. -/
theorem mean_ergodic_flow (F : MeasurePreservingFlow X μ)
    (h : ∀ f : H, Continuous fun t => F.koopmanAt t f) :
    (∀ f : H, Tendsto (F.timeAverage f) atTop (𝓝 (F.invariants.starProjection f))) ∧
    (F.IsErgodic ↔ ∀ f : H, f ∈ F.invariants ↔ ∃ c : ℝ, f = Lp.const 2 μ c) ∧
    (F.IsErgodic ↔ ∀ f : H, F.invariants.starProjection f = Lp.const 2 μ (∫ x, f x ∂μ)) := by
  have hf := F.isErgodic_iff_invariants_eq_const
  refine ⟨fun f => F.tendsto_timeAverage_koopman f (h f), hf, ?_⟩
  refine ⟨fun he => F.starProjection_eq_mean_of_const (hf.1 he), fun he => hf.2 ?_⟩
  intro f
  refine ⟨fun hf => ⟨∫ x, f x ∂μ, ?_⟩, ?_⟩
  · exact ((Submodule.starProjection_eq_self_iff).2 hf).symm.trans (he f)
  · rintro ⟨c, rfl⟩
    exact F.const_mem_invariants c

end Probability

end MeasurePreservingFlow

end MathlibExt.Dynamics.Ergodic.MeanErgodicFlow
