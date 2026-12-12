/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.DarbouxIntegral
public import Mathlib.Analysis.BoxIntegral.Integrability
import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion
import MathlibExt.Analysis.StieltjesRSIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.Irrational

/-!
# Riemann slices selected by rational heights

On a symmetric rectangle the horizontal sections of the rational-height example integrate to
zero. The vertical Darboux integrals are different unless the abscissa is zero, and the planar
function is not tagged Riemann integrable.
-/

@[expose] public section

open Set Metric Filter MeasureTheory BoxIntegral MathlibExt.Analysis.Integration
open scoped Topology

namespace DirichletSliceIntegrals

/-- **The coordinate function selected by rational heights.**
At a point $(x,y)$ of the real plane, the value is $x$ if $y$ is rational and zero otherwise.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.2, Exercise
10.2.8, p. 107, defines this function on $[-1,1]\times[0,1]$. Its extension to other
rectangles by the same formula is derived here. -/
noncomputable def heightSwitch (x y : ℝ) : ℝ := (range ((↑) : ℚ → ℝ)).indicator (fun _ => x) y

private theorem two_values (x : ℝ) {a b : ℝ} (hab : a < b) :
    heightSwitch x '' Icc a b = {x, 0} := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨y, -, rfl⟩
    by_cases hy : y ∈ range ((↑) : ℚ → ℝ) <;> simp [heightSwitch, hy]
  · intro v hv
    rcases hv with rfl | hv
    · obtain ⟨q, ha, hb⟩ := exists_rat_btwn hab
      exact ⟨q, ⟨ha.le, hb.le⟩, indicator_of_mem (mem_range_self q) _⟩
    · obtain rfl : v = 0 := hv
      obtain ⟨y, hy, ha, hb⟩ := exists_irrational_btwn hab
      exact ⟨y, ⟨ha.le, hb.le⟩, indicator_of_notMem hy _⟩

/-- **Vertical Darboux integrals of the rational-height example.**
Fix a real abscissa $x$ and $a<b$. On $[a,b]$ the vertical section is $x$ at rational heights
and zero at irrational heights. Its lower and upper Darboux integrals are respectively
$(b-a)\min(x,0)$ and $(b-a)\max(x,0)$. It is Riemann integrable exactly when $x=0$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.2, Exercise 10.2.8(a,b), p. 107, with height interval $[0,1]$ and $-1\le x\le1$.
The formulas and extension to all nondegenerate intervals are derived here. -/
theorem vertical_darboux (x : ℝ) {a b : ℝ} (hab : a < b) :
    lowerDarbouxIntegral (heightSwitch x) a b = min x 0 * (b - a) ∧
      upperDarbouxIntegral (heightSwitch x) a b = max x 0 * (b - a) ∧
      (RiemannIntegrable (heightSwitch x) a b ↔ x = 0) := by
  let : Nonempty (Partition a b) := ⟨Partition.uniform hab 1 one_pos⟩
  have sums (P : Partition a b) : lowerDarbouxSum (heightSwitch x) P = min x 0 * (b - a) ∧
      upperDarbouxSum (heightSwitch x) P = max x 0 * (b - a) := by
    have he (i : Fin P.n) := two_values x (P.ordered (Fin.castSucc_lt_succ (i := i)))
    constructor <;> simp only [lowerDarbouxSum, upperDarbouxSum, he, csInf_pair, csSup_pair,
      ← Finset.mul_sum, P.sum_sub_eq]
  have hl : lowerDarbouxIntegral (heightSwitch x) a b = min x 0 * (b - a) := by
    simp only [lowerDarbouxIntegral, fun P => (sums P).1, ciSup_const]
  have hu : upperDarbouxIntegral (heightSwitch x) a b = max x 0 * (b - a) := by
    simp only [upperDarbouxIntegral, fun P => (sums P).2, ciInf_const]
  refine ⟨hl, hu, ?_⟩
  rw [RiemannIntegrable, two_values x hab, hl, hu]
  constructor
  · rintro ⟨-, -, he⟩
    have h := (mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') he)
    rcases le_total x 0 with hx | hx
    · simpa only [min_eq_left hx, max_eq_right hx] using h
    · simpa only [min_eq_right hx, max_eq_left hx] using h.symm
  · rintro rfl; simp

private noncomputable abbrev segment (a b : ℝ) (h : a < b) : Box (Fin 1) :=
  ⟨fun _ => a, fun _ => b, fun _ => h⟩

private theorem tagged_interval {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    HasIntegral (segment a b hab) IntegrationParams.Riemann (fun z => f (z 0)) BoxAdditiveMap.volume
      (∫ t in a..b, f t) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : e ⁻¹' Ioc a b = (segment a b hab : Set (Fin 1 → ℝ)) := by
    ext z; change z 0 ∈ Ioc a b ↔ ∀ i : Fin 1, z i ∈ Ioc a b
    exact ⟨fun h i => Subsingleton.elim i 0 ▸ h, fun h => h 0⟩
  have H := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb e.measurableEmbedding
    f (Ioc a b)
  change (∫ z in e ⁻¹' Ioc a b, f (z 0)) = _ at H
  rw [he] at H
  rw [intervalIntegral.integral_of_le hab.le, ← H]
  have hc : ContinuousOn (fun z : Fin 1 → ℝ => f (z 0)) (Box.Icc (segment a b hab)) :=
    (hf.comp (continuous_apply 0)).continuousOn
  unfold BoxAdditiveMap.volume
  exact hc.hasBoxIntegral (volume : Measure (Fin 1 → ℝ)) IntegrationParams.Riemann

local notation "X" => (Box.mk (ι := Fin 1) (fun _ => (-1 : ℝ)) (fun _ => 1) (fun _ => by norm_num))
local notation "Y" => (Box.mk (ι := Fin 1) 0 1 (fun _ => zero_lt_one))
local notation "xIntegral" f => integral X IntegrationParams.Riemann (fun z => f (z 0))
  BoxAdditiveMap.volume

private theorem section_integral (y : ℝ) :
    HasIntegral X IntegrationParams.Riemann (fun z => heightSwitch (z 0) y)
      BoxAdditiveMap.volume 0 := by
  classical
  by_cases hy : y ∈ range ((↑) : ℚ → ℝ)
  · simp only [heightSwitch, indicator_of_mem hy]
    have H := tagged_interval (f := id) continuous_id (show (-1 : ℝ) < 1 by norm_num)
    simpa [id_def, integral_id] using H
  · simp only [heightSwitch, indicator_of_notMem hy]; exact hasIntegral_zero

/-- **The horizontal iterated integral exists and the two vertical envelopes give opposite values.**
Let $f(x,y)=x$ at rational heights and $f(x,y)=0$ otherwise on $[-1,1]\times[0,1]$. Every
horizontal tagged Riemann integral is zero and their tagged integral in $y$ is zero. Taking
the upper vertical Darboux integral first gives a function of $x$ with tagged integral $1/2$;
taking the lower vertical Darboux integral first gives one with tagged integral $-1/2$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.2, Exercise 10.2.8(a,b), p. 107. The numerical values and tagged formulations are derived here.
-/
theorem iterated_values :
    (∀ y : ℝ, HasIntegral X IntegrationParams.Riemann (fun z => heightSwitch (z 0) y)
      BoxAdditiveMap.volume 0) ∧
    HasIntegral Y IntegrationParams.Riemann (fun z => xIntegral (fun x => heightSwitch x (z 0)))
      BoxAdditiveMap.volume 0 ∧
    HasIntegral X IntegrationParams.Riemann (fun z => upperDarbouxIntegral (heightSwitch (z 0)) 0 1)
      BoxAdditiveMap.volume (1 / 2) ∧
    HasIntegral X IntegrationParams.Riemann (fun z => lowerDarbouxIntegral (heightSwitch (z 0)) 0 1)
      BoxAdditiveMap.volume (-(1 / 2)) := by
  refine ⟨section_integral, ?_, ?_, ?_⟩
  · simp only [fun y => (section_integral y).integral_eq]; exact hasIntegral_zero
  · have h := tagged_interval (f := fun x => max x 0) (continuous_id.max continuous_const)
      (show (-1 : ℝ) < 1 by norm_num)
    have hc : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
    have hl : (∫ x in (-1 : ℝ)..0, max x 0) = ∫ _ in (-1 : ℝ)..0, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; rw [uIcc_of_le (by norm_num)]
      exact fun x hx => max_eq_right hx.2
    have hr : (∫ x in (0 : ℝ)..1, max x 0) = ∫ x in (0 : ℝ)..1, x := by
      apply intervalIntegral.integral_congr; rw [uIcc_of_le zero_le_one]
      exact fun x hx => max_eq_left hx.1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1), hl, hr, integral_id] at h
    simpa [fun x => (vertical_darboux x zero_lt_one).2.1] using h
  · have hc : Continuous (fun x : ℝ => min x 0) := continuous_id.min continuous_const
    have h := tagged_interval hc (show (-1 : ℝ) < 1 by norm_num)
    have hl : (∫ x in (-1 : ℝ)..0, min x 0) = ∫ x in (-1 : ℝ)..0, x := by
      apply intervalIntegral.integral_congr; rw [uIcc_of_le (by norm_num)]
      exact fun x hx => min_eq_left hx.2
    have hr : (∫ x in (0 : ℝ)..1, min x 0) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; rw [uIcc_of_le zero_le_one]
      exact fun x hx => min_eq_right hx.1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1), hl, hr, integral_id] at h
    simpa [fun x => (vertical_darboux x zero_lt_one).1, div_eq_mul_inv] using h

private theorem constant_on_dense {f : ℝ → ℝ} {y v : ℝ} (hf : ContinuousAt f y) {s : Set ℝ}
    (hs : Dense s) (he : ∀ z ∈ s, f z = v) : f y = v := by
  have hx := (hf.continuousWithinAt (s := s)).mem_closure_image (hs y)
  have hsub : closure (f '' s) ⊆ {v} := closure_minimal (image_subset_iff.mpr he) isClosed_singleton
  exact hsub hx

private theorem discontinuous_height {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    ¬ContinuousAt (heightSwitch x) y := by
  intro hf
  have hr : heightSwitch x y = x := constant_on_dense hf Rat.denseRange_cast
    (fun _ h => indicator_of_mem h _)
  have hi : heightSwitch x y = 0 := constant_on_dense hf dense_irrational
    (fun _ h => indicator_of_notMem h _)
  exact hx (hr.symm.trans hi)

local notation "R" => (Box.mk (ι := Fin 2) ![-1, 0] 1
  (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩))

/-- **Nonintegrability on the full rectangle.**
On $[-1,1]\times[0,1]$ let $f(x,y)=x$ for rational $y$ and $f(x,y)=0$ otherwise. This
function has no tagged Riemann integral on the rectangle.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.2, Exercise 10.2.8(a,c), p. 107. The source suggests Fubini; the tagged nonintegrability
here follows instead from the discontinuity criterion. -/
theorem not_integrable_rectangle : ¬ BoxIntegral.Integrable R IntegrationParams.Riemann
    (fun z => heightSwitch (z 0) (z 1)) BoxAdditiveMap.volume := by
  let U := (univ : Set (Fin 2)).pi (fun _ => Ioo (0 : ℝ) 1)
  have hop : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hp : 0 < volume U := hop.measure_pos volume ⟨fun _ => 1 / 2, fun _ _ => by norm_num⟩
  have hsub : U ⊆ Box.Icc R := by
    intro z hz
    refine ⟨fun i => ?_, fun i => (hz i trivial).2.le⟩
    have h : 0 < z i := (hz i trivial).1
    fin_cases i <;> simp_all <;> linarith
  intro h
  have hnull := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann h
  apply hp.ne' (measure_mono_null (s := U) _ hnull)
  intro z hz
  refine ⟨hsub hz, fun hc => ?_⟩
  have hA := hc.continuousAt (mem_of_superset (hop.mem_nhds hz) hsub)
  have hmap : Continuous (fun t : ℝ => Function.update z (1 : Fin 2) t) :=
    continuous_const.update 1 continuous_id
  have H := hA.comp_of_eq hmap.continuousAt (Function.update_eq_self (1 : Fin 2) z)
  exact discontinuous_height (hz 0 trivial).1.ne' (z 1) (by
    simpa [Function.comp_def, Function.update] using H)

end DirichletSliceIntegrals
