/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Leibniz's rule on an open rectangle

Bounded continuous spatial slices and their bounded continuous parameter derivatives give
continuously differentiable integrals without any continuity assumption at a spatial endpoint.
The tagged Riemann formulation below uses zero at the two endpoints.
-/

public section

open MeasureTheory Set Filter Function BoxIntegral
open scoped Topology

namespace OpenRectangleLeibniz

variable {a b c d : ℝ} {f p : ℝ → ℝ → ℝ}

private theorem meas_slice {y : ℝ} (hy : y ∈ Ioo c d)
    (hf : ContinuousOn f.uncurry (Ioo a b ×ˢ Ioo c d)) :
    AEStronglyMeasurable (fun x => f x y) (volume.restrict (Ioo a b)) :=
  (hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, hy⟩)
    ).aestronglyMeasurable measurableSet_Ioo

private theorem cont_int (hf : ContinuousOn f.uncurry (Ioo a b ×ˢ Ioo c d))
    {M : ℝ} (hb : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |f x y| ≤ M) :
    ContinuousOn (fun y => ∫ x in Ioo a b, f x y) (Ioo c d) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound := fun _ => M)
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using meas_slice hz hf
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun x hx => hb x hx z hz)
  · exact integrableOn_const measure_Ioo_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hx, hz⟩)).continuousAt (isOpen_Ioo.mem_nhds hy)

/-- **Continuous differentiability of the integral on an open rectangle.**
Suppose $f$ and $p$ are bounded and continuous on $(a,b)\times(c,d)$ with $a<b$, and for every
interior point $\partial_y f(x,y)=p(x,y)$. Then $G(y)=\int_a^b f(x,y)\,dx$ is $C^1$ on
$(c,d)$ with derivative $\int_a^b p(x,y)\,dx$. These integrals use Lebesgue length; no endpoint
data or bounds on those data are required.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.8, p. 70, with Riemann integrals. The Lebesgue-length formulation is derived
here. -/
theorem contDiffOn_intervalIntegral (hab : a < b)
    (hf : ContinuousOn f.uncurry (Ioo a b ×ˢ Ioo c d))
    (hp : ContinuousOn p.uncurry (Ioo a b ×ˢ Ioo c d))
    {M N : ℝ} (hb : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |f x y| ≤ M)
    (hbp : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |p x y| ≤ N)
    (hd : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, HasDerivAt (f x) (p x y) y) :
    ContDiffOn ℝ 1 (fun y => ∫ x in a..b, f x y) (Ioo c d) ∧
      ∀ y ∈ Ioo c d, HasDerivAt (fun z => ∫ x in a..b, f x z) (∫ x in a..b, p x y) y := by
  simp_rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hD (y) (hy : y ∈ Ioo c d) : HasDerivAt (fun z => ∫ x in Ioo a b, f x z)
      (∫ x in Ioo a b, p x y) y := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo a b))
      (F := fun z x => f x z) (F' := fun z x => p x z) (bound := fun _ => N)
      (isOpen_Ioo.mem_nhds hy) _ _ (meas_slice hy hp) _
      (integrableOn_const measure_Ioo_lt_top.ne) _).2
    · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using meas_slice hz hf
    · apply (integrableOn_const (C := M) measure_Ioo_lt_top.ne).mono' (meas_slice hy hf)
      exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hb x hx y hy
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hbp x hx
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hd x hx
  refine ⟨(contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr ⟨?_, ?_⟩, hD⟩
  · exact fun y hy => (hD y hy).differentiableAt.differentiableWithinAt
  · exact (cont_int hp hbp).congr fun y hy =>
      (hD y hy).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn y hy)

private abbrev seg (a b : ℝ) (h : a < b) : Box (Fin 1) := ⟨fun _ => a, fun _ => b, fun _ => h⟩

/-- **Tagged Riemann integral of a bounded slice continuous on the interior.**
If $a<b$ and $u$ is bounded and continuous on $(a,b)$, extend its restriction by zero at the
endpoints and outside the interval. The tagged Riemann integral on $[a,b]$ of that extension
exists and equals the Lebesgue interval integral of $u$ even when $u$ has no endpoint limits.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.8, p. 70, poses the open-rectangle parameter problem. This slice lemma and the comparison
with Lebesgue length using zero endpoint values are derived here. -/
theorem hasIntegral_open_slice (hab : a < b) {u : ℝ → ℝ} (hu : ContinuousOn u (Ioo a b))
    {M : ℝ} (hb : ∀ x ∈ Ioo a b, |u x| ≤ M) :
    HasIntegral (Box.mk (ι := Fin 1) (fun _ => a) (fun _ => b) (fun _ => hab))
      IntegrationParams.Riemann (fun z => (Ioo a b).indicator u (z 0)) BoxAdditiveMap.volume
      (∫ x in a..b, u x) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  let g := (Ioo a b).indicator u
  have he : e ⁻¹' Ioc a b = (seg a b hab : Set (Fin 1 → ℝ)) := by
    ext z; change z 0 ∈ Ioc a b ↔ ∀ i : Fin 1, z i ∈ Ioc a b
    exact ⟨fun h i => Subsingleton.elim i 0 ▸ h, fun h => h 0⟩
  have hme := volume_preserving_funUnique (Fin 1) ℝ
  have hI := hme.setIntegral_preimage_emb e.measurableEmbedding g (Ioc a b)
  change (∫ z in e ⁻¹' Ioc a b, g (z 0)) = _ at hI
  rw [he] at hI
  have heq : (∫ x in Ioc a b, g x) = ∫ x in a..b, u x := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]; exact setIntegral_congr_fun measurableSet_Ioo
        (fun x hx => indicator_of_mem hx u)
  rw [← heq, ← hI]
  unfold BoxAdditiveMap.volume
  apply AEContinuous.hasBoxIntegral
  · refine ⟨max 0 M, fun z _ => ?_⟩
    by_cases hz : z 0 ∈ Ioo a b
    · simpa [g, hz, Real.norm_eq_abs] using (hb _ hz).trans (le_max_right 0 M)
    · simp [hz]
  · have hgc : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt g x := by
      filter_upwards [volume.ae_ne a, volume.ae_ne b] with x hxa hxb
      apply ContinuousOn.continuousAt_indicator _ _
      · simpa [isOpen_Ioo.interior_eq] using hu
      · rw [isOpen_Ioo.frontier_eq, closure_Ioo hab.ne]; intro hx
        exact hx.2 ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hxa), lt_of_le_of_ne hx.1.2 hxb⟩
    filter_upwards [hme.quasiMeasurePreserving.ae hgc] with z hz
    exact hz.comp (continuous_apply 0).continuousAt

/-- **Leibniz's rule for tagged Riemann integrals on an open rectangle.**
Suppose $a<b$, $f$ and its parameter derivative $p$ are bounded and continuous on
$(a,b)\times(c,d)$. Extend their spatial slices by zero at the endpoints. For $c<y<d$ the tagged
Riemann integral of $f(\cdot,y)$ exists, defines a $C^1$ function of $y$, and its derivative
is the tagged Riemann integral of $p(\cdot,y)$.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.8, p. 70, which refers to [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/),
§7.5, Exercise 7.5.18, p. 295. The explicit zero endpoint convention for tagged sums is derived
here. -/
theorem tagged_leibniz (hab : a < b) (hf : ContinuousOn f.uncurry (Ioo a b ×ˢ Ioo c d))
    (hp : ContinuousOn p.uncurry (Ioo a b ×ˢ Ioo c d)) {M N : ℝ}
    (hb : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |f x y| ≤ M)
    (hbp : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |p x y| ≤ N)
    (hd : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, HasDerivAt (f x) (p x y) y) :
    let I := Box.mk (ι := Fin 1) (fun _ => a) (fun _ => b) (fun _ => hab)
    let T := fun (v : ℝ → ℝ → ℝ) (y : ℝ) => integral I IntegrationParams.Riemann
      (fun z => (Ioo a b).indicator (fun x => v x y) (z 0)) BoxAdditiveMap.volume
    ContDiffOn ℝ 1 (T f) (Ioo c d) ∧ ∀ y ∈ Ioo c d,
      HasIntegral I IntegrationParams.Riemann (fun z => (Ioo a b).indicator (fun x => f x y) (z 0))
        BoxAdditiveMap.volume (T f y) ∧
      HasIntegral I IntegrationParams.Riemann (fun z => (Ioo a b).indicator (fun x => p x y) (z 0))
        BoxAdditiveMap.volume (T p y) ∧ HasDerivAt (T f) (T p y) y := by
  dsimp only
  have slice {v : ℝ → ℝ → ℝ} {K : ℝ} (hv : ContinuousOn v.uncurry (Ioo a b ×ˢ Ioo c d))
      (hK : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |v x y| ≤ K) (y) (hy : y ∈ Ioo c d) :=
    hasIntegral_open_slice (u := fun x => v x y) hab
      (hv.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, hy⟩)) (fun x hx => hK x hx y hy)
  obtain ⟨hC, hD⟩ := contDiffOn_intervalIntegral hab hf hp hb hbp hd
  refine ⟨hC.congr fun y hy => (slice hf hb y hy).integral_eq, fun y hy => ?_⟩
  have h₁ := slice hf hb y hy
  have h₂ := slice hp hbp y hy
  refine ⟨h₁.integrable.hasIntegral, h₂.integrable.hasIntegral, ?_⟩
  rw [h₂.integral_eq]
  apply (hD y hy).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using (slice hf hb z hz).integral_eq

end OpenRectangleLeibniz
