/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import MathlibExt.Probability.Distributions.StdGaussianHyperplane

/-!
# Gaussian surface area of ellipsoids

Source: AIM workshop Algorithmic convex geometry, problem list,
https://aimath.org/WWN/convexgeometry/convexgeometry.pdf, Problem 11 (R. O'Donnell). UnsolvedMath
record UM-20001298 (`AIM-CONVEX_GEOMETRY-0030`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Gaussian surface area is Kane's `Γ(A) = liminf_{δ → 0} γₙ(A_δ \ A) / δ`, `γₙ` the standard Gaussian
measure on `ℝⁿ` (`stdGaussian`) and `A_δ = {x : d(x, A) ≤ δ}`, valued in `[0, ∞]` so that the liminf
has no junk value. An ellipsoid is `{x : ‖T (x - c)‖ ≤ 1}` with `T` invertible linear, any centre
`c`; it is `{q ≥ 0}` for the degree-2 polynomial `q(x) = 1 - ‖T (x - c)‖²`, i.e. the positive region
of a degree-2 polynomial threshold function. The constant is uniform in `n`.

We use Kane's rotation argument on a finite mesh of angles. On each orbit, a crossing of the
ellipsoid boundary gives a root of a quartic, so at most four mesh intervals contribute. In the
other direction, there is a fixed positive probability of crossing from the outer shell into the
ellipsoid. Comparing these two counts along mesh widths tending to zero gives a dimension-free
constant; we do not need the sharp value.
-/

@[expose] public section

namespace MathlibExt.Probability.EllipsoidGaussianSurfaceAreaAIMConvexGeometryProblem30Wanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- Euclidean space `ℝⁿ`. -/
abbrev En (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The Gaussian surface area `Γ(A) = liminf_{δ → 0⁺} γₙ(A_δ \ A) / δ`, where `γₙ` is the standard
Gaussian measure on `ℝⁿ` and `A_δ = {x | dist(x, A) ≤ δ}` (`Metric.cthickening`), valued in
`[0, ∞]`. -/
noncomputable def gaussianSurfaceArea {n : ℕ} (A : Set (En n)) : ℝ≥0∞ :=
  liminf (fun δ : ℝ => stdGaussian (En n) (Metric.cthickening δ A \ A) / ENNReal.ofReal δ)
    (𝓝[>] (0 : ℝ))

/-- `A` is a (closed, full-dimensional, possibly translated) ellipsoid: `A = {x | ‖T (x - c)‖ ≤ 1}`
for an invertible linear map `T` and a centre `c`. -/
def IsEllipsoid {n : ℕ} (A : Set (En n)) : Prop :=
  ∃ (T : En n ≃L[ℝ] En n) (c : En n), A = {x | ‖T (x - c)‖ ≤ 1}

/-- O'Donnell's question (AIM, Algorithmic convex geometry, Problem 11): the Gaussian surface area
of ellipsoids is bounded by a universal constant, in every dimension. -/
def ellipsoidGaussianSurfaceAreaBounded : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (A : Set (En n)), IsEllipsoid A → gaussianSurfaceArea A ≤ ENNReal.ofReal C

open Set Polynomial
open scoped RealInnerProductSpace

private noncomputable abbrev gauss (n : ℕ) := stdGaussian (En n)

private noncomputable def orbit {n : ℕ} (t : ℝ) (p : En n × En n) : En n :=
  Real.cos t • p.1 + Real.sin t • p.2

private lemma orbit_add {n : ℕ} (s t : ℝ) (p : En n × En n) :
    orbit (s + t) p = orbit t (ContinuousLinearMap.rotation s p) := by
  simp only [orbit, ContinuousLinearMap.rotation_apply, Real.cos_add, Real.sin_add, smul_add,
    smul_smul]
  module

private lemma rotation_preserving (n : ℕ) (s : ℝ) :
    MeasurePreserving (ContinuousLinearMap.rotation s) ((gauss n).prod (gauss n))
      ((gauss n).prod (gauss n)) :=
  ⟨(ContinuousLinearMap.rotation s).continuous.measurable,
    IsGaussian.map_rotation_eq_self (μ := stdGaussian (En n)) integral_id_stdGaussian s⟩

private noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private lemma phase_cos_sin (t : ℝ) :
    ((phase t) ^ 2 + 1) / 2 = phase t * (Real.cos t : ℂ) ∧
      ((phase t) ^ 2 - 1) * (-Complex.I / 2) = phase t * (Real.sin t : ℂ) := by
  have h : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  simp only [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · linear_combination -h / 2 + (Real.sin t : ℂ) ^ 2 * Complex.I_sq / 2
  · linear_combination -Complex.I * h / 2 - ((Real.cos t : ℂ) * Real.sin t +
      Complex.I * (Real.sin t : ℂ) ^ 2 / 2) * Complex.I_sq

private lemma quartic {n : ℕ} (T : En n ≃L[ℝ] En n) (c : En n) (p : En n × En n) :
    ∃ P : ℂ[X], P.natDegree ≤ 4 ∧ ∀ t : ℝ, P.eval (phase t) =
      phase t ^ 2 * ((‖T (orbit t p - c)‖ ^ 2 - 1 : ℝ) : ℂ) := by
  let B : ℂ[X] := (X ^ 2 + 1) * C (1 / 2)
  let D : ℂ[X] := (X ^ 2 - 1) * C (-Complex.I / 2)
  let F (j : Fin n) : ℂ[X] := C ((T p.1 j : ℝ) : ℂ) * B +
    C ((T p.2 j : ℝ) : ℂ) * D - C ((T c j : ℝ) : ℂ) * X
  refine ⟨(∑ j, F j ^ 2) - X ^ 2, ?_, ?_⟩
  · apply (natDegree_sub_le ..).trans (max_le _ _)
    · apply natDegree_sum_le_of_forall_le
      intro i _
      dsimp [F, B, D]
      compute_degree
    · compute_degree
      norm_num
  · intro t
    have hid := phase_cos_sin t
    have hj (j : Fin n) : (F j).eval (phase t) = phase t * (T (orbit t p - c) j : ℂ) := by
      simp only [F, B, D, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one,
        orbit, map_sub, map_add, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      push_cast
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      linear_combination (T p.1 j : ℂ) * hid.1 + (T p.2 j : ℂ) * hid.2
    simp only [eval_sub, eval_finsetSum, eval_pow, eval_X, hj, mul_pow, ← Finset.mul_sum,
      EuclideanSpace.real_norm_sq_eq]
    push_cast
    ring

private noncomputable def cross {n : ℕ} (A : Set (En n)) (t : ℝ) : Set (En n × En n) :=
  {p | p.1 ∉ A ∧ orbit t p ∈ A}

private lemma phase_injective : InjOn phase (Ioc 0 (2 * Real.pi)) := by
  intro a ha b hb hab
  apply Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by simp) ha hb
  apply Circle.ext
  simpa only [phase, Circle.coe_exp] using hab

private lemma crossing_count {n m : ℕ} (T : En n ≃L[ℝ] En n) (c : En n)
    (p : En n × En n) {h : ℝ} (hh : 0 < h) (hm : m * h ≤ 2 * Real.pi) :
    ((Finset.range m).filter (fun (i : ℕ) =>
      1 < ‖T (orbit (i * h) p - c)‖ ∧ ‖T (orbit (((i : ℝ) + 1) * h) p - c)‖ ≤ 1)).card ≤ 4 := by
  classical
  let f (t : ℝ) := ‖T (orbit t p - c)‖
  let S := (Finset.range m).filter (fun (i : ℕ) => 1 < f (i * h) ∧ f (((i : ℝ) + 1) * h) ≤ 1)
  change S.card ≤ 4
  obtain ⟨P, hdeg, hP⟩ := quartic T c p
  have hprops (i : S) := (Finset.mem_filter.mp i.2).2
  have hz (i : S) : ∃ t ∈ Ioc ((i.val : ℝ) * h) (((i.val : ℝ) + 1) * h), f t = 1 := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (show (i.val : ℝ) * h ≤ _ by linarith)
      (show ContinuousOn f _ by dsimp [f, orbit]; fun_prop) ⟨(hprops i).2, (hprops i).1.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun e => (hprops i).1.ne' (e ▸ he)), ht.2⟩, he⟩
  choose r hr he using hz
  have hr' (i : S) : r i ∈ Ioc 0 (2 * Real.pi) := by
    have hi : i.val < m := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
    have hi' : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hi)
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) hh.le).trans_lt (hr i).1,
      (hr i).2.trans ((mul_le_mul_of_nonneg_right hi' hh.le).trans hm)⟩
  have hmono {i j : S} (hij : i.val < j.val) : r i < r j := by
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
    exact ((hr i).2.trans (mul_le_mul_of_nonneg_right hij' hh.le)).trans_lt (hr j).1
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    have hpos := (hprops ⟨i, hi⟩).1
    have hne : P ≠ 0 := by
      intro hzero
      have hv := hP (i * h)
      rw [hzero, eval_zero] at hv
      have hz' := (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
      have hs : f (i * h) ^ 2 - 1 = 0 := by exact_mod_cast hz'
      nlinarith
    let g (i : S) : P.roots.toFinset := ⟨phase (r i), by
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, hP]
      change phase (r i) ^ 2 * ((f (r i) ^ 2 - 1 : ℝ) : ℂ) = 0
      simp [he i]⟩
    have hg : Function.Injective g := by
      intro i j e
      have h := phase_injective (hr' i) (hr' j) (congrArg Subtype.val e)
      apply Subtype.ext
      exact le_antisymm (le_of_not_gt fun h' => (hmono h').ne h.symm)
        (le_of_not_gt fun h' => (hmono h').ne h)
    have hcard := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_coe] at hcard
    exact hcard.trans (P.roots.toFinset_card_le.trans (P.card_roots'.trans hdeg))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private lemma cross_measurable {n : ℕ} {A : Set (En n)} (hA : MeasurableSet A) (h : ℝ) :
    MeasurableSet (cross A h) :=
  (hA.compl.preimage measurable_fst).inter (hA.preimage (by unfold orbit; fun_prop))

private lemma crossing_upper {n m : ℕ} (T : En n ≃L[ℝ] En n) (c : En n)
    {h : ℝ} (hh : 0 < h) (hm : m * h ≤ 2 * Real.pi) :
    (m : ℝ≥0∞) * ((gauss n).prod (gauss n)) (cross {x | ‖T (x - c)‖ ≤ 1} h) ≤ 4 := by
  classical
  let μ := (gauss n).prod (gauss n)
  let A : Set (En n) := {x | ‖T (x - c)‖ ≤ 1}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  let E (i : ℕ) := ContinuousLinearMap.rotation (i * h) ⁻¹' cross A h
  have hmE (i : ℕ) : MeasurableSet (E i) := (cross_measurable hA h).preimage
    (ContinuousLinearMap.rotation _).continuous.measurable
  have hEq (i : ℕ) : μ (E i) = μ (cross A h) :=
    (rotation_preserving n (i * h)).measure_preimage (cross_measurable hA h).nullMeasurableSet
  have hmem (p : En n × En n) (i : ℕ) : p ∈ E i ↔
      1 < ‖T (orbit (i * h) p - c)‖ ∧ ‖T (orbit (((i : ℝ) + 1) * h) p - c)‖ ≤ 1 := by
    change (¬ ‖T (orbit _ p - c)‖ ≤ 1) ∧
      ‖T (orbit h (ContinuousLinearMap.rotation _ p) - c)‖ ≤ 1 ↔ _
    rw [not_le, ← orbit_add, add_mul, one_mul]
  calc (m : ℝ≥0∞) * μ (cross A h) = ∑ i ∈ Finset.range m, μ (E i) := by simp [hEq]
    _ = ∫⁻ p, ∑ i ∈ Finset.range m, (E i).indicator 1 p ∂μ := by
      rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hmE i)]
      simp [hmE]
    _ ≤ ∫⁻ _ : En n × En n, (4 : ℝ≥0∞) ∂μ := by
      refine lintegral_mono fun p => ?_
      simp only [Set.indicator_apply, Pi.one_apply, hmem, Finset.sum_boole]
      exact_mod_cast crossing_count T c p hh hm
    _ = 4 := by simp [μ]

private noncomputable def halfTail : ℝ := (gaussianReal 0 1).real (Ici 2) / 2

private lemma halfTail_pos : 0 < halfTail := by
  refine div_pos (ENNReal.toReal_pos ?_ (measure_ne_top _ _)) (by norm_num)
  intro hz
  have h := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
  simp at h

private lemma exists_cutoff (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : En n, ‖u‖ = 1 →
    ENNReal.ofReal halfTail ≤ gauss n {y | 2 ≤ ⟪u, y⟫ ∧ ‖y‖ ≤ K} := by
  let tail (k : ℕ) : Set (En n) := {y | (k : ℝ) < ‖y‖}
  have hlim := tendsto_measure_iInter_atTop (μ := gauss n) (s := tail)
    (fun k => (measurableSet_lt measurable_const continuous_norm.measurable).nullMeasurableSet)
    (fun i j hij y hy => lt_of_le_of_lt (by exact_mod_cast hij : (i : ℝ) ≤ j) hy)
    ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ k, tail k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
    exact hk.not_gt (mem_iInter.mp hy k)
  rw [hempty, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.mpr halfTail_pos)).exists
  have htail : (gauss n).real (tail k) < halfTail := by
    simpa [measureReal_def, ENNReal.toReal_ofReal halfTail_pos.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hk
  refine ⟨k, Nat.cast_nonneg _, fun u hu => ?_⟩
  let S : Set (En n) := {y | 2 ≤ ⟪u, y⟫}
  let B : Set (En n) := {y | 2 ≤ ⟪u, y⟫ ∧ ‖y‖ ≤ k}
  have hsub : S ⊆ B ∪ tail k := fun y hy => by
    by_cases hy' : ‖y‖ ≤ k
    · exact Or.inl ⟨hy, hy'⟩
    · exact Or.inr (not_le.mp hy')
  have hmass : (gauss n).real S = 2 * halfTail := by
    change (gauss n).real ((fun y => ⟪u, y⟫) ⁻¹' Ici 2) = _
    rw [← map_measureReal_apply (by fun_prop) measurableSet_Ici,
      MathlibExt.Probability.Distributions.StdGaussianHyperplane.map_inner_stdGaussian hu]
    unfold halfTail
    ring
  have h := (measureReal_mono (μ := gauss n) hsub).trans (measureReal_union_le _ _)
  rw [hmass] at h
  change ENNReal.ofReal halfTail ≤ gauss n B
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma small_angle (R : ℝ) : ∀ᶠ h : ℝ in 𝓝[>] 0,
    3 * h / 4 ≤ Real.sin h ∧ |Real.cos h - 1| * R ≤ h / 4 := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  have hs := Real.tendsto_sin_div_nhdsNE_zero.mono_left hle
  have hc := Real.tendsto_one_sub_cos_div_nhdsNE_zero.mono_left hle
  have hc' := hc.abs.mul_const R
  simp only [abs_zero, zero_mul] at hc'
  filter_upwards [self_mem_nhdsWithin, hs.eventually_const_lt (by norm_num : (3 : ℝ) / 4 < 1),
    hc'.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with h hh hs' hc''
  have hh' : 0 < h := hh
  change |(1 - Real.cos h) / h| * R < 1 / 4 at hc''
  rw [abs_div, abs_sub_comm, abs_of_pos hh', div_mul_eq_mul_div, div_lt_iff₀ hh'] at hc''
  rw [lt_div_iff₀ hh'] at hs'
  constructor <;> linarith

-- Concavity bounds the deficit at an exterior point directly from any nearby interior point.
-- In particular, the argument needs neither a nearest-point map nor a measurable normal field.
private lemma shell_direction {n : ℕ} (T : En n ≃L[ℝ] En n) (c : En n) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Metric.cthickening (h / 2) {z | ‖T (z - c)‖ ≤ 1} \
      {z | ‖T (z - c)‖ ≤ 1}, ∃ u : En n, ‖u‖ = 1 ∧ ∀ y : En n,
        2 ≤ ⟪u, y⟫ → ‖y‖ ≤ K → ‖T (orbit h (x, y) - c)‖ ≤ 1 := by
  let L := T.toContinuousLinearMap
  let R := ‖c‖ + ‖T.symm.toContinuousLinearMap‖ + 1
  let M := R + ‖c‖ + 1
  let B := ‖L‖ * (K + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, h * (B ^ 2 * M) < 1 / 2 := by
    have H : Tendsto (fun h : ℝ => h * (B ^ 2 * M)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ _)).mul_const
        (B ^ 2 * M)
    exact H.eventually_lt_const (by norm_num)
  have hone : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hone, small_angle R, small] with h hh hh1 htrig hsmall
  have hh' : 0 < h := hh
  intro x hx
  obtain ⟨p, hp, hxp⟩ := Metric.mem_thickening_iff.mp
    (Metric.cthickening_subset_thickening' hh' (by linarith : h / 2 < h) _ hx.1)
  change ‖T (p - c)‖ ≤ 1 at hp
  have hax : 1 < ‖T (x - c)‖ := lt_of_not_ge hx.2
  rw [dist_eq_norm] at hxp
  have hpc : ‖p - c‖ ≤ ‖T.symm.toContinuousLinearMap‖ := calc
    ‖p - c‖ = ‖T.symm (T (p - c))‖ := by rw [T.symm_apply_apply]
    _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T (p - c)‖ := T.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hxR : ‖x‖ ≤ R := calc
    ‖x‖ = ‖(x - p) + (p - c) + c‖ := by congr 1; abel
    _ ≤ ‖x - p‖ + ‖p - c‖ + ‖c‖ := (norm_add_le ..).trans (by gcongr; exact norm_add_le ..)
    _ ≤ R := by dsimp [R]; linarith only [hxp, hh1, hpc]
  let a := T (x - c)
  let w := L.adjoint a
  have hw (v : En n) : ⟪w, v⟫ = ⟪a, T v⟫ := L.adjoint_inner_left v a
  have hbase : ⟪w, x - c⟫ = ‖a‖ ^ 2 := by rw [hw]; exact real_inner_self_eq_norm_sq _
  have hlow : 1 ≤ ‖w‖ * M := calc
    1 ≤ ‖a‖ ^ 2 := by
      change 1 < ‖a‖ at hax
      linarith only [hax, sq_nonneg (‖a‖ - 1)]
    _ = ⟪w, x - c⟫ := hbase.symm
    _ ≤ ‖w‖ * ‖x - c‖ := real_inner_le_norm _ _
    _ ≤ _ := by gcongr; dsimp [M]; linarith only [hxR, norm_sub_le x c]
  have hwpos : 0 < ‖w‖ := by
    by_contra! h0
    linarith only [hlow, mul_nonpos_of_nonpos_of_nonneg h0 hM.le]
  have expand (v : En n) : ‖T (x + v - c)‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪w, v⟫ + ‖T v‖ ^ 2 := by
    rw [show x + v - c = x - c + v by abel, map_add, norm_add_sq_real, hw]
  have hdeficit : ‖a‖ ^ 2 ≤ 1 + 2 * (‖w‖ * h) := by
    have he := expand (p - x)
    rw [show x + (p - x) = p by abel] at he
    have hi := (abs_le.mp (abs_real_inner_le_norm w (p - x))).1
    rw [norm_sub_rev p x] at hi
    have hp2 : ‖T (p - c)‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) hp 2
    linarith only [hp2, he, hi, sq_nonneg ‖T (p - x)‖,
      mul_le_mul_of_nonneg_left hxp.le hwpos.le]
  let u := -(‖w‖⁻¹) • w
  refine ⟨u, ?_, ?_⟩
  · simp [u, norm_smul, hwpos.ne']
  intro y hy hyK
  have hwy : ⟪w, y⟫ ≤ -(2 * ‖w‖) := by
    change 2 ≤ ⟪-(‖w‖⁻¹) • w, y⟫ at hy
    rw [real_inner_smul_left] at hy
    have hh := mul_le_mul_of_nonneg_left hy hwpos.le
    field_simp [hwpos.ne'] at hh
    linarith only [hh]
  let v := (Real.cos h - 1) • x + Real.sin h • y
  have hvEq : x + v = orbit h (x, y) := by dsimp [v, orbit]; module
  have hs : 0 ≤ Real.sin h := by linarith only [htrig.1, hh']
  have hn : ‖v‖ ≤ (1 + K) * h := calc
    ‖v‖ ≤ ‖(Real.cos h - 1) • x‖ + ‖Real.sin h • y‖ := norm_add_le ..
    _ ≤ |Real.cos h - 1| * R + Real.sin h * K := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]; gcongr
    _ ≤ _ := by linarith only [hh', htrig.2, mul_le_mul_of_nonneg_right (Real.sin_le hh'.le) hK]
  have htv : ‖T v‖ ≤ B * h := (L.le_opNorm v).trans (by
    dsimp only [B]
    linarith only [mul_le_mul_of_nonneg_left hn (norm_nonneg L)])
  have hrem : ‖T v‖ ^ 2 ≤ ‖w‖ * h / 2 := by
    have h1 : B ^ 2 * h ≤ ‖w‖ / 2 := by
      apply (mul_le_mul_iff_of_pos_right hM).mp
      linarith only [hsmall, hlow]
    have h2 : ‖T v‖ ^ 2 ≤ (B * h) ^ 2 := by gcongr
    linarith only [h2, mul_le_mul_of_nonneg_right h1 hh'.le]
  have hcx : (Real.cos h - 1) * ⟪w, x⟫ ≤ ‖w‖ * (h / 4) := calc
    _ ≤ |Real.cos h - 1| * |⟪w, x⟫| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |Real.cos h - 1| * (‖w‖ * R) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_real_inner_le_norm w x).trans (by gcongr)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left htrig.2 hwpos.le]
  have hi : ⟪w, v⟫ ≤ -(5 / 4 * h * ‖w‖) := by
    rw [show v = _ + _ from rfl, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith only [hcx, mul_le_mul_of_nonneg_left hwy hs,
      mul_le_mul_of_nonneg_right htrig.1 hwpos.le]
  rw [← hvEq]
  have he := expand v
  by_contra! hgt
  linarith only [hdeficit, hrem, hi, he, hgt, sq_nonneg (‖T (x + v - c)‖ - 1)]

private lemma crossing_lower {n : ℕ} (T : En n ≃L[ℝ] En n) (c : En n) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, let A := {x | ‖T (x - c)‖ ≤ 1};
      ENNReal.ofReal halfTail * gauss n (Metric.cthickening (h / 2) A \ A) ≤
        ((gauss n).prod (gauss n)) (cross A h) := by
  obtain ⟨K, hK, hprob⟩ := exists_cutoff n
  filter_upwards [shell_direction T c K hK] with h hh
  let A : Set (En n) := {x | ‖T (x - c)‖ ≤ 1}
  let S := Metric.cthickening (h / 2) A \ A
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hS : MeasurableSet S := (Metric.isClosed_cthickening ..).measurableSet.diff hA
  change ENNReal.ofReal halfTail * gauss n S ≤ ((gauss n).prod (gauss n)) (cross A h)
  rw [Measure.prod_apply (cross_measurable hA h)]
  calc ENNReal.ofReal halfTail * gauss n S =
      ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal halfTail) x ∂gauss n :=
        (lintegral_indicator_const hS _).symm
    _ ≤ _ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        obtain ⟨u, hu, hy⟩ := hh x hx
        exact (hprob u hu).trans (measure_mono fun y hmem => ⟨hx.2, hy y hmem.1 hmem.2⟩)
      · simp [Set.indicator_of_notMem hx]

private lemma mesh_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => a / m) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_pos ha (by exact_mod_cast hm)

/--
Resolved true: Kane proved that every degree-`d` polynomial threshold function has Gaussian surface
area at most `d / √(2π)` (Theorem 1.2), in every dimension; an ellipsoid `{x : ‖T (x - c)‖ ≤ 1}` is
the region `{q ≥ 0}` of the degree-2 polynomial `q(x) = 1 - ‖T (x - c)‖²`, so its Gaussian surface
area is at most `√(2/π)`. Source: AIM workshop Algorithmic convex geometry, problem list,
https://aimath.org/WWN/convexgeometry/convexgeometry.pdf, Problem 11 (R. O'Donnell); resolution: D.
M. Kane, The Gaussian surface area and noise sensitivity of degree-d polynomial threshold functions,
Comput. Complexity 20 (2011), 389-412 (CCC 2010), Section 1.3 (definition Γ(A) = liminf_{δ→0}
GaussianVolume(A_δ \ A)/δ) and Theorem 1.2: if f is a degree-d polynomial threshold function then
Γ(f) ≤ d/√(2π); for d = 2 this covers every ellipsoid, with constant 2/√(2π) = √(2/π),
https://doi.org/10.1007/s00037-011-0012-6.
-/
public theorem ellipsoidGaussianSurfaceAreaBounded_holds :
    ellipsoidGaussianSurfaceAreaBounded := by
  refine ⟨4 / (Real.pi * halfTail), ?_⟩
  rintro n A ⟨T, c, rfl⟩
  let A : Set (En n) := {x | ‖T (x - c)‖ ≤ 1}
  unfold gaussianSurfaceArea
  apply liminf_le_of_frequently_le'
  apply (mesh_limit Real.pi_pos).frequently
  apply Eventually.frequently
  filter_upwards [(mesh_limit (mul_pos two_pos Real.pi_pos)).eventually (crossing_lower T c),
    eventually_gt_atTop 0] with m hl hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let δ := Real.pi / m
  have hδ : 0 < δ := div_pos Real.pi_pos hm'
  have hδeq : 2 * Real.pi / m / 2 = δ := by dsimp [δ]; ring
  change ENNReal.ofReal halfTail *
    gauss n (Metric.cthickening (2 * Real.pi / m / 2) A \ A) ≤ _ at hl
  rw [hδeq] at hl
  have hu := crossing_upper (m := m) T c (div_pos (mul_pos two_pos Real.pi_pos) hm')
    (by field_simp; norm_num : (m : ℝ) * (2 * Real.pi / m) ≤ 2 * Real.pi)
  let S := Metric.cthickening δ A \ A
  have hb : (m : ℝ≥0∞) * (ENNReal.ofReal halfTail * gauss n S) ≤ 4 :=
    (mul_le_mul_of_nonneg_left hl (show (0 : ℝ≥0∞) ≤ m from zero_le)).trans hu
  have hr := ENNReal.toReal_mono (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal halfTail_pos.le,
    ENNReal.toReal_ofNat] at hr
  change gauss n S / ENNReal.ofReal δ ≤ _
  rw [← ofReal_measureReal (measure_ne_top (gauss n) S), ← ENNReal.ofReal_div_of_pos hδ]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ hδ (mul_pos Real.pi_pos halfTail_pos)]
  change (gauss n S).toReal * (Real.pi * halfTail) ≤ 4 * (Real.pi / m)
  field_simp [hm'.ne']
  linarith only [hr]

end MathlibExt.Probability.EllipsoidGaussianSurfaceAreaAIMConvexGeometryProblem30Wanted
