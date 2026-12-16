/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianTail
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Laws clamped to an interval

For real numbers `a < b`, clamping `x ↦ max a (min b x)` maps `ℝ` onto `[a, b]`: it is Mathlib's
`Set.projIcc a b` followed by the inclusion of `[a, b]` into `ℝ`. For a measure `μ` on `ℝ`, the
image of `μ` under clamping puts the mass of `(-∞, a]` at `a`, the mass of `[b, ∞)` at `b`, and
agrees with `μ` on `(a, b)`.

## Main results

* `MeasureTheory.Measure.map_max_min_eq`: for `a < b`, the clamped law is
  `μ (Iic a) • dirac a + μ.restrict (Ioo a b) + μ (Ici b) • dirac b`.
* `MeasureTheory.Measure.map_max_min_singleton_left` and
  `MeasureTheory.Measure.map_max_min_singleton_right`: for `a < b`, the clamped law gives `{a}`
  the mass `μ (Iic a)` and `{b}` the mass `μ (Ici b)`.
* `MeasureTheory.Measure.map_max_min_of_subset_Ioo`: for `a < b`, the clamped law agrees with `μ`
  on every measurable subset of `(a, b)`.
* `MeasureTheory.Measure.map_max_min_compl_Icc`: for `a ≤ b`, the clamped law gives no mass to
  the complement of `[a, b]`.
* `ProbabilityTheory.gaussianReal_Iic_mean_eq_half`: for `v ≠ 0`, the normal law `N(m, v)` gives
  `(-∞, m]` the mass `1 / 2`.
* `ProbabilityTheory.gaussianReal_map_max_min_singleton_left_of_eq`: for `v ≠ 0` and `a < b`, the
  normal law `N(a, v)` clamped to `[a, b]` gives `{a}` the mass `1 / 2`.

## References

* A. Sottoriva, H. Kang, Z. Ma, T. A. Graham, M. P. Salomon, J. Zhao, P. Marjoram, K. Siegmund,
  M. F. Press, D. Shibata and C. Curtis, "A Big Bang model of human colorectal tumor growth",
  *Nature Genetics* 47 (2015), 209–216, Online Methods, "Computational framework", second
  paragraph (Gaussian fitness changes with the fitness ranging from 1 to 5),
  <https://doi.org/10.1038/ng.3214>, PMCID PMC4575589.
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {a b : ℝ}

/-- **Clamping to an interval is measurable.** For real numbers `a` and `b`, the clamping map
`x ↦ max a (min b x)` is measurable.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem measurable_max_min (a b : ℝ) : Measurable fun x : ℝ => max a (min b x) :=
  measurable_const.max (measurable_const.min measurable_id)

/-- **Law of a clamped variable.** Let `a < b` be real numbers and `μ` a measure on `ℝ`. The
image of `μ` under the clamping map `x ↦ max a (min b x)` is
`μ (Iic a) • dirac a + μ.restrict (Ioo a b) + μ (Ici b) • dirac b`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem map_max_min_eq (μ : Measure ℝ) (hab : a < b) :
    μ.map (fun x => max a (min b x)) =
      μ (Iic a) • dirac a + μ.restrict (Ioo a b) + μ (Ici b) • dirac b := by
  have hf := measurable_max_min a b
  have hdisj : Disjoint (Iic a) (Ioo a b) :=
    Set.disjoint_left.2 fun x hx hy => absurd hy.1 (not_lt.2 hx)
  have hsplit : μ = μ.restrict (Iic a) + μ.restrict (Ioo a b) + μ.restrict (Ici b) := by
    rw [← restrict_union hdisj measurableSet_Ioo, Iic_union_Ioo_eq_Iio hab, ← compl_Ici,
      add_comm, restrict_add_restrict_compl measurableSet_Ici]
  have hleft : (μ.restrict (Iic a)).map (fun x => max a (min b x)) = μ (Iic a) • dirac a := by
    rw [map_congr (g := fun _ => a)
      (ae_restrict_of_forall_mem measurableSet_Iic fun x (hx : x ≤ a) => by
        simp only
        rw [min_eq_right (hx.trans hab.le), max_eq_left hx]),
      map_const, restrict_apply_univ]
  have hmid : (μ.restrict (Ioo a b)).map (fun x => max a (min b x)) = μ.restrict (Ioo a b) := by
    rw [map_congr (g := id)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x (hx : x ∈ Ioo a b) => by
        simp only [id]
        rw [min_eq_right hx.2.le, max_eq_right hx.1.le]),
      map_id]
  have hright : (μ.restrict (Ici b)).map (fun x => max a (min b x)) = μ (Ici b) • dirac b := by
    rw [map_congr (g := fun _ => b)
      (ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : b ≤ x) => by
        simp only
        rw [min_eq_left hx, max_eq_right hab.le]),
      map_const, restrict_apply_univ]
  conv_lhs => rw [hsplit]
  rw [Measure.map_add _ _ hf, Measure.map_add _ _ hf, hleft, hmid, hright]

/-- **Mass of the clamped law at the lower end.** Let `a < b` be real numbers and `μ` a measure on
`ℝ`. The image of `μ` under `x ↦ max a (min b x)` gives `{a}` the mass `μ (Iic a)`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem map_max_min_singleton_left (μ : Measure ℝ) (hab : a < b) :
    μ.map (fun x => max a (min b x)) {a} = μ (Iic a) := by
  rw [map_max_min_eq μ hab]
  have hI : ({a} : Set ℝ) ∩ Ioo a b = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_Ioo, mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h, -⟩
    exact lt_irrefl _ h
  simp [restrict_apply (measurableSet_singleton a), hI, hab.ne]

/-- **Mass of the clamped law at the upper end.** Let `a < b` be real numbers and `μ` a measure on
`ℝ`. The image of `μ` under `x ↦ max a (min b x)` gives `{b}` the mass `μ (Ici b)`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem map_max_min_singleton_right (μ : Measure ℝ) (hab : a < b) :
    μ.map (fun x => max a (min b x)) {b} = μ (Ici b) := by
  rw [map_max_min_eq μ hab]
  have hI : ({b} : Set ℝ) ∩ Ioo a b = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_Ioo, mem_empty_iff_false, iff_false]
    rintro ⟨rfl, -, h⟩
    exact lt_irrefl _ h
  simp [restrict_apply (measurableSet_singleton b), hI, hab.ne']

/-- **The clamped law inside the interval.** Let `a < b` be real numbers, `μ` a measure on `ℝ`,
and `s` a measurable subset of `(a, b)`. The image of `μ` under `x ↦ max a (min b x)` gives `s`
the mass `μ s`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem map_max_min_of_subset_Ioo (μ : Measure ℝ) (hab : a < b) {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : s ⊆ Ioo a b) :
    μ.map (fun x => max a (min b x)) s = μ s := by
  rw [map_max_min_eq μ hab]
  have ha : a ∉ s := fun h => lt_irrefl _ (hsub h).1
  have hb : b ∉ s := fun h => lt_irrefl _ (hsub h).2
  simp [restrict_apply hs, inter_eq_left.2 hsub, ha, hb]

/-- **The clamped law lives on the interval.** Let `a ≤ b` be real numbers and `μ` a measure on
`ℝ`. The image of `μ` under `x ↦ max a (min b x)` gives the complement of `[a, b]` mass `0`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem map_max_min_compl_Icc (μ : Measure ℝ) (hab : a ≤ b) :
    μ.map (fun x => max a (min b x)) (Icc a b)ᶜ = 0 := by
  rw [map_apply (measurable_max_min a b) measurableSet_Icc.compl]
  have h : (fun x : ℝ => max a (min b x)) ⁻¹' (Icc a b)ᶜ = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_not]
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  rw [h, measure_empty]

end MeasureTheory.Measure

namespace ProbabilityTheory

open MeasureTheory

/-- **Half of a normal law lies below its mean.** For a real `m` and a variance `v ≠ 0`, the
normal law `N(m, v)` gives `(-∞, m]` the mass `1 / 2`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem gaussianReal_Iic_mean_eq_half (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v (Iic m) = 1 / 2 := by
  have hmap : (gaussianReal 0 v).map (· + m) = gaussianReal m v := by
    rw [gaussianReal_map_add_const, zero_add]
  have hpre : (· + m) ⁻¹' Iic m = Iic (0 : ℝ) := by
    ext x
    simp
  rw [← hmap, Measure.map_apply (measurable_add_const m) measurableSet_Iic, hpre, ← compl_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, gaussianReal_Ioi_zero hv, one_div,
    ENNReal.one_sub_inv_two]

/-- **A normal law centred at the lower end of a clamp.** Let `a < b` be real numbers and
`v ≠ 0`. The normal law `N(a, v)` clamped by `x ↦ max a (min b x)` gives `{a}` the mass `1 / 2`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem gaussianReal_map_max_min_singleton_left_of_eq {a b : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hab : a < b) : (gaussianReal a v).map (fun x => max a (min b x)) {a} = 1 / 2 := by
  rw [Measure.map_max_min_singleton_left _ hab, gaussianReal_Iic_mean_eq_half a hv]

end ProbabilityTheory
