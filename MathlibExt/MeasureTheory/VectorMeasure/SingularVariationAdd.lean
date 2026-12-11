/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation
import Mathlib.Tactic.TFAE

/-!
# Total variation on disjoint measurable carriers

A separator for two vector measures also separates their variations. On either side of this
separator the variation of the sum agrees with the variation of the only surviving summand.
-/

public section

open Set MeasureTheory

namespace MeasureTheory

variable {X V W : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- **Mutual singularity is detected by the total variation measures.**
Let $v,w$ be countably additive measures on one measurable space, taking values in possibly
different normed abelian groups. They are mutually singular if and only if $|v|$ and $|w|$
are mutually singular. For vector measures, a measurable separator is a set on which every
measurable subset has zero $v$-mass and whose complement has that property for $w$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 3(a,b),
p. 278, https://measure.axler.net/; the source concerns complex measures. The version for
two normed groups is derived here using the criterion for zero variation. -/
theorem VectorMeasure.mutuallySingular_iff_variations (v : VectorMeasure X V)
    (w : VectorMeasure X W) : v ⟂ᵥ w ↔ v.variation ⟂ₘ w.variation := by
  constructor
  · rintro ⟨s, hs, hv, hw⟩
    exact ⟨s, hs, (variation_apply_eq_zero hs).2 (fun t ht _ ↦ hv t ht),
      (variation_apply_eq_zero hs.compl).2 (fun t ht _ ↦ hw t ht)⟩
  · rintro ⟨s, hs, hv, hw⟩
    exact MutuallySingular.mk s hs ((variation_apply_eq_zero hs).1 hv)
      ((variation_apply_eq_zero hs.compl).1 hw)

/-- **Three descriptions of singularity for complex measures.**
For complex measures $v,w$ on a common measurable space the following are equivalent:
$v$ and $w$ are mutually singular; their total variations are mutually singular; and both
the real signed part and the imaginary signed part of $v$ are mutually singular to $w$.
Mutual singularity means that the two measures are carried by disjoint measurable sets.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 3,
p. 278, https://measure.axler.net/. -/
theorem ComplexMeasure.mutuallySingular_variations_parts_tfae (v w : ComplexMeasure X) :
    List.TFAE [v ⟂ᵥ w, v.variation ⟂ₘ w.variation, v.re ⟂ᵥ w ∧ v.im ⟂ᵥ w] := by
  tfae_have 1 ↔ 2 := v.mutuallySingular_iff_variations w
  tfae_have 2 ↔ 3 := by
    rw [v.re.mutuallySingular_iff_variations w, v.im.mutuallySingular_iff_variations w]
    exact ⟨fun h ↦ ⟨h.mono v.variation_re_le le_rfl, h.mono v.variation_im_le le_rfl⟩,
      fun ⟨hr, hi⟩ ↦ (hr.add_left hi).mono v.variation_le_re_add_im le_rfl⟩
  tfae_finish

/-- **Variation is additive on mutually singular vector measures.**
If two measures $v,w$ on one measurable space take values in the same normed abelian group
and are mutually singular, their sum satisfies $|v+w|=|v|+|w|$ as positive measures.
No bound on the total mass of either variation is assumed.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 4,
p. 278, https://measure.axler.net/; the normed-group version is derived here from restriction
to the two measurable carriers. -/
theorem VectorMeasure.variation_add_of_mutuallySingular {v w : VectorMeasure X V} (h : v ⟂ᵥ w) :
    (v + w).variation = v.variation + w.variation := by
  obtain ⟨s, hs, hv, hw⟩ := (v.mutuallySingular_iff_variations w).mp h
  have hv₀ : v.restrict s = 0 := variation_eq_zero.mp (by
    rw [variation_restrict hs, Measure.restrict_eq_zero.mpr hv])
  have hw₀ : w.restrict sᶜ = 0 := variation_eq_zero.mp (by
    rw [variation_restrict hs.compl, Measure.restrict_eq_zero.mpr hw])
  have cut : (v + w).variation.restrict s = w.variation.restrict s := by
    rw [← variation_restrict hs, restrict_add, hv₀, zero_add, variation_restrict hs]
  have cut' : (v + w).variation.restrict sᶜ = v.variation.restrict sᶜ := by
    rw [← variation_restrict hs.compl, restrict_add, hw₀, add_zero, variation_restrict hs.compl]
  calc
    _ = (v + w).variation.restrict s + (v + w).variation.restrict sᶜ :=
      (Measure.restrict_add_restrict_compl hs).symm
    _ = w.variation + v.variation := by
      rw [cut, cut', Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hw),
        Measure.restrict_eq_self_of_ae_mem (μ := v.variation) (s := sᶜ) (compl_mem_ae_iff.mpr hv)]
    _ = _ := add_comm _ _

/-- **Additivity of both the variation measure and the variation norm on singular summands.**
Suppose $v,w$ are mutually singular complex measures on a measurable space $X$. Then
$|v+w|=|v|+|w|$ as positive measures and $\|v+w\|=\|v\|+\|w\|$, where the norm of a
complex measure $c$ is the finite real number $|c|(X)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 4,
p. 278, and §9A, Definition 9.15, p. 263, https://measure.axler.net/. -/
theorem ComplexMeasure.variation_and_norm_add_of_mutuallySingular {v w : ComplexMeasure X}
    (h : v ⟂ᵥ w) : (v + w).variation = v.variation + w.variation ∧
      (v + w).variation.real univ = v.variation.real univ + w.variation.real univ := by
  let := v.isFiniteMeasure_variation
  let := w.isFiniteMeasure_variation
  have he := VectorMeasure.variation_add_of_mutuallySingular h
  exact ⟨he, he ▸ measureReal_add_apply⟩

end MeasureTheory
