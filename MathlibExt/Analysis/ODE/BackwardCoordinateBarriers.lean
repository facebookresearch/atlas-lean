/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two coordinate barriers for backward trajectories

A positive derivative at a point makes nearby values on its left smaller. Applying this to
both coordinates and using continuous induction gives a backward barrier on a whole interval.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MathlibExt.Analysis.ODE

private theorem eventually_lt_left_of_pos_derivative {f : ℝ → ℝ} {t d : ℝ}
    (hf : HasDerivWithinAt f d (Iio t) t) (hd : 0 < d) :
    ∀ᶠ u in 𝓝[<] t, f u < f t := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (not_lt_self t)).1 hf
  filter_upwards [h.eventually_const_lt hd, self_mem_nhdsWithin] with u hu hut
  rw [slope_def_field] at hu
  exact sub_neg.mp ((div_pos_iff.mp hu).resolve_left (fun p =>
    (not_lt_of_ge (sub_nonpos.mpr (le_of_lt hut))) p.2)).1

/-- Suppose `x,y : ℝ → ℝ` are continuous on `[a,b]`. At every `t ∈ (a,b]` where
`x(t) ≤ x(b)` and `y(t) ≤ y(b)`, assume both coordinates have strictly positive left
derivatives. Then `x(t) ≤ x(b)` and `y(t) ≤ y(b)` for every `t ∈ [a,b]`.

Sources: derived here by continuous induction; the application to a competitive planar field
is motivated by Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, Lemma 2. -/
theorem le_endpoint_of_positive_left_derivatives {x y : ℝ → ℝ} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hpos : ∀ t ∈ Ioc a b, x t ≤ x b → y t ≤ y b →
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ HasDerivWithinAt x u (Iio t) t ∧
        HasDerivWithinAt y v (Iio t) t) :
    ∀ t ∈ Icc a b, x t ≤ x b ∧ y t ≤ y b := by
  let S := {t | x t ≤ x b ∧ y t ≤ y b}
  have hclosed : IsClosed (S ∩ Icc a b) := by
    rw [inter_comm]
    exact (hx.prodMk hy).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic.prod isClosed_Iic)
  apply hclosed.Icc_subset_of_forall_exists_lt (show b ∈ S from ⟨le_rfl, le_rfl⟩)
  rintro t ⟨ht, htI⟩ z hz
  obtain ⟨u, v, hu, hv, hxu, hyv⟩ := hpos t htI ht.1 ht.2
  have h : ∀ᶠ r in 𝓝[<] t, r ∈ S ∩ Ico z t := by
    filter_upwards [eventually_lt_left_of_pos_derivative hxu hu,
      eventually_lt_left_of_pos_derivative hyv hv, Ioo_mem_nhdsLT hz] with r hrx hry hr
    exact ⟨⟨hrx.le.trans ht.1, hry.le.trans ht.2⟩, hr.1.le, hr.2⟩
  exact h.exists

end MathlibExt.Analysis.ODE
