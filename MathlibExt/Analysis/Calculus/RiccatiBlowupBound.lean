/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Blow-up time bounds for Riccati-type inequalities

If `f` is continuous on `[0, T]`, differentiable on `(0, T)`, `f 0 < 0` and `f' ≤ -f²` on `(0, T)`,
then `T < -1 / f 0`: comparing with the solution `t ↦ f 0 / (1 + f 0 t)` of `g' = -g²`, which blows
up at `t = -1 / f 0`, shows that `f` cannot survive that long.
-/

@[expose] public section

namespace Real

/-- For `T > 0`, if `f 0 < 0` and `f' ≤ -f²` on `(0, T)` with `f` continuous on `[0, T]` and
differentiable on `(0, T)`, then `T < -1 / f 0`. -/
theorem lt_neg_one_div_of_deriv_le_neg_sq (T : ℝ) (f : ℝ → ℝ) (hT : 0 < T)
    (hcont : ContinuousOn f (Set.Icc 0 T))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 T))
    (hf0 : f 0 < 0)
    (hineq : ∀ t ∈ Set.Ioo 0 T, deriv f t ≤ -(f t) ^ 2) :
    T < -(1 / f 0) := by
  have hderiv_nonpos : ∀ t ∈ Set.Ioo 0 T, deriv f t ≤ 0 := by
    intro t ht
    nlinarith [hineq t ht, sq_nonneg (f t)]
  have hIoo_eq : interior (Set.Icc 0 T) = Set.Ioo 0 T := interior_Icc
  have hanti : AntitoneOn f (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
    · rw [hIoo_eq]; exact hdiff
    · intro x hx; rw [hIoo_eq] at hx; exact hderiv_nonpos x hx
  have hfneg : ∀ t ∈ Set.Icc 0 T, f t < 0 := by
    intro t ht
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr (le_of_lt hT)
    exact lt_of_le_of_lt (hanti h0mem ht ht.1) hf0
  have hfne : ∀ t ∈ Set.Icc 0 T, f t ≠ 0 := fun t ht => ne_of_lt (hfneg t ht)
  set g := fun t => -(f t)⁻¹ with hg_def
  have hgcont : ContinuousOn g (Set.Icc 0 T) :=
    ContinuousOn.neg (ContinuousOn.inv₀ hcont hfne)
  have hgdiff : DifferentiableOn ℝ g (Set.Ioo 0 T) :=
    DifferentiableOn.neg (DifferentiableOn.inv hdiff
      (fun t ht => hfne t (Set.Ioo_subset_Icc_self ht)))
  have hgderiv : ∀ t ∈ Set.Ioo 0 T, deriv g t ≤ -1 := by
    intro t ht
    have hft_ne : f t ≠ 0 := hfne t (Set.Ioo_subset_Icc_self ht)
    have hdifft : DifferentiableAt ℝ f t :=
      (hdiff t ht).differentiableAt (IsOpen.mem_nhds isOpen_Ioo ht)
    have hderiv_g : deriv g t = deriv f t / (f t) ^ 2 := by
      have hinv : HasDerivAt (fun t => (f t)⁻¹) (-deriv f t / (f t) ^ 2) t :=
        hdifft.hasDerivAt.inv hft_ne
      have hg_hasderiv : HasDerivAt (fun t => -(f t)⁻¹) (deriv f t / (f t) ^ 2) t := by
        have := hinv.neg
        convert this using 1
        ring
      exact hg_hasderiv.deriv
    rw [hderiv_g]
    have hfsq_pos : (0 : ℝ) < (f t) ^ 2 := by positivity
    have h := hineq t ht
    have hdiv : -(f t) ^ 2 / (f t) ^ 2 = -1 := by
      field_simp
    have : deriv f t / (f t) ^ 2 ≤ -(f t) ^ 2 / (f t) ^ 2 := by
      apply div_le_div_of_nonneg_right h (by positivity)
    linarith
  have hmvt : g T - g 0 ≤ (-1) * (T - 0) := by
    have hTmem : T ∈ Set.Icc 0 T := Set.right_mem_Icc.mpr (le_of_lt hT)
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr (le_of_lt hT)
    exact (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le hgcont
      (by rw [hIoo_eq]; exact hgdiff)
      (fun x hx => by rw [hIoo_eq] at hx; exact hgderiv x hx)
      0 h0mem T hTmem (le_of_lt hT)
  have hgT_pos : g T > 0 := by
    simp only [hg_def]
    have hfT := hfneg T (Set.right_mem_Icc.mpr (le_of_lt hT))
    exact neg_pos.mpr (inv_lt_zero.mpr hfT)
  have hTlt : T < g 0 := by linarith
  simp only [hg_def] at hTlt
  rw [show -(1 / f 0) = -(f 0)⁻¹ from by ring]
  exact hTlt

end Real
