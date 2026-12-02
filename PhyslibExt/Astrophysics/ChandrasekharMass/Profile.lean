/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass
public import PhyslibExt.Astrophysics.LaneEmden.Index3.ODE
import PhyslibExt.Astrophysics.LaneEmden.Index3.FirstZero
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A regular index-three Lane–Emden profile from the centre and a continuation

This file connects the regular-centre solution of the index-three Lane–Emden equation
with the profiles `PhyslibExt.Astrophysics.WhiteDwarf.IsRegularProfile` used by the mass
formula.

## Main results

* `LaneEmden3.hasDerivAt_join`: glue two scalar trajectories with matching value and
  derivative at a junction.
* `LaneEmden3.profile_of_regular_solution`: a global normalized classical solution with a
  regular centre is a regular first-zero profile, continuously differentiable on
  `[0, z]`.
* `LaneEmden3.ForwardContinuation`: the nonsingular continuation property at positive
  radii.
* `LaneEmden3.smoothProfile_exists_of_continuation`,
  `LaneEmden3.profile_exists_of_continuation`: under that property, a regular profile
  that solves the Volterra equation through its first zero exists.
-/

@[expose] public section

open Set Real Filter PhyslibExt.Astrophysics.WhiteDwarf
open scoped Topology

namespace LaneEmden3

/-- Glue a scalar C¹ trajectory at a matching initial value and derivative. Only the
forward derivative is needed on the second piece at the join. -/
theorem hasDerivAt_join {t x : ℝ} {f g f' g' : ℝ → ℝ} (hx : 0 < x) (ht : 0 < t)
    (hf : ∀ s ∈ Ioc 0 t, HasDerivAt f (f' s) s)
    (hg : ∀ s ∈ Ici t, HasDerivWithinAt g (g' s) (Ici t) s)
    (hv : f t = g t) (hd : f' t = g' t) :
    HasDerivAt (fun s => if s ≤ t then f s else g s)
      (if x ≤ t then f' x else g' x) x := by
  rcases lt_trichotomy x t with h | rfl | h
  · rw [ite_eq_left h.le]
    apply (hf x ⟨hx, h.le⟩).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact ite_eq_left (le_of_lt hy)
  · rw [ite_eq_left le_rfl]
    apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a := x)]
    apply HasDerivWithinAt.union
    · apply (hf x ⟨ht, le_rfl⟩).hasDerivWithinAt.congr_of_mem _ (mem_Iic.mpr le_rfl)
      exact fun _ hy => ite_eq_left (mem_Iic.mp hy)
    · rw [hd]
      apply (hg x (mem_Ici.mpr le_rfl)).congr_of_mem _ (mem_Ici.mpr le_rfl)
      intro y hy
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hlt
      · simpa using hv
      · exact ite_eq_right hlt.not_ge
  · rw [ite_eq_right h.not_ge]
    apply ((hg x h.le).hasDerivAt (Ici_mem_nhds h)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact ite_eq_right (not_le_of_gt hy)

/-- A global normalized classical solution with a regular center produces a genuine
first-zero profile for the white-dwarf mass integral. -/
theorem profile_of_regular_solution {θ v : ℝ → ℝ} (hθ0 : θ 0 = 1) (hv0 : v 0 = 0)
    (hc : HasDerivWithinAt θ (v 0) (Ici 0) 0) (hvc : ContinuousWithinAt v (Ici 0) 0)
    (hθ : ∀ x, 0 < x → HasDerivAt θ (v x) x)
    (hv : ∀ x, 0 < x → HasDerivAt v (-(2 / x) * v x - θ x ^ 3) x) :
    ∃ z, IsRegularProfile θ z ∧ ContDiffOn ℝ 1 θ (Icc 0 z) := by
  obtain ⟨z, hz, hzero, hpos⟩ := exists_first_zero θ v _ hθ hv
    (fun x _ => by ring) hc.continuousWithinAt (by rw [hθ0]; norm_num)
  have hD (x : ℝ) (hx : x ∈ Icc 0 z) : HasDerivWithinAt θ (v x) (Icc 0 z) x := by
    rcases eq_or_lt_of_le hx.1 with he | hp
    · subst x
      exact hc.mono Icc_subset_Ici_self
    · exact (hθ x hp).hasDerivWithinAt
  have hdv (x : ℝ) (hx : x ∈ Icc 0 z) : derivWithin θ (Icc 0 z) x = v x :=
    (hD x hx).derivWithin (uniqueDiffOn_Icc hz x hx)
  have hvcont : ContinuousOn v (Icc 0 z) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with he | hp
    · subst x
      exact hvc.mono Icc_subset_Ici_self
    · exact (hv x hp).continuousAt.continuousWithinAt
  have hC : ContDiffOn ℝ 1 θ (Icc 0 z) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hz)).2
    exact ⟨fun x hx => (hD x hx).differentiableWithinAt, hvcont.congr hdv⟩
  refine ⟨z, ⟨hz, fun x hx => (hD x hx).differentiableWithinAt, hθ0, hpos, hzero,
    (hdv 0 ⟨le_rfl, hz.le⟩).trans hv0, ?_, ?_⟩, hC⟩
  · apply ((continuous_id.continuousOn.pow 2).mul hvcont).neg.congr
    intro x hx
    change -(x ^ 2 * derivWithin θ (Icc 0 z) x) = -(x ^ 2 * v x)
    rw [hdv x hx]
  · intro x hx
    have hd := (((hasDerivAt_pow 2 x).mul (hv x hx.1))).neg
    have H : HasDerivAt (fun s => -(s ^ 2 * v s)) (x ^ 2 * θ x ^ 3) x := by
      apply hd.congr_deriv
      field_simp [hx.1.ne']
      ring
    apply H.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with s hs
    rw [hdv s hs]

/-- The ordinary, nonsingular continuation assertion needed at positive radii. -/
def ForwardContinuation : Prop := ∀ t : ℝ, 0 < t → ∀ u v : ℝ, ∃ f g : ℝ → ℝ,
  f t = u ∧ g t = v ∧ ∀ x ∈ Ici t,
    HasDerivWithinAt f (g x) (Ici t) x ∧
    HasDerivWithinAt g (-(2 / x) * g x - f x ^ 3) (Ici t) x

/-- Join the center solution at `1/4`, an interior point of its guaranteed interval,
then apply the finite-first-zero theorem. -/
theorem smoothProfile_exists_of_continuation (forward : ForwardContinuation) :
    ∃ (θ : ℝ → ℝ) (z : ℝ), IsRegularProfile θ z ∧ IsSol z θ ∧ ContDiffOn ℝ 1 θ (Icc 0 z) := by
  obtain ⟨u, hu, huc, _, _⟩ := local_classical_exists_unique
  let t : ℝ := 1 / 4
  have ht : 0 < t := by norm_num [t]
  have ht' : t < 1 / 2 := by norm_num [t]
  obtain ⟨f, g, hf, hg, hd⟩ := forward t ht (u t) (D1 u t)
  let θ := fun x => if x ≤ t then u x else f x
  let v := fun x => if x ≤ t then D1 u x else g x
  have θnear : θ =ᶠ[𝓝 0] u := by
    filter_upwards [Iio_mem_nhds ht] with x hx using ite_eq_left (le_of_lt hx)
  have vnear : v =ᶠ[𝓝 0] D1 u := by
    filter_upwards [Iio_mem_nhds ht] with x hx using ite_eq_left (le_of_lt hx)
  have θ0 : θ 0 = 1 := θnear.eq_of_nhds.trans hu.2.1
  have v0 : v 0 = 0 := by rw [vnear.eq_of_nhds]; simp [D1]
  have hcenter : HasDerivWithinAt θ (v 0) (Ici 0) 0 := by
    rw [v0]
    exact huc.congr_of_eventuallyEq (θnear.filter_mono nhdsWithin_le_nhds) θnear.eq_of_nhds
  have hvlim : Tendsto v (𝓝[>] 0) (𝓝 0) :=
    hu.2.2.2.2.2.congr' (vnear.symm.filter_mono nhdsWithin_le_nhds)
  have hvc : ContinuousWithinAt v (Ici 0) 0 := by
    apply continuousWithinAt_Ioi_iff_Ici.mp
    simpa only [ContinuousWithinAt, v0] using hvlim
  have hθ (x : ℝ) (hx : 0 < x) : HasDerivAt θ (v x) x :=
    hasDerivAt_join hx ht (fun y hy => hu.2.2.1 y ⟨hy.1, hy.2.trans_lt ht'⟩)
      (fun y hy => (hd y hy).1) hf.symm hg.symm
  have hlocal (y : ℝ) (hy : y ∈ Ioc 0 t) :
      HasDerivAt (D1 u) (-(2 / y) * D1 u y - u y ^ 3) y := by
    have hy' : y ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hy.1, hy.2.trans_lt ht'⟩
    apply (hu.2.2.2.1 y hy').congr_deriv
    linarith [hu.2.2.2.2.1 y hy']
  have hv (x : ℝ) (hx : 0 < x) : HasDerivAt v (-(2 / x) * v x - θ x ^ 3) x := by
    have hh := hasDerivAt_join hx ht hlocal (fun y hy => (hd y hy).2) hg.symm
      (by rw [hf, hg] : -(2 / t) * D1 u t - u t ^ 3 = -(2 / t) * g t - f t ^ 3)
    simpa only [v, θ, apply_ite (fun a => -(2 / x) * a), apply_ite (fun a : ℝ => a ^ 3),
      ite_sub_ite] using hh
  obtain ⟨z, hz, hC⟩ := profile_of_regular_solution θ0 v0 hcenter hvc hθ hv
  exact ⟨θ, z, hz, std_to_sol hz.differentiableOn.continuousOn θ0
    (fun x hx => hθ x hx.1) (fun x hx => hv x hx.1) (fun _ _ => by ring) hvlim, hC⟩

/-- Forget the differentiability witness when only the mass integral is needed. -/
theorem profile_exists_of_continuation (forward : ForwardContinuation) :
    ∃ (θ : ℝ → ℝ) (z : ℝ), IsRegularProfile θ z ∧ IsSol z θ := by
  obtain ⟨θ, z, h, hs, _⟩ := smoothProfile_exists_of_continuation forward
  exact ⟨θ, z, h, hs⟩

end LaneEmden3

end
