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
import PhyslibExt.Astrophysics.LaneEmden.Index3.Continuation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The regular index-three Lane–Emden profile

The normalized index-three Lane–Emden function exists up to a finite first zero, is
continuously differentiable there, and is unique on `[0, z]`.

## i. Overview

The regular-centre solution exists on `[0, 1/2]`. At the radius `1/4` it is joined to the
global continuation of the equation, which gives a classical solution on `[0, ∞)` with a
regular centre. Its first zero `z` is the surface, and up to `z` it is a profile in the
sense of `PhyslibExt.Astrophysics.WhiteDwarf.IsRegularProfile`, the input of the mass
formula. Uniqueness of the first zero makes the profile and its surface unique.

## ii. Key results

- `PhyslibExt.Astrophysics.WhiteDwarf.exists_c1_indexThree_profile` : a regular profile
  with first zero `z` that solves the Volterra equation on `[0, z]` and is `C¹` on
  `[0, z]`.
- `PhyslibExt.Astrophysics.WhiteDwarf.exists_unique_indexThree_profile` : such a profile
  together with uniqueness: every positive solution vanishing at `b` has `b = z` and
  equals the profile on `[0, b]`.

## iii. Table of contents

- A. From a global classical solution to a profile
- B. Gluing two trajectories
- C. Existence and uniqueness of the regular profile

## iv. References

- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of
  Chicago Press (1939), Chapter IV: the regular Lane–Emden function and its first zero.
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University
  (2011), §4.1: the index-three polytrope and its surface.

The mathematical statements follow these sources; the Lean proofs are written for this
library.
-/

@[expose] public section

open Set Real Filter PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3
open scoped Topology

namespace LaneEmden3

/-!

## A. From a global classical solution to a profile

-/

/-- Let `θ` and `v` satisfy `θ 0 = 1`, `v 0 = 0`, `θ' = v` from the right at `0` with `v`
right-continuous there, and `θ' = v`, `v' = -(2/x) v - θ³` for every `x > 0`. Then `θ` up
to its first zero `z` is a regular profile, `C¹` on `[0, z]`. -/
lemma profile_of_regular_solution {θ v : ℝ → ℝ} (hθ0 : θ 0 = 1) (hv0 : v 0 = 0)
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

end LaneEmden3

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-!

## B. Gluing two trajectories

-/

/-- Glue two scalar trajectories with matching value and derivative at `t`. Only the
forward derivative is needed on the second piece at the join. -/
private lemma hasDerivAt_join {t x : ℝ} {f g f' g' : ℝ → ℝ} (hx : 0 < x) (ht : 0 < t)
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

/-!

## C. Existence and uniqueness of the regular profile

-/

/-- **Existence of the regular index-three profile.** There are `θ` and `z` such that `θ`
is a regular profile with first zero `z`, solves the Volterra equation on `[0, z]` and is
`C¹` on `[0, z]`, with one-sided derivatives at both ends. The centre solution on
`[0, 1/2]` is joined at `1/4` to the global continuation. -/
theorem exists_c1_indexThree_profile :
    ∃ (θ : ℝ → ℝ) (z : ℝ), IsRegularProfile θ z ∧ IsSol z θ ∧ ContDiffOn ℝ 1 θ (Icc 0 z) := by
  obtain ⟨u, hu, huc, _, _⟩ := local_classical_exists_unique
  let t : ℝ := 1 / 4
  have ht : 0 < t := by norm_num [t]
  have ht' : t < 1 / 2 := by norm_num [t]
  obtain ⟨f, g, hf, hg, hright, hinterior, _⟩ :=
    LaneEmden3Cont.global_continuation t (u t) (D1 u t) ht
  have hd (x : ℝ) (hx : x ∈ Ici t) : HasDerivWithinAt f (g x) (Ici t) x ∧
      HasDerivWithinAt g (-(2 / x) * g x - f x ^ 3) (Ici t) x := by
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hp
    · exact hright _ le_rfl
    · exact ⟨(hinterior x hp).1.hasDerivWithinAt, (hinterior x hp).2.hasDerivWithinAt⟩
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

/-- **Existence and uniqueness of the regular index-three profile.** There is a regular
profile `θ` with first zero `z` solving the Volterra equation on `[0, z]`, and every
solution `η` on `[0, b]` that is positive on `[0, b)` and vanishes at `b > 0` has `b = z`
and equals `θ` on `[0, b]`. -/
theorem exists_unique_indexThree_profile :
    ∃ (θ : ℝ → ℝ) (z : ℝ), IsRegularProfile θ z ∧ IsSol z θ ∧
      ∀ {η : ℝ → ℝ} {b : ℝ}, IsSol b η → 0 < b → η b = 0 →
        (∀ x ∈ Ico 0 b, 0 < η x) → b = z ∧ EqOn η θ (Icc 0 b) := by
  obtain ⟨θ, z, h, hs, _⟩ := exists_c1_indexThree_profile
  exact ⟨θ, z, h, hs, fun hη hb hz hp => first_zero_unique hb h.radius_pos hη hs hp h.positive
    hz h.surface⟩

end PhyslibExt.Astrophysics.WhiteDwarf

end
