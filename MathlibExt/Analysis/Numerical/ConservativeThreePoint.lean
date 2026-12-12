/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Conservation of mass for the three-point finite-volume update

On a periodic grid the incoming flux is a permutation of the outgoing flux.
On the integer grid, local Lipschitz control at the zero state first gives summable fluxes.
-/

open Filter
open scoped Topology

namespace MathlibExt.Analysis.FiniteVolume

/-- The updated value at cell `j` is `U j - ratio * (F (U j, U (j + 1)) - F (U (j - 1), U j))`.
The flux difference is outgoing minus incoming. Integer indices and finite periodic grids
are examples. -/
@[expose] public def threePointUpdate {ι : Type*} [AddGroupWithOne ι]
    (F : ℝ × ℝ → ℝ) (ratio : ℝ) (U : ι → ℝ) (j : ι) : ℝ :=
  U j - ratio * (F (U j, U (j + 1)) - F (U (j - 1), U j))

private theorem summable_interfaceFlux {F : ℝ × ℝ → ℝ}
    (hlocal : LocallyLipschitz F) (hF0 : F (0, 0) = 0)
    {u : ℤ → ℝ} (hu : Summable u) :
    Summable (fun j : ℤ => F (u j, u (j + 1))) := by
  have hu' : Summable (fun j : ℤ => u (j + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hu
  obtain ⟨K, s, hs, hL⟩ := hlocal (0, 0)
  have ht : Tendsto (fun j : ℤ => (u j, u (j + 1))) cofinite (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    hu.tendsto_cofinite_zero.prodMk_nhds hu'.tendsto_cofinite_zero
  have hmajor : Summable (fun j : ℤ => (K : ℝ) * (‖u j‖ + ‖u (j + 1)‖)) := by
    simpa only [Real.norm_eq_abs] using (hu.abs.add hu'.abs).mul_left (K : ℝ)
  refine hmajor.of_norm_bounded_eventually ?_
  filter_upwards [ht.eventually hs] with j hj
  calc
    ‖F (u j, u (j + 1))‖ = dist (F (u j, u (j + 1))) (F (0, 0)) := by
      rw [hF0, dist_zero_right]
    _ ≤ (K : ℝ) * dist (u j, u (j + 1)) ((0 : ℝ), (0 : ℝ)) :=
      hL.dist_le_mul _ hj _ (mem_of_mem_nhds hs)
    _ ≤ (K : ℝ) * (‖u j‖ + ‖u (j + 1)‖) := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))

/-- Let `u : ℤ → ℝ` be summable and let `F : ℝ × ℝ → ℝ` be locally Lipschitz with
`F (0, 0) = 0`. For any `ratio : ℝ`, the interface flux `j ↦ F (u j, u (j + 1))`
is summable, the sum of its outgoing-minus-incoming differences is zero, and one step
`threePointUpdate F ratio u` is summable with the same sum as `u`.

The flux-difference form and cancellation of shared interface fluxes are from R. J. LeVeque,
[*Finite Volume Methods for Hyperbolic Problems*](https://doi.org/10.1017/CBO9780511791253)
(2002), §4.1, (4.7)–(4.8), and §12.9
(see the [errata for (4.8)](https://www.clawpack.org/fvmhp_materials/errata.html)).
The summability of the interface flux and updated state on `ℤ` is established here. -/
public theorem threePointUpdate_tsum_eq
    (F : ℝ × ℝ → ℝ) (ratio : ℝ) (u : ℤ → ℝ)
    (hlocal : LocallyLipschitz F) (hF0 : F (0, 0) = 0) (hu : Summable u) :
    Summable (fun j : ℤ => F (u j, u (j + 1))) ∧
      (∑' j : ℤ, (F (u j, u (j + 1)) - F (u (j - 1), u j))) = 0 ∧
      Summable (threePointUpdate F ratio u) ∧
      (∑' j : ℤ, threePointUpdate F ratio u j) = ∑' j : ℤ, u j := by
  let g (j : ℤ) := F (u j, u (j + 1))
  have hg : Summable g := summable_interfaceFlux hlocal hF0 hu
  have hb : Summable (fun j : ℤ => g (j - 1)) := by
    rw [show (fun j : ℤ => g (j - 1)) = g ∘ (Equiv.addRight (-1 : ℤ)) by
      funext j
      simp only [Function.comp_apply, Equiv.coe_addRight, sub_eq_add_neg]]
    exact (Equiv.addRight (-1 : ℤ)).summable_iff.mpr hg
  have ht : (∑' j : ℤ, g (j - 1)) = ∑' j : ℤ, g j := by
    simpa only [sub_eq_add_neg, Equiv.coe_addRight] using (Equiv.addRight (-1 : ℤ)).tsum_eq g
  have hz : (∑' j : ℤ, (g j - g (j - 1))) = 0 := by rw [hg.tsum_sub hb, ht, sub_self]
  have he (j : ℤ) : g (j - 1) = F (u (j - 1), u j) := by
    dsimp only [g]
    rw [sub_add_cancel]
  have hstep : threePointUpdate F ratio u = fun j : ℤ => u j - ratio * (g j - g (j - 1)) := by
    funext j
    rw [threePointUpdate, he j]
  have hsum : Summable (threePointUpdate F ratio u) :=
    hstep.symm ▸ hu.sub ((hg.sub hb).mul_left ratio)
  refine ⟨hg, by simpa only [he] using hz, hsum, ?_⟩
  rw [hstep, hu.tsum_sub ((hg.sub hb).mul_left ratio), (hg.sub hb).tsum_mul_left,
    hz, mul_zero, sub_zero]

/-- On the periodic grid `ZMod N` with `N ≠ 0`, for every state `u : ZMod N → ℝ`,
flux `F : ℝ × ℝ → ℝ`, and `ratio : ℝ`, the finite sum of outgoing-minus-incoming flux
differences is zero, and one step `threePointUpdate F ratio u` has the same sum as `u`.

The flux-difference form and cancellation of shared interface fluxes are from R. J. LeVeque,
[*Finite Volume Methods for Hyperbolic Problems*](https://doi.org/10.1017/CBO9780511791253)
(2002), §4.1, (4.7)–(4.8), and §12.9
(see the [errata for (4.8)](https://www.clawpack.org/fvmhp_materials/errata.html)).
Here the cancellation is applied on a finite periodic grid, where every interface is
counted once in each direction. -/
public theorem threePointUpdate_sum_eq
    (N : ℕ) [NeZero N] (F : ℝ × ℝ → ℝ) (ratio : ℝ) (u : ZMod N → ℝ) :
    (∑ j : ZMod N, (F (u j, u (j + 1)) - F (u (j - 1), u j))) = 0 ∧
      (∑ j : ZMod N, threePointUpdate F ratio u j) = ∑ j : ZMod N, u j := by
  let g (j : ZMod N) := F (u j, u (j + 1))
  have ht : (∑ j : ZMod N, g (j - 1)) = ∑ j : ZMod N, g j := by
    simpa only [sub_eq_add_neg, Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-1 : ZMod N)) g
  have hz : (∑ j : ZMod N, (g j - g (j - 1))) = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
  have he (j : ZMod N) : g (j - 1) = F (u (j - 1), u j) := by
    dsimp only [g]
    rw [sub_add_cancel]
  refine ⟨by simpa only [he] using hz, ?_⟩
  have hu : threePointUpdate F ratio u = fun j : ZMod N => u j - ratio * (g j - g (j - 1)) := by
    funext j
    rw [threePointUpdate, he j]
  rw [hu, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]

/-- **Conservative three-point finite-volume scheme and discrete mass conservation.**
For the scalar law `u_t + f(u)_x = 0`, the continuous numerical flux `F` witnesses
conservation form through `threePointUpdate`, with mesh ratio `Δt / Δx`. The diagonal
condition `F (u, u) = f u` expresses consistency; adding `LocallyLipschitz F` gives
locally Lipschitz consistency.

For integer-indexed cell averages, local Lipschitz continuity, an `ℓ¹` current state
(expressed by unordered real summability), and `f 0 = 0` ensure summable interface fluxes,
exact telescoping, a summable updated state, and conservation of width-weighted mass.
On a finite periodic grid the interface fluxes telescope and mass is conserved without
these additional assumptions. `NeZero N` specifies a nonempty periodic grid.

The continuity and positivity assumptions are retained from the target statement.
The conservation proof only uses the weaker hypotheses of the lemmas above.
The summability assertion on the integer grid is established here.

Source for conservation form and telescoping: R. J. LeVeque,
*Finite Volume Methods for Hyperbolic Problems*, Cambridge University
Press, 2002, §4.1, pp. 64–66, and §12.9, pp. 237–239,
https://doi.org/10.1017/CBO9780511791253. -/
public theorem threePoint_mass_eq
    (f : ℝ → ℝ) (_hf : Continuous f)
    (F : ℝ × ℝ → ℝ) (_hF : Continuous F)
    (hconsistent : ∀ u : ℝ, F (u, u) = f u)
    (Δx Δt : ℝ) (_hΔx : 0 < Δx) (_hΔt : 0 < Δt) :
    (∀ (_hlocal : LocallyLipschitz F) (_hzero : f 0 = 0)
        (U : ℕ → ℤ → ℝ) (n : ℕ) (_hU : Summable (U n))
        (_hupdate : ∀ j : ℤ,
          U (n + 1) j = threePointUpdate F (Δt / Δx) (U n) j),
      Summable (fun j : ℤ => F (U n j, U n (j + 1))) ∧
      (∑' j : ℤ, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 ∧
      Summable (U (n + 1)) ∧
      (∑' j : ℤ, U (n + 1) j * Δx) = ∑' j : ℤ, U n j * Δx) ∧
    (∀ (N : ℕ) [NeZero N] (U : ℕ → ZMod N → ℝ) (n : ℕ)
        (_hupdate : ∀ j : ZMod N,
          U (n + 1) j = threePointUpdate F (Δt / Δx) (U n) j),
      (∑ j : ZMod N, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 ∧
      (∑ j : ZMod N, U (n + 1) j * Δx) = ∑ j : ZMod N, U n j * Δx) := by
  constructor
  · intro hlocal hzero U n hU hupdate
    have hstep : U (n + 1) = threePointUpdate F (Δt / Δx) (U n) := funext hupdate
    obtain ⟨hflux, htel, hsum, hmass⟩ :=
      threePointUpdate_tsum_eq F (Δt / Δx) (U n) hlocal ((hconsistent 0).trans hzero) hU
    rw [hstep]
    refine ⟨hflux, htel, hsum, ?_⟩
    rw [hsum.tsum_mul_right, hU.tsum_mul_right, hmass]
  · intro N _ U n hupdate
    have hstep : U (n + 1) = threePointUpdate F (Δt / Δx) (U n) := funext hupdate
    obtain ⟨htel, hmass⟩ := threePointUpdate_sum_eq N F (Δt / Δx) (U n)
    rw [hstep]
    refine ⟨htel, ?_⟩
    rw [← Finset.sum_mul, ← Finset.sum_mul, hmass]

end MathlibExt.Analysis.FiniteVolume
