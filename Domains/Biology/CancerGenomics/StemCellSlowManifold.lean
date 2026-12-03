/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Invasion speed on the cancer stem cell slow manifold

Shyntar, Patel, Rhodes, Enderling and Hillen model a solid tumour by the densities `u(x, t)` of
cancer stem cells and `v(x, t)` of non-stem tumour cells, with total density `n = u + v`. With
stem-cell self-renewal probability `ε`, slow motility `ε d` and tumour-cell death rate `α > 0`,

  `u_t = ε d u_xx + ε F(n) u`,  `v_t = ε d v_xx + (1 - ε) F(n) u + F(n) v - α v`,

where `F` is a volume-limitation function (`VolumeLimitation`). As `ε → 0` the fast dynamics
relaxes to the slow manifold `M = {(u, v) : α v = F(u + v) (u + v)}` (`slowManifold`), and on the
slow time scale `τ = ε t` the stem cells obey the scalar equation `u_τ = d u_xx + f(u)` with
`f(u) = F(u + v_α(u)) u` (`reaction`).

The slow manifold and the reduced reaction term have the exact properties on which the invasion
paradox rests; for `F(n) = (1 - n)⁺` the slow manifold has a closed form; and the minimal speed
`σ* = 2 √(d f'(0))` has two characterisations that need no PDE theory: `σ*` is the least speed
of exponential fronts of the linearised equation, and no travelling front of the reduced equation
has a speed `σ` with `σ² < 4 d f'(0)`. The existence of fronts at every speed `σ ≥ σ*` and the
convergence of invasion data to the minimal front are
`WantedExt.Biology.CancerGenomics.StemCellInvasionSpeedWanted.invasion_converges_to_minimal_front`.

## Conventions

* `F : ℝ → ℝ` is read on `[0, ∞)`; its values at negative densities never enter. It is assumed
  differentiable on `[0, 1]` with `F' < 0` there, where `F'` is the derivative within `[0, 1]`
  (`derivWithin F (Icc 0 1)`): one-sided at `0` and at `1`, since `F` vanishes on `[1, ∞)`.
  Continuity on `[0, ∞)` and values in `[0, 1]` follow
  (`VolumeLimitation.continuousOn_mapsTo_strictAntiOn`).
* Densities are nonnegative. The slow manifold is the graph of `v_α` (`slowManifoldGraph`) over
  `u ∈ [0, 1]`: for `u > 0` it is the only nonnegative `v` with `(u, v) ∈ M`; over `u = 0` the set
  `M` also contains the trivial state `(0, 0)` when `α < 1`, and `v_α(0) = v*_α` (`vStar`) is the
  branch that the graph reaches continuously.
* `v_α` is computed through the total density `n_α(u) = u + v_α(u)` (`totalDensity`), the unique
  `n ∈ [v*_α, 1]` with `n - F(n) n / α = u` (`stemDensity`). Outside `α > 0` and `u ∈ [0, 1]`,
  `totalDensity` is `0` by convention, and `vStar F α` is `0` for `α ≤ 0`.
* `invasionSpeed d α = 2 √(d min(α, 1))` is the piecewise speed of Shyntar et al., Theorem 1; for
  `α ≤ 0`, outside the model, it is `0`.
* The singular-perturbation reduction `ε → 0` is not stated.

## Main definitions

* `VolumeLimitation`, `VolumeLimitation.linear`: the volume-limitation functions and
  `F(n) = (1 - n)⁺`.
* `slowManifold`, `vStar`, `stemDensity`, `totalDensity`, `slowManifoldGraph`: the slow manifold,
  its starting value, and its graph.
* `reaction`, `invasionSpeed`: the reduced reaction term and the minimal invasion speed.
* `IsInvasionData`, `IsReducedSolution`, `IsTravellingFront`: invasion initial data, classical
  solutions and travelling fronts of the reduced equation.

## Main results

* `exists_unique_vStar`, `vStar_spec`: the starting value of the slow manifold.
* `slowManifoldGraph_mem`, `mem_slowManifold_iff`, `mem_slowManifold_zero_iff`: the slow
  manifold is the graph of `v_α` over `[0, 1]`.
* `slowManifoldGraph_endpoints`, `hasDerivWithinAt_slowManifoldGraph`,
  `slowManifoldGraph_slope_zero`: endpoints, positivity, continuity and slope of `v_α`.
* `slowManifoldGraph_lt_of_lt`, `totalDensity_strictMonoOn`: a higher death rate lowers the slow
  manifold, and the total density increases along it.
* `reaction_fisherKPP`, `reaction_le_mul`: the reduced reaction term is of Fisher–KPP type and lies
  below its tangent at `0`.
* `isLeast_linearSpreadingSpeed`, `invasionSpeed_eq`, `invasionSpeed_paradox`: the minimal speed
  and its paradoxical dependence on `α`.
* `not_isTravellingFront_of_sq_lt`: no reduced front is slower than the minimal speed.
* `linear_slowManifold`: the closed form for `F(n) = (1 - n)⁺`.

## References

* A. Shyntar, A. Patel, M. Rhodes, H. Enderling and T. Hillen, "The tumor invasion paradox in
  cancer stem cell-driven solid tumors", Bulletin of Mathematical Biology 84(12) (2022), 139,
  <https://doi.org/10.1007/s11538-022-01086-4>, open access as PMC9613767: assumptions A1–A3,
  equations (4)–(14), Lemmas 1–4, Definitions 1–2, Theorem 1 and its Remark, and the linear
  volume limitation `F = (1 - n)⁺` of the numerical simulations.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.StemCellSlowManifold

open Set Filter Topology

/-- **Volume-limitation function** (assumptions A2 and A3 of Shyntar et al.). A function
`F : ℝ → ℝ`, read on densities `n ≥ 0`, with `F(0) = 1` and `F(n) = 0` for `n ≥ 1`, which is
differentiable on `[0, 1]` with `F'(n) < 0` for `0 ≤ n ≤ 1`, the derivative taken within `[0, 1]`
(one-sided at `0` and `1`). Continuity on `[0, ∞)` and values in `[0, 1]` follow
(`VolumeLimitation.continuousOn_mapsTo_strictAntiOn`).

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
assumptions A2 and A3. -/
structure VolumeLimitation where
  /-- The function `F`, read on densities `n ≥ 0`. -/
  toFun : ℝ → ℝ
  /-- No volume limitation at zero density: `F(0) = 1`. -/
  map_zero : toFun 0 = 1
  /-- No growth at or beyond the maximal density `1`. -/
  eq_zero_of_one_le : ∀ n, 1 ≤ n → toFun n = 0
  /-- `F` is differentiable on `[0, 1]`, within `[0, 1]`. -/
  differentiableOn : DifferentiableOn ℝ toFun (Icc 0 1)
  /-- `F'(n) < 0` for `0 ≤ n ≤ 1`, the derivative taken within `[0, 1]`. -/
  derivWithin_neg : ∀ n ∈ Icc (0 : ℝ) 1, derivWithin toFun (Icc 0 1) n < 0

namespace VolumeLimitation

instance : CoeFun VolumeLimitation (fun _ ↦ ℝ → ℝ) := ⟨toFun⟩

variable (F : VolumeLimitation)

private theorem continuousOn_Icc : ContinuousOn F (Icc 0 1) := F.differentiableOn.continuousOn

private theorem strictAntiOn' : StrictAntiOn F (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) F.continuousOn_Icc fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact F.derivWithin_neg x (Ioo_subset_Icc_self hx)

private theorem apply_zero : F 0 = 1 := F.map_zero

private theorem apply_one : F 1 = 0 := F.eq_zero_of_one_le 1 le_rfl

private theorem pos_of_lt_one {n : ℝ} (h0 : 0 ≤ n) (h1 : n < 1) : 0 < F n := by
  have := F.strictAntiOn' ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1
  rwa [F.apply_one] at this

private theorem nonneg {n : ℝ} (h0 : 0 ≤ n) : 0 ≤ F n := by
  rcases lt_or_ge n 1 with h | h
  · exact (F.pos_of_lt_one h0 h).le
  · exact (F.eq_zero_of_one_le n h).ge

private theorem le_one {n : ℝ} (h0 : 0 ≤ n) : F n ≤ 1 := by
  rcases le_or_gt n 1 with h | h
  · rw [← F.apply_zero]
    exact F.strictAntiOn'.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨h0, h⟩ h0
  · rw [F.eq_zero_of_one_le n h.le]
    exact zero_le_one

private theorem lt_one {n : ℝ} (h0 : 0 < n) : F n < 1 := by
  rcases le_or_gt n 1 with h | h
  · rw [← F.apply_zero]
    exact F.strictAntiOn' ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h⟩ h0
  · rw [F.eq_zero_of_one_le n h.le]
    exact zero_lt_one

private theorem hasDerivWithinAt {n : ℝ} (hn : n ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt F (derivWithin F (Icc 0 1) n) (Icc 0 1) n :=
  (F.differentiableOn n hn).hasDerivWithinAt

/-- **A volume-limitation function is continuous and decreasing with values in `[0, 1]`.** Every
`F` of `VolumeLimitation` is continuous on `[0, ∞)`, maps `[0, ∞)` into `[0, 1]`, and is strictly
decreasing on `[0, 1]`: these are the remaining clauses of assumption A2 of Shyntar et al. and the
monotonicity used throughout their Lemmas 1–4.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
assumptions A2 and A3. -/
theorem continuousOn_mapsTo_strictAntiOn :
    ContinuousOn F (Ici 0) ∧ MapsTo F (Ici 0) (Icc 0 1) ∧ StrictAntiOn F (Icc 0 1) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ⟨F.nonneg hx, F.le_one hx⟩, F.strictAntiOn'⟩
  rcases lt_trichotomy x 1 with h | rfl | h
  · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] x := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds h)
    exact (F.continuousOn_Icc x ⟨hx, h.le⟩).mono_of_mem_nhdsWithin hmem
  · have hright : ContinuousWithinAt F (Ici 1) 1 :=
      (continuousWithinAt_const (b := (0 : ℝ))).congr (fun y hy ↦ F.eq_zero_of_one_le y hy)
        F.apply_one
    rw [← Icc_union_Ici_eq_Ici zero_le_one]
    exact (F.continuousOn_Icc 1 ⟨zero_le_one, le_rfl⟩).union hright
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact (F.eq_zero_of_one_le y hy.le).symm

/-- **Linear volume limitation.** The volume-limitation function
`F(n) = (1 - n)⁺ = max (1 - n) 0`, which Shyntar et al. use in their numerical simulations of the
reduced equation; on `[0, 1]` its derivative is `-1`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
section Numerical Simulations of the Continuum Model and the first function of equation (15). -/
noncomputable def linear : VolumeLimitation where
  toFun n := max (1 - n) 0
  map_zero := by norm_num
  eq_zero_of_one_le n h := max_eq_right (by linarith)
  differentiableOn := ((differentiableOn_const 1).sub differentiableOn_id).congr fun n hn ↦
    max_eq_left (by linarith [hn.2])
  derivWithin_neg n hn := by
    have hd : HasDerivWithinAt (fun n : ℝ ↦ 1 - n) (-1) (Icc 0 1) n := by
      simpa using (hasDerivWithinAt_id n (Icc 0 1)).const_sub 1
    rw [derivWithin_congr (f := fun n : ℝ ↦ 1 - n) (fun m hm ↦ max_eq_left (by linarith [hm.2]))
      (max_eq_left (by linarith [hn.2])), hd.derivWithin (uniqueDiffOn_Icc zero_lt_one n hn)]
    norm_num

private theorem linear_apply (n : ℝ) : linear n = max (1 - n) 0 := rfl

end VolumeLimitation

/-- **Slow manifold of the cancer stem cell model.** For a volume-limitation function `F` and
tumour-cell death rate `α`, the set `M = {(u, v) : α v = F(u + v) (u + v)}` of stem-cell and
tumour-cell densities `(u, v)` at which the fast tumour-cell dynamics
`v_t = F(n) u + F(n) v - α v`, `n = u + v`, is at rest.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
equations (5) and (6). -/
def slowManifold (F : VolumeLimitation) (α : ℝ) : Set (ℝ × ℝ) :=
  {p | α * p.2 = F (p.1 + p.2) * (p.1 + p.2)}

/-- **Existence and uniqueness of the starting tumour-cell density.** For `0 < α < 1` there is
exactly one `v ∈ (0, 1)` with `F(v) = α`: the tumour-cell density `v*_α` at which the slow
manifold meets the axis `u = 0`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, item 3. -/
theorem exists_unique_vStar (F : VolumeLimitation) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃! v, v ∈ Ioo (0 : ℝ) 1 ∧ F v = α := by
  obtain ⟨v, hv, hFv⟩ := intermediate_value_Icc' zero_le_one F.continuousOn_Icc
    (show α ∈ Icc (F 1) (F 0) by rw [F.apply_one, F.apply_zero]; exact ⟨h0.le, h1.le⟩)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [F.apply_zero] at hFv
    linarith
  have hv1 : v ≠ 1 := by
    rintro rfl
    rw [F.apply_one] at hFv
    linarith
  refine ⟨v, ⟨⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), lt_of_le_of_ne hv.2 hv1⟩, hFv⟩, ?_⟩
  rintro w ⟨hw, hFw⟩
  exact F.strictAntiOn'.injOn (Ioo_subset_Icc_self hw) hv (hFw.trans hFv.symm)

/-- **Starting tumour-cell density of the slow manifold.** The tumour-cell density `v*_α` at which
the slow manifold `M` meets the axis `u = 0`: for `0 < α < 1` the unique `v ∈ (0, 1)` with
`F(v) = α` (`exists_unique_vStar`), and for `α ≥ 1` the value `v*_α = 0` of Shyntar et al.,
Lemma 1, item 4; for `α ≤ 0`, outside the model, it is `0` by convention.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, items 3 and 4. -/
noncomputable def vStar (F : VolumeLimitation) (α : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 1 then (exists_unique_vStar F h.1 h.2).exists.choose else 0

private theorem vStar_spec' (F : VolumeLimitation) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    vStar F α ∈ Ioo (0 : ℝ) 1 ∧ F (vStar F α) = α := by
  rw [vStar]
  split_ifs with h
  · exact (exists_unique_vStar F h0 h1).exists.choose_spec
  · exact absurd ⟨h0, h1⟩ h

private theorem vStar_of_one_le (F : VolumeLimitation) {α : ℝ} (h : 1 ≤ α) : vStar F α = 0 := by
  rw [vStar]
  split_ifs with h'
  · exact absurd h'.2 (not_lt.2 h)
  · rfl

private theorem vStar_eq_of (F : VolumeLimitation) {α v : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hFv : F v = α) : vStar F α = v :=
  F.strictAntiOn'.injOn (Ioo_subset_Icc_self (vStar_spec' F h0 h1).1) hv
    ((vStar_spec' F h0 h1).2.trans hFv.symm)

private theorem vStar_mem (F : VolumeLimitation) {α : ℝ} (h0 : 0 < α) :
    vStar F α ∈ Ico (0 : ℝ) 1 := by
  rcases lt_or_ge α 1 with h1 | h1
  · exact Ioo_subset_Ico_self (vStar_spec' F h0 h1).1
  · rw [vStar_of_one_le F h1]
    exact ⟨le_rfl, zero_lt_one⟩

private theorem F_vStar (F : VolumeLimitation) {α : ℝ} (h0 : 0 < α) :
    F (vStar F α) = min α 1 := by
  rcases lt_or_ge α 1 with h1 | h1
  · rw [(vStar_spec' F h0 h1).2, min_eq_left h1.le]
  · rw [vStar_of_one_le F h1, F.apply_zero, min_eq_right h1]

private theorem F_le_of_vStar_le (F : VolumeLimitation) {α n : ℝ} (h0 : 0 < α)
    (hn : vStar F α ≤ n) : F n ≤ α := by
  have hv := vStar_mem F h0
  rcases le_or_gt n 1 with h | h
  · calc F n ≤ F (vStar F α) :=
          F.strictAntiOn'.antitoneOn ⟨hv.1, hv.2.le⟩ ⟨hv.1.trans hn, h⟩ hn
      _ = min α 1 := F_vStar F h0
      _ ≤ α := min_le_left _ _
  · rw [F.eq_zero_of_one_le n h.le]
    exact h0.le

/-- **Starting point of the slow manifold.** If `0 < α < 1`, then `v*_α ∈ (0, 1)` and
`F(v*_α) = α`; if `α ≥ 1`, then `v*_α = 0`. In both cases `F(v*_α) = min(α, 1)`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, items 3 and 4. -/
theorem vStar_spec (F : VolumeLimitation) {α : ℝ} (h0 : 0 < α) :
    (α < 1 → vStar F α ∈ Ioo (0 : ℝ) 1 ∧ F (vStar F α) = α) ∧ (1 ≤ α → vStar F α = 0) ∧
      F (vStar F α) = min α 1 :=
  ⟨vStar_spec' F h0, vStar_of_one_le F, F_vStar F h0⟩

/-- **Stem-cell density on the slow manifold.** The stem-cell density `u = n - F(n) n / α` of the
point of the slow manifold `M` with total density `n`: a point `(u, v)` with `u + v = n` lies on
`M` exactly when `α v = F(n) n`, that is `v = F(n) n / α`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
equations (6) and (10). -/
noncomputable def stemDensity (F : VolumeLimitation) (α n : ℝ) : ℝ := n - F n * n / α

private theorem stemDensity_vStar (F : VolumeLimitation) {α : ℝ} (h0 : 0 < α) :
    stemDensity F α (vStar F α) = 0 := by
  rcases lt_or_ge α 1 with h1 | h1
  · rw [stemDensity, (vStar_spec' F h0 h1).2]
    field_simp
    ring
  · rw [stemDensity, vStar_of_one_le F h1]
    simp

private theorem stemDensity_one (F : VolumeLimitation) (α : ℝ) : stemDensity F α 1 = 1 := by
  rw [stemDensity, F.apply_one]
  simp

private theorem stemDensity_strictMonoOn (F : VolumeLimitation) {α : ℝ} (h0 : 0 < α) :
    StrictMonoOn (stemDensity F α) (Icc (vStar F α) 1) := by
  intro a ha b hb hab
  have hv := vStar_mem F h0
  have ha0 : 0 ≤ a := hv.1.trans ha.1
  have hb0 : 0 < b := ha0.trans_lt hab
  have hFa : F a ≤ α := F_le_of_vStar_le F h0 ha.1
  have hFab : F b < F a := F.strictAntiOn' ⟨ha0, ha.2⟩ ⟨hb0.le, hb.2⟩ hab
  have key : a * (α - F a) < b * (α - F b) := by
    have h1 : a * (α - F a) ≤ b * (α - F a) :=
      mul_le_mul_of_nonneg_right hab.le (sub_nonneg.2 hFa)
    have h2 : b * (α - F a) < b * (α - F b) :=
      mul_lt_mul_of_pos_left (by linarith) hb0
    linarith
  have ea : stemDensity F α a = a * (α - F a) / α := by
    rw [stemDensity]
    field_simp
  have eb : stemDensity F α b = b * (α - F b) / α := by
    rw [stemDensity]
    field_simp
  rw [ea, eb]
  exact div_lt_div_of_pos_right key h0

private theorem stemDensity_continuousOn (F : VolumeLimitation) {α : ℝ} (h0 : 0 < α) :
    ContinuousOn (stemDensity F α) (Icc (vStar F α) 1) := by
  have hv := vStar_mem F h0
  have hF : ContinuousOn F (Icc (vStar F α) 1) :=
    F.continuousOn_Icc.mono (Icc_subset_Icc hv.1 le_rfl)
  exact continuousOn_id.sub ((hF.mul continuousOn_id).div_const α)

/-- **Existence and uniqueness of the total density on the slow manifold.** For `α > 0` and a
stem-cell density `u ∈ [0, 1]`, exactly one total density `n ∈ [v*_α, 1]` satisfies
`n - F(n) n / α = u`; equivalently, exactly one point `(u, n - u)` of the slow manifold `M` has
total density `n ≥ v*_α`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, item 1, and equation (10). -/
theorem exists_unique_totalDensity (F : VolumeLimitation) {α u : ℝ} (hα : 0 < α)
    (hu : u ∈ Icc (0 : ℝ) 1) : ∃! n, n ∈ Icc (vStar F α) 1 ∧ stemDensity F α n = u := by
  have hv := vStar_mem F hα
  obtain ⟨n, hn, hsn⟩ := intermediate_value_Icc hv.2.le (stemDensity_continuousOn F hα)
    (by rw [stemDensity_vStar F hα, stemDensity_one F α]; exact hu)
  exact ⟨n, ⟨hn, hsn⟩, fun m hm ↦
    (stemDensity_strictMonoOn F hα).injOn hm.1 hn (hm.2.trans hsn.symm)⟩

/-- **Total density on the slow manifold.** The total density `n_α(u) = u + v_α(u)` of the point of
the slow manifold over the stem-cell density `u`: for `α > 0` and `u ∈ [0, 1]` the unique
`n ∈ [v*_α, 1]` with `n - F(n) n / α = u` (`exists_unique_totalDensity`), and `0` otherwise.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, items 1 and 2, Lemma 3 and equation (10). -/
noncomputable def totalDensity (F : VolumeLimitation) (α u : ℝ) : ℝ :=
  if h : 0 < α ∧ u ∈ Icc (0 : ℝ) 1 then (exists_unique_totalDensity F h.1 h.2).exists.choose
  else 0

/-- **Graph of the slow manifold.** The tumour-cell density `v_α(u) = n_α(u) - u` over the
stem-cell density `u ∈ [0, 1]`, where `n_α` is `totalDensity`: the slow manifold `M` written as
a graph.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
equation (6) and Lemma 1, item 1. -/
noncomputable def slowManifoldGraph (F : VolumeLimitation) (α u : ℝ) : ℝ :=
  totalDensity F α u - u

private theorem totalDensity_spec (F : VolumeLimitation) {α u : ℝ} (hα : 0 < α)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    totalDensity F α u ∈ Icc (vStar F α) 1 ∧ stemDensity F α (totalDensity F α u) = u := by
  rw [totalDensity]
  split_ifs with h
  · exact (exists_unique_totalDensity F hα hu).exists.choose_spec
  · exact absurd ⟨hα, hu⟩ h

private theorem stemDensity_mem (F : VolumeLimitation) {α n : ℝ} (hα : 0 < α)
    (hn : n ∈ Icc (vStar F α) 1) : stemDensity F α n ∈ Icc (0 : ℝ) 1 := by
  have hv := vStar_mem F hα
  have hmono := (stemDensity_strictMonoOn F hα).monotoneOn
  constructor
  · rw [← stemDensity_vStar F hα]
    exact hmono ⟨le_rfl, hv.2.le⟩ hn hn.1
  · rw [← stemDensity_one F α]
    exact hmono hn ⟨hv.2.le, le_rfl⟩ hn.2

private theorem totalDensity_eq (F : VolumeLimitation) {α u n : ℝ} (hα : 0 < α)
    (hn : n ∈ Icc (vStar F α) 1) (hsn : stemDensity F α n = u) : totalDensity F α u = n := by
  have hu : u ∈ Icc (0 : ℝ) 1 := hsn ▸ stemDensity_mem F hα hn
  have h := totalDensity_spec F hα hu
  exact (stemDensity_strictMonoOn F hα).injOn h.1 hn (h.2.trans hsn.symm)

private theorem totalDensity_zero (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) :
    totalDensity F α 0 = vStar F α :=
  totalDensity_eq F hα ⟨le_rfl, (vStar_mem F hα).2.le⟩ (stemDensity_vStar F hα)

private theorem totalDensity_one (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) :
    totalDensity F α 1 = 1 :=
  totalDensity_eq F hα ⟨(vStar_mem F hα).2.le, le_rfl⟩ (stemDensity_one F α)

private theorem totalDensity_strictMonoOn' (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (totalDensity F α) (Icc 0 1) := by
  intro a ha b hb hab
  have h1 := totalDensity_spec F hα ha
  have h2 := totalDensity_spec F hα hb
  by_contra h
  have := (stemDensity_strictMonoOn F hα).monotoneOn h2.1 h1.1 (not_lt.1 h)
  rw [h1.2, h2.2] at this
  linarith

private theorem totalDensity_continuousOn (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) :
    ContinuousOn (totalDensity F α) (Icc 0 1) := by
  have hv := vStar_mem F hα
  set v := vStar F α with hv_def
  have hrange : ∀ u ∈ Icc (0 : ℝ) 1, totalDensity F α u ∈ Icc v 1 := fun u hu ↦
    (totalDensity_spec F hα hu).1
  have hmonoOn := (totalDensity_strictMonoOn' F hα).monotoneOn
  let N : ℝ → ℝ := fun u ↦ if u < 0 then v + u else if 1 < u then u else totalDensity F α u
  have hmono : Monotone N := by
    intro a b hab
    simp only [N]
    by_cases ha : a < 0
    · by_cases hb : b < 0
      · simp only [ha, hb, ↓reduceIte]
        linarith
      · by_cases hb' : 1 < b
        · simp only [ha, hb, hb', ↓reduceIte]
          linarith [hv.2]
        · simp only [ha, hb, hb', ↓reduceIte]
          linarith [(hrange b ⟨not_lt.1 hb, not_lt.1 hb'⟩).1]
    · by_cases ha' : 1 < a
      · have hb : ¬ b < 0 := by linarith
        have hb' : 1 < b := by linarith
        simp only [ha, ha', hb, hb', ↓reduceIte]
        exact hab
      · have hb : ¬ b < 0 := by linarith
        by_cases hb' : 1 < b
        · simp only [ha, ha', hb, hb', ↓reduceIte]
          linarith [(hrange a ⟨not_lt.1 ha, not_lt.1 ha'⟩).2]
        · simp only [ha, ha', hb, hb', ↓reduceIte]
          exact hmonoOn ⟨not_lt.1 ha, not_lt.1 ha'⟩ ⟨not_lt.1 hb, not_lt.1 hb'⟩ hab
  have hsurj : Function.Surjective N := by
    intro y
    rcases lt_or_ge y v with hy | hy
    · refine ⟨y - v, ?_⟩
      simp only [N, show y - v < 0 by linarith, ↓reduceIte]
      ring
    · rcases le_or_gt y 1 with hy1 | hy1
      · have hu := stemDensity_mem F hα ⟨hy, hy1⟩
        refine ⟨stemDensity F α y, ?_⟩
        simp only [N, not_lt.2 hu.1, not_lt.2 hu.2, ↓reduceIte]
        exact totalDensity_eq F hα ⟨hy, hy1⟩ rfl
      · refine ⟨y, ?_⟩
        simp only [N, show ¬ y < 0 by linarith, hy1, ↓reduceIte]
  refine (hmono.continuous_of_surjective hsurj).continuousOn.congr fun u hu ↦ ?_
  simp only [N, not_lt.2 hu.1, not_lt.2 hu.2, ↓reduceIte]

private theorem totalDensity_tendsto (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) (a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    Tendsto (totalDensity F α) (𝓝[Icc 0 1] a) (𝓝[Icc (vStar F α) 1] (totalDensity F α a)) :=
  tendsto_nhdsWithin_iff.2 ⟨totalDensity_continuousOn F hα a ha,
    eventually_nhdsWithin_of_forall fun _ hu ↦ (totalDensity_spec F hα hu).1⟩

private theorem add_slowManifoldGraph (F : VolumeLimitation) (α u : ℝ) :
    u + slowManifoldGraph F α u = totalDensity F α u := by
  rw [slowManifoldGraph]
  ring

private theorem mul_slowManifoldGraph (F : VolumeLimitation) {α u : ℝ} (hα : 0 < α)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    α * slowManifoldGraph F α u = F (totalDensity F α u) * totalDensity F α u := by
  have hs := (totalDensity_spec F hα hu).2
  rw [stemDensity] at hs
  rw [slowManifoldGraph]
  set n := totalDensity F α u
  rw [← hs]
  field_simp
  ring

/-- **The slow manifold over `[0, 1]`.** For `α > 0` and `u ∈ [0, 1]`, the point
`(u, v_α(u))` lies on the slow manifold `M`, with `v_α(u) ≥ 0` and total density
`v*_α ≤ u + v_α(u) ≤ 1`; and `v_α(u)` is the only `v` with `(u, v) ∈ M` and
`u + v ∈ [v*_α, 1]`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, item 1, and equation (10). -/
theorem slowManifoldGraph_mem (F : VolumeLimitation) {α u : ℝ} (hα : 0 < α)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (u, slowManifoldGraph F α u) ∈ slowManifold F α ∧ 0 ≤ slowManifoldGraph F α u ∧
      u + slowManifoldGraph F α u ∈ Icc (vStar F α) 1 ∧
      ∀ v, (u, v) ∈ slowManifold F α → u + v ∈ Icc (vStar F α) 1 → v = slowManifoldGraph F α u := by
  have hspec := totalDensity_spec F hα hu
  have hv := vStar_mem F hα
  have hmul := mul_slowManifoldGraph F hα hu
  have hn0 : 0 ≤ totalDensity F α u := hv.1.trans hspec.1.1
  refine ⟨?_, ?_, ?_, fun v hv' hnv ↦ ?_⟩
  · change α * slowManifoldGraph F α u =
      F (u + slowManifoldGraph F α u) * (u + slowManifoldGraph F α u)
    rw [add_slowManifoldGraph]
    exact hmul
  · have : 0 ≤ α * slowManifoldGraph F α u := hmul ▸ mul_nonneg (F.nonneg hn0) hn0
    nlinarith
  · rw [add_slowManifoldGraph]
    exact hspec.1
  · have hv'' : α * v = F (u + v) * (u + v) := hv'
    have hs : stemDensity F α (u + v) = u := by
      rw [stemDensity, ← hv'']
      field_simp
      ring
    have := totalDensity_eq F hα hnv hs
    rw [slowManifoldGraph, this]
    ring

/-- **The slow manifold is a graph over positive stem-cell densities.** For `α > 0`, `0 < u ≤ 1`
and `v ≥ 0`, the point `(u, v)` lies on the slow manifold `M` if and only if `v = v_α(u)`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, item 1. -/
theorem mem_slowManifold_iff (F : VolumeLimitation) {α u v : ℝ} (hα : 0 < α)
    (hu : u ∈ Ioc (0 : ℝ) 1) (hv : 0 ≤ v) :
    (u, v) ∈ slowManifold F α ↔ v = slowManifoldGraph F α u := by
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
  constructor
  · intro hM
    have hM' : α * v = F (u + v) * (u + v) := hM
    refine (slowManifoldGraph_mem F hα hu').2.2.2 v hM ⟨?_, ?_⟩
    · rcases lt_or_ge α 1 with h1 | h1
      · by_contra hlt
        push Not at hlt
        have hspec := vStar_spec' F hα h1
        have hFn : α < F (u + v) := lt_of_eq_of_lt hspec.2.symm
          (F.strictAntiOn' ⟨by linarith [hu.1], by linarith [hspec.1.2]⟩
            ⟨hspec.1.1.le, hspec.1.2.le⟩ hlt)
        nlinarith [mul_pos (sub_pos.2 hFn) hu.1, mul_nonneg (sub_pos.2 hFn).le hv, mul_pos hα hu.1]
      · rw [vStar_of_one_le F h1]
        linarith [hu.1]
    · by_contra hgt
      push Not at hgt
      rw [F.eq_zero_of_one_le _ hgt.le, zero_mul] at hM'
      have : v = 0 := (mul_eq_zero.1 hM').resolve_left hα.ne'
      linarith [hu.2]
  · rintro rfl
    exact (slowManifoldGraph_mem F hα hu').1

/-- **The slow manifold over the axis `u = 0`.** For `α > 0` and `v ≥ 0`, the point `(0, v)` lies
on `M` if and only if `v = 0` or `v = v*_α`: the trivial state and the starting point of the
graph, which coincide when `α ≥ 1`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, items 3 and 4, and its proof. -/
theorem mem_slowManifold_zero_iff (F : VolumeLimitation) {α v : ℝ} (hα : 0 < α) (hv : 0 ≤ v) :
    ((0 : ℝ), v) ∈ slowManifold F α ↔ v = 0 ∨ v = vStar F α := by
  change α * v = F (0 + v) * (0 + v) ↔ _
  rw [zero_add]
  constructor
  · intro h
    have h' : v * (α - F v) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Or.inl h0
    · right
      have hFv : F v = α := by linarith
      have hv1 : v ≤ 1 := by
        by_contra hgt
        push Not at hgt
        rw [F.eq_zero_of_one_le v hgt.le] at hFv
        linarith
      rcases lt_or_ge α 1 with h1 | h1
      · exact (vStar_eq_of F hα h1 ⟨hv, hv1⟩ hFv).symm
      · rw [vStar_of_one_le F h1]
        by_contra hne
        have := F.lt_one (lt_of_le_of_ne hv (Ne.symm hne))
        linarith
  · rintro (rfl | rfl)
    · simp
    · rcases lt_or_ge α 1 with h1 | h1
      · rw [(vStar_spec' F hα h1).2]
      · rw [vStar_of_one_le F h1]
        simp

/-- **Endpoints, positivity and continuity of the slow manifold.** For `α > 0`, the graph `v_α`
starts at `v_α(0) = v*_α` and ends at `v_α(1) = 0`, is positive on `(0, 1)` and continuous on
`[0, 1]`; in particular `v_α(u) → v*_α` as `u → 0⁺` and `v_α(u) → 0` as `u → 1⁻`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, items 3–5. -/
theorem slowManifoldGraph_endpoints (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) :
    slowManifoldGraph F α 0 = vStar F α ∧ slowManifoldGraph F α 1 = 0 ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 < slowManifoldGraph F α u) ∧
      ContinuousOn (slowManifoldGraph F α) (Icc 0 1) ∧
      Tendsto (slowManifoldGraph F α) (𝓝[>] 0) (𝓝 (vStar F α)) ∧
      Tendsto (slowManifoldGraph F α) (𝓝[<] 1) (𝓝 0) := by
  have hcont : ContinuousOn (slowManifoldGraph F α) (Icc 0 1) :=
    (totalDensity_continuousOn F hα).sub continuousOn_id
  have h0 : slowManifoldGraph F α 0 = vStar F α := by
    rw [slowManifoldGraph, totalDensity_zero F hα, sub_zero]
  have h1 : slowManifoldGraph F α 1 = 0 := by
    rw [slowManifoldGraph, totalDensity_one F hα, sub_self]
  refine ⟨h0, h1, fun u hu ↦ ?_, hcont, ?_, ?_⟩
  · have hu' := Ioo_subset_Icc_self hu
    have hmono := totalDensity_strictMonoOn' F hα
    have hlt1 : totalDensity F α u < 1 := by
      have := hmono hu' ⟨zero_le_one, le_rfl⟩ hu.2
      rwa [totalDensity_one F hα] at this
    have hgt : vStar F α < totalDensity F α u := by
      have := hmono ⟨le_rfl, zero_le_one⟩ hu' hu.1
      rwa [totalDensity_zero F hα] at this
    have hn0 : 0 < totalDensity F α u := (vStar_mem F hα).1.trans_lt hgt
    have hmul := mul_slowManifoldGraph F hα hu'
    have : 0 < α * slowManifoldGraph F α u :=
      hmul ▸ mul_pos (F.pos_of_lt_one hn0.le hlt1) hn0
    exact pos_of_mul_pos_right this hα.le
  · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
    have := ((hcont 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hmem).tendsto
    rwa [h0] at this
  · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
    have := ((hcont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin hmem).tendsto
    rwa [h1] at this

private theorem hasDerivWithinAt_of_leftInverse {f g : ℝ → ℝ} {f' a : ℝ} {s t : Set ℝ}
    (hg : Tendsto g (𝓝[s] a) (𝓝[t] (g a))) (hf : HasDerivWithinAt f f' t (g a)) (hf' : f' ≠ 0)
    (ha : a ∈ s) (hfg : ∀ᶠ x in 𝓝[s] a, f (g x) = x) : HasDerivWithinAt g f'⁻¹ s a :=
  HasFDerivWithinAt.of_local_left_inverse
    (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 f' hf')) hg hf ha hfg

private theorem stemDensity_hasDerivWithinAt (F : VolumeLimitation) {α n : ℝ} (hα : 0 < α)
    (hn : n ∈ Icc (vStar F α) 1) :
    HasDerivWithinAt (stemDensity F α)
      ((α - derivWithin F (Icc 0 1) n * n - F n) / α) (Icc (vStar F α) 1) n := by
  have hv := vStar_mem F hα
  have hsub : Icc (vStar F α) 1 ⊆ Icc 0 1 := Icc_subset_Icc hv.1 le_rfl
  have hF := (F.hasDerivWithinAt (hsub hn)).mono hsub
  have h := ((hasDerivAt_id' n).hasDerivWithinAt).sub
    ((hF.mul ((hasDerivAt_id' n).hasDerivWithinAt)).div_const α)
  have e : stemDensity F α = fun x ↦ x - F x * x / α := rfl
  rw [e]
  convert h using 1
  field_simp
  ring

private theorem totalDensity_hasDerivWithinAt (F : VolumeLimitation) {α u : ℝ} (hα : 0 < α)
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hD : α - derivWithin F (Icc 0 1) (totalDensity F α u) * totalDensity F α u -
      F (totalDensity F α u) ≠ 0) :
    HasDerivWithinAt (totalDensity F α) (α / (α - derivWithin F (Icc 0 1) (totalDensity F α u) *
      totalDensity F α u - F (totalDensity F α u))) (Icc 0 1) u := by
  have hspec := totalDensity_spec F hα hu
  have h := hasDerivWithinAt_of_leftInverse (totalDensity_tendsto F hα u hu)
    (stemDensity_hasDerivWithinAt F hα hspec.1) (div_ne_zero hD hα.ne') hu
    (eventually_nhdsWithin_of_forall fun x hx ↦ (totalDensity_spec F hα hx).2)
  rwa [inv_div] at h

private theorem pos_denominator (F : VolumeLimitation) {α u : ℝ} (hα : 0 < α)
    (hu : u ∈ Icc (0 : ℝ) 1) (hu₀ : u ≠ 0 ∨ α ≠ 1) :
    0 < α - derivWithin F (Icc 0 1) (totalDensity F α u) * totalDensity F α u -
      F (totalDensity F α u) := by
  have hspec := totalDensity_spec F hα hu
  have hv := vStar_mem F hα
  set n := totalDensity F α u with hn_def
  have hn0 : 0 ≤ n := hv.1.trans hspec.1.1
  have hF' : derivWithin F (Icc 0 1) n < 0 := F.derivWithin_neg n ⟨hn0, hspec.1.2⟩
  have hFn : F n ≤ α := F_le_of_vStar_le F hα hspec.1.1
  rcases hn0.lt_or_eq with hpos | hzero
  · nlinarith [mul_pos (neg_pos.2 hF') hpos]
  · have hs := hspec.2
    rw [← hzero, stemDensity] at hs
    have hu0 : u = 0 := by simpa using hs.symm
    have hα1 : α ≠ 1 := hu₀.resolve_left (not_not.2 hu0)
    have hα1' : 1 ≤ α := by
      by_contra h
      push Not at h
      have := (vStar_spec' F hα h).1.1
      linarith [hspec.1.1]
    rw [← hzero, F.apply_zero]
    have : 1 < α := lt_of_le_of_ne hα1' (Ne.symm hα1)
    linarith

/-- **Slope of the slow manifold.** Let `α > 0` and `u ∈ [0, 1]`, excluding the single point
`u = 0` when `α = 1`. Write `n = u + v_α(u)` for the total density and `F'` for the derivative of
`F` within `[0, 1]`. Then `D = α - F'(n) n - F(n) > 0`, the total density `u ↦ u + v_α(u)` has
derivative `α / D > 0`, and `v_α` has derivative
`v_α'(u) = (F'(n) n + F(n)) / (α - F'(n) n - F(n))`, all within `[0, 1]` (one-sided at the
endpoints). The excluded point is the vertical tangent of `slowManifoldGraph_slope_zero`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, item 2, equation (9), and Lemma 3. -/
theorem hasDerivWithinAt_slowManifoldGraph (F : VolumeLimitation) {α u : ℝ} (hα : 0 < α)
    (hu : u ∈ Icc (0 : ℝ) 1) (hu₀ : u ≠ 0 ∨ α ≠ 1) :
    let n := u + slowManifoldGraph F α u
    let F' := derivWithin F (Icc 0 1)
    0 < α - F' n * n - F n ∧
      HasDerivWithinAt (fun u ↦ u + slowManifoldGraph F α u) (α / (α - F' n * n - F n))
        (Icc 0 1) u ∧
      0 < α / (α - F' n * n - F n) ∧
      HasDerivWithinAt (slowManifoldGraph F α) ((F' n * n + F n) / (α - F' n * n - F n))
        (Icc 0 1) u := by
  dsimp only
  simp only [add_slowManifoldGraph]
  have hD := pos_denominator F hα hu hu₀
  have hd := totalDensity_hasDerivWithinAt F hα hu hD.ne'
  refine ⟨hD, hd, div_pos hα hD, ?_⟩
  have e : slowManifoldGraph F α = fun x ↦ totalDensity F α x - x := rfl
  rw [e]
  have hD0 := hD.ne'
  convert hd.sub ((hasDerivAt_id' u).hasDerivWithinAt) using 1
  field_simp
  ring

/-- **Slope of the slow manifold at its starting point.** Let `α > 0`, `v = v*_α`, and `F'` the
derivative of `F` within `[0, 1]`. If `α < 1`, then
`v_α'(0) = -(α + F'(v) v) / (F'(v) v)`; if `α > 1`, then `v_α'(0) = 1 / (α - 1)`; and if `α = 1`,
then `v_α` is not differentiable within `[0, 1]` at `0` (its tangent there is vertical). The
derivatives are taken within `[0, 1]`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 1, item 6, and the proof of Lemma 3. -/
theorem slowManifoldGraph_slope_zero (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) :
    let v := vStar F α
    let F' := derivWithin F (Icc 0 1)
    (α < 1 → HasDerivWithinAt (slowManifoldGraph F α) (-(α + F' v * v) / (F' v * v))
        (Icc 0 1) 0) ∧
      (1 < α → HasDerivWithinAt (slowManifoldGraph F α) (1 / (α - 1)) (Icc 0 1) 0) ∧
      (α = 1 → ¬ DifferentiableWithinAt ℝ (slowManifoldGraph F α) (Icc 0 1) 0) := by
  dsimp only
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn0 : (0 : ℝ) + slowManifoldGraph F α 0 = vStar F α := by
    rw [add_slowManifoldGraph, totalDensity_zero F hα]
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have h := (hasDerivWithinAt_slowManifoldGraph F hα h0 (Or.inr h1.ne)).2.2.2
    simp only [hn0, (vStar_spec' F hα h1).2] at h
    have hv := (vStar_spec' F hα h1).1
    have hF' := F.derivWithin_neg (vStar F α) (Ioo_subset_Icc_self hv)
    have hne : derivWithin F (Icc 0 1) (vStar F α) * vStar F α ≠ 0 :=
      (mul_neg_of_neg_of_pos hF' hv.1).ne
    convert h using 1
    field_simp
    ring
  · have h := (hasDerivWithinAt_slowManifoldGraph F hα h0 (Or.inr h1.ne')).2.2.2
    simp only [hn0, vStar_of_one_le F h1.le, F.apply_zero, mul_zero, zero_add, sub_zero] at h
    exact h
  · subst h1
    intro hdiff
    have hdiffN : DifferentiableWithinAt ℝ (totalDensity F 1) (Icc 0 1) 0 := by
      have := hdiff.add differentiableWithinAt_id
      convert this using 1
      funext x
      simp [slowManifoldGraph]
    have htd0 : totalDensity F 1 0 = 0 := by
      rw [totalDensity_zero F hα, vStar_of_one_le F le_rfl]
    have hφ := stemDensity_hasDerivWithinAt F hα (totalDensity_spec F hα h0).1
    have hval : (1 - derivWithin F (Icc 0 1) (totalDensity F 1 0) * totalDensity F 1 0 -
        F (totalDensity F 1 0)) / 1 = 0 := by
      rw [htd0, F.apply_zero]
      ring
    rw [hval] at hφ
    exact not_differentiableWithinAt_of_local_left_inverse_hasDerivWithinAt_zero h0
      (uniqueDiffOn_Icc zero_lt_one 0 h0) hφ (fun x hx ↦ (totalDensity_spec F hα hx).1)
      (eventually_nhdsWithin_of_forall fun x hx ↦ (totalDensity_spec F hα hx).2) hdiffN

/-- **A higher tumour-cell death rate lowers the slow manifold.** If `0 < α₂ < α₁` and
`0 < u < 1`, then `v_{α₁}(u) < v_{α₂}(u)`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 2. -/
theorem slowManifoldGraph_lt_of_lt (F : VolumeLimitation) {α₁ α₂ u : ℝ} (hα₂ : 0 < α₂)
    (hα : α₂ < α₁) (hu : u ∈ Ioo (0 : ℝ) 1) :
    slowManifoldGraph F α₁ u < slowManifoldGraph F α₂ u := by
  have hα₁ : 0 < α₁ := hα₂.trans hα
  have hu' := Ioo_subset_Icc_self hu
  have hv₁ : 0 < slowManifoldGraph F α₁ u := (slowManifoldGraph_endpoints F hα₁).2.2.1 u hu
  have hv₂ : 0 < slowManifoldGraph F α₂ u := (slowManifoldGraph_endpoints F hα₂).2.2.1 u hu
  have hm₁ := slowManifoldGraph_mem F hα₁ hu'
  have hm₂ := slowManifoldGraph_mem F hα₂ hu'
  set v₁ := slowManifoldGraph F α₁ u
  set v₂ := slowManifoldGraph F α₂ u
  have hM₁ : α₁ * v₁ = F (u + v₁) * (u + v₁) := hm₁.1
  have hM₂ : α₂ * v₂ = F (u + v₂) * (u + v₂) := hm₂.1
  by_contra hle
  push Not at hle
  have hF : F (u + v₁) ≤ F (u + v₂) := F.strictAntiOn'.antitoneOn
    ⟨by linarith [hu.1], hm₂.2.2.1.2⟩ ⟨by linarith [hu.1], hm₁.2.2.1.2⟩ (by linarith)
  have e₁ : v₁ * (α₁ - F (u + v₁)) = F (u + v₁) * u := by linear_combination hM₁
  have e₂ : v₂ * (α₂ - F (u + v₂)) = F (u + v₂) * u := by linear_combination hM₂
  have hFpos : 0 < F (u + v₂) := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hα₂ hv₂, mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ u + v₂ by
      linarith [hu.1])]
  have hpos : 0 < α₂ - F (u + v₂) := by
    have : 0 < v₂ * (α₂ - F (u + v₂)) := by
      rw [e₂]
      exact mul_pos hFpos hu.1
    exact pos_of_mul_pos_right this hv₂.le
  nlinarith [mul_le_mul_of_nonneg_right hF hu.1.le,
    mul_lt_mul_of_pos_left (show α₂ - F (u + v₂) < α₁ - F (u + v₁) by linarith) hv₁,
    mul_le_mul_of_nonneg_right hle hpos.le]

/-- **The total density increases along the slow manifold.** For `α > 0`, the total density
`n(u) = u + v_α(u)` is strictly increasing on `[0, 1]`, from `n(0) = v*_α` to `n(1) = 1`; its
derivative is positive (`hasDerivWithinAt_slowManifoldGraph`).

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Lemma 3. -/
theorem totalDensity_strictMonoOn (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun u ↦ u + slowManifoldGraph F α u) (Icc 0 1) ∧
      0 + slowManifoldGraph F α 0 = vStar F α ∧ 1 + slowManifoldGraph F α 1 = 1 := by
  simp only [add_slowManifoldGraph]
  exact ⟨totalDensity_strictMonoOn' F hα, totalDensity_zero F hα, totalDensity_one F hα⟩

/-- **Reaction term on the slow manifold.** The reaction term `f(u) = F(u + v_α(u)) u` of the
reduced equation `u_τ = d u_xx + f(u)` on the slow manifold, for stem-cell densities
`u ∈ [0, 1]`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
equation (11) and the proof of Lemma 4. -/
noncomputable def reaction (F : VolumeLimitation) (α u : ℝ) : ℝ :=
  F (u + slowManifoldGraph F α u) * u

private theorem reaction_eq (F : VolumeLimitation) (α u : ℝ) :
    reaction F α u = F (totalDensity F α u) * u := by
  rw [reaction, add_slowManifoldGraph]

private theorem continuousWithinAt_rate (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) :
    ContinuousWithinAt (fun u ↦ F (totalDensity F α u)) (Icc 0 1) 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hv := vStar_mem F hα
  have hmaps : MapsTo (totalDensity F α) (Icc 0 1) (Icc 0 1) := fun x hx ↦
    ⟨hv.1.trans (totalDensity_spec F hα hx).1.1, (totalDensity_spec F hα hx).1.2⟩
  exact (F.continuousOn_Icc _ (hmaps h0)).comp (totalDensity_continuousOn F hα 0 h0) hmaps

/-- **The reduced reaction term is of Fisher–KPP type.** For `α > 0` let `f(u) = F(u + v_α(u)) u`
and `F₁ = F'(1)`, the derivative of `F` within `[0, 1]` at `1`. Then `f(0) = f(1) = 0`, `f > 0` on
`(0, 1)`, `f'(0) = F(v*_α) > 0` and `f'(1) = α F₁ / (α - F₁) < 0`, the derivatives taken within
`[0, 1]` (one-sided). So `u_τ = d u_xx + f(u)` is monostable with carrying capacity `1`. The
formula `f'(0) = F(v*_α)` holds also for `α = 1`, where `v_α` has a vertical tangent at `0`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Definition 1, Lemma 4 and equations (12) and (13). -/
theorem reaction_fisherKPP (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) :
    let f := reaction F α
    let F₁ := derivWithin F (Icc 0 1) 1
    f 0 = 0 ∧ f 1 = 0 ∧ (∀ u ∈ Ioo (0 : ℝ) 1, 0 < f u) ∧
      HasDerivWithinAt f (F (vStar F α)) (Icc 0 1) 0 ∧ 0 < F (vStar F α) ∧
      HasDerivWithinAt f (α * F₁ / (α - F₁)) (Icc 0 1) 1 ∧ α * F₁ / (α - F₁) < 0 := by
  dsimp only
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hF₁ : derivWithin F (Icc 0 1) 1 < 0 := F.derivWithin_neg 1 h1
  have hv := vStar_mem F hα
  have hf : reaction F α = fun u ↦ F (totalDensity F α u) * u := funext (reaction_eq F α)
  refine ⟨by simp [reaction], ?_, fun u hu ↦ ?_, ?_, F.pos_of_lt_one hv.1 hv.2, ?_, ?_⟩
  · rw [reaction_eq, totalDensity_one F hα, F.apply_one, zero_mul]
  · have hu' := Ioo_subset_Icc_self hu
    have hlt : totalDensity F α u < 1 := by
      have := totalDensity_strictMonoOn' F hα hu' h1 hu.2
      rwa [totalDensity_one F hα] at this
    have hn0 : 0 ≤ totalDensity F α u := hv.1.trans (totalDensity_spec F hα hu').1.1
    rw [reaction_eq]
    exact mul_pos (F.pos_of_lt_one hn0 hlt) hu.1
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have ht : Tendsto (fun u ↦ F (totalDensity F α u)) (𝓝[Icc 0 1 \ {0}] 0)
        (𝓝 (F (vStar F α))) := by
      have := ((continuousWithinAt_rate F hα).mono
        (show Icc (0 : ℝ) 1 \ {0} ⊆ Icc 0 1 from fun _ hx ↦ hx.1)).tendsto
      rwa [totalDensity_zero F hα] at this
    refine ht.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    have hx0 : x ≠ 0 := fun h ↦ hx.2 h
    rw [slope_def_field, reaction_eq, reaction_eq, mul_zero, sub_zero, sub_zero]
    field_simp
  · have hD := pos_denominator F hα h1 (Or.inl one_ne_zero)
    have hd := totalDensity_hasDerivWithinAt F hα h1 hD.ne'
    rw [totalDensity_one F hα, F.apply_one] at hd
    have hFd : HasDerivWithinAt F (derivWithin F (Icc 0 1) 1) (Icc 0 1) (totalDensity F α 1) := by
      rw [totalDensity_one F hα]
      exact F.hasDerivWithinAt h1
    have hmaps : MapsTo (totalDensity F α) (Icc 0 1) (Icc 0 1) := fun x hx ↦
      ⟨hv.1.trans (totalDensity_spec F hα hx).1.1, (totalDensity_spec F hα hx).1.2⟩
    have hprod := (hFd.comp 1 hd hmaps).mul ((hasDerivAt_id' (1 : ℝ)).hasDerivWithinAt
      (s := Icc 0 1))
    rw [hf]
    have hne : α - derivWithin F (Icc 0 1) 1 ≠ 0 := by linarith
    refine hprod.congr_deriv ?_
    rw [Function.comp_apply, totalDensity_one F hα, F.apply_one]
    field_simp
    ring
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hF₁) (by linarith)

/-- **The reduced reaction term lies below its tangent at `0`.** For `α > 0` and `u ∈ [0, 1]`,
`f(u) = F(u + v_α(u)) u ≤ F(v*_α) u = f'(0) u`. This is the sufficient condition (14) of
Shyntar et al. for the reduced front to be linearly determined; since `F` is decreasing it
amounts to `u + v_α(u) ≥ v*_α`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
proof of Theorem 1, condition (14). -/
theorem reaction_le_mul (F : VolumeLimitation) {α u : ℝ} (hα : 0 < α) (hu : u ∈ Icc (0 : ℝ) 1) :
    reaction F α u ≤ F (vStar F α) * u := by
  rw [reaction_eq]
  have hspec := totalDensity_spec F hα hu
  have hv := vStar_mem F hα
  exact mul_le_mul_of_nonneg_right (F.strictAntiOn'.antitoneOn ⟨hv.1, hv.2.le⟩
    ⟨hv.1.trans hspec.1.1, hspec.1.2⟩ hspec.1.1) hu.1

/-- **Piecewise minimal invasion speed.** The speed `σ*(α) = 2 √(d min(α, 1))` for stem-cell
motility `d` and tumour-cell death rate `α`: `2 √(d α)` for `0 < α < 1` and `2 √d` for `α ≥ 1`;
for `α ≤ 0`, outside the model, its value is `0`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Theorem 1. -/
noncomputable def invasionSpeed (d α : ℝ) : ℝ := 2 * √(d * min α 1)

/-- **Linear spreading speed.** For `d, r > 0`, the linearised equation `u_τ = d u_xx + r u` has an
exponential front `u = e^{-μ (x - σ τ)}` with decay rate `μ > 0`, that is `d μ² - σ μ + r = 0`,
exactly for `σ ≥ 2 √(d r)`: `2 √(d r)` is the least such speed.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
proof of Theorem 1 (the minimal speed `2 √(d f'(0))` of a linearly determined front). -/
theorem isLeast_linearSpreadingSpeed {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    IsLeast {σ : ℝ | ∃ μ > 0, d * μ ^ 2 - σ * μ + r = 0} (2 * √(d * r)) := by
  constructor
  · refine ⟨√(r / d), Real.sqrt_pos.2 (div_pos hr hd), ?_⟩
    have h1 : √(r / d) ^ 2 = r / d := Real.sq_sqrt (div_pos hr hd).le
    have h2 : √(d * r) * √(r / d) = r := by
      rw [← Real.sqrt_mul (mul_pos hd hr).le, show d * r * (r / d) = r ^ 2 by field_simp,
        Real.sqrt_sq hr.le]
    rw [h1, show 2 * √(d * r) * √(r / d) = 2 * r by rw [mul_assoc, h2]]
    field_simp
    ring
  · rintro σ ⟨μ, hμ, hσ⟩
    have hσμ : σ * μ = d * μ ^ 2 + r := by linarith
    have hσ0 : 0 ≤ σ := by
      by_contra h
      push Not at h
      nlinarith [mul_le_mul_of_nonneg_right h.le hμ.le, mul_pos hd (pow_pos hμ 2)]
    have hsq : 4 * (d * r) ≤ σ ^ 2 := by
      have : 4 * (d * r) * μ ^ 2 ≤ σ ^ 2 * μ ^ 2 := by
        calc 4 * (d * r) * μ ^ 2 ≤ (d * μ ^ 2 + r) ^ 2 := by nlinarith [sq_nonneg (d * μ ^ 2 - r)]
          _ = (σ * μ) ^ 2 := by rw [hσμ]
          _ = σ ^ 2 * μ ^ 2 := by ring
      exact le_of_mul_le_mul_right this (by positivity)
    have hs := Real.sq_sqrt (mul_pos hd hr).le
    have hs0 := Real.sqrt_nonneg (d * r)
    nlinarith

/-- **Minimal invasion speed on the slow manifold.** For `d > 0` and `α > 0`, with
`f'(0) = F(v*_α)` the linear growth rate of the reduced reaction term (`reaction_fisherKPP`),
`σ*(α) = 2 √(d f'(0))` is the least speed of an exponential front of the linearised reduced
equation, and `σ*(α) = 2 √(d α)` for `α < 1`, `σ*(α) = 2 √d` for `α ≥ 1`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Theorem 1 and its proof. -/
theorem invasionSpeed_eq (F : VolumeLimitation) {d α : ℝ} (hd : 0 < d) (hα : 0 < α) :
    invasionSpeed d α = 2 * √(d * F (vStar F α)) ∧
      IsLeast {σ : ℝ | ∃ μ > 0, d * μ ^ 2 - σ * μ + F (vStar F α) = 0} (invasionSpeed d α) ∧
      (α < 1 → invasionSpeed d α = 2 * √(d * α)) ∧ (1 ≤ α → invasionSpeed d α = 2 * √d) := by
  have e : invasionSpeed d α = 2 * √(d * F (vStar F α)) := by rw [invasionSpeed, F_vStar F hα]
  refine ⟨e, ?_, fun h ↦ by rw [invasionSpeed, min_eq_left h.le],
    fun h ↦ by rw [invasionSpeed, min_eq_right h, mul_one]⟩
  rw [e]
  exact isLeast_linearSpreadingSpeed hd (F.pos_of_lt_one (vStar_mem F hα).1 (vStar_mem F hα).2)

/-- **The tumour invasion paradox.** For `d > 0`, the minimal invasion speed
`σ*(α) = 2 √(d min(α, 1))` strictly increases with the tumour-cell death rate on `(0, 1]`, equals
`2 √d` for every `α ≥ 1`, so each death rate in `(0, 1)` invades more slowly than every death
rate `≥ 1`; it is continuous in `α`, so the branches `2 √(d α)` and `2 √d` join at `α = 1`, and it
tends to `0` as `α → 0⁺`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Theorem 1 and the Remark after it. -/
theorem invasionSpeed_paradox {d : ℝ} (hd : 0 < d) :
    StrictMonoOn (invasionSpeed d) (Ioc 0 1) ∧ (∀ α, 1 ≤ α → invasionSpeed d α = 2 * √d) ∧
      (∀ α ∈ Ioo (0 : ℝ) 1, ∀ β, 1 ≤ β → invasionSpeed d α < invasionSpeed d β) ∧
      Continuous (invasionSpeed d) ∧ Tendsto (invasionSpeed d) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (invasionSpeed d) :=
    continuous_const.mul ((continuous_const.mul (continuous_id.min continuous_const)).sqrt)
  have hconst : ∀ α, 1 ≤ α → invasionSpeed d α = 2 * √d := fun α h ↦ by
    rw [invasionSpeed, min_eq_right h, mul_one]
  refine ⟨fun a ha b hb hab ↦ ?_, hconst, fun α hα β hβ ↦ ?_, hcont, ?_⟩
  · rw [invasionSpeed, invasionSpeed, min_eq_left ha.2, min_eq_left hb.2]
    have := Real.sqrt_lt_sqrt (mul_pos hd ha.1).le (mul_lt_mul_of_pos_left hab hd)
    linarith
  · rw [hconst β hβ, invasionSpeed, min_eq_left hα.2.le]
    have := Real.sqrt_lt_sqrt (mul_pos hd hα.1).le (show d * α < d by nlinarith [hα.2])
    linarith
  · have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h0 : invasionSpeed d 0 = 0 := by simp [invasionSpeed]
    rwa [h0] at h

/-- **Exact slow manifold for linear volume limitation.** For `F(n) = (1 - n)⁺` and `α > 0`:
`v*_α = max(1 - α, 0)`, and for `u ∈ [0, 1]`, with `s = √((1 - α)² + 4 α u)`,
`v_α(u) = (1 - α - 2 u + s) / 2` and `f(u) = F(u + v_α(u)) u = u (1 + α - s) / 2`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
equations (6) and (11) with the volume limitation `F = (1 - n)⁺` of their simulations. -/
theorem linear_slowManifold {α : ℝ} (hα : 0 < α) :
    vStar VolumeLimitation.linear α = max (1 - α) 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        slowManifoldGraph VolumeLimitation.linear α u =
            (1 - α - 2 * u + √((1 - α) ^ 2 + 4 * α * u)) / 2 ∧
          reaction VolumeLimitation.linear α u = u * (1 + α - √((1 - α) ^ 2 + 4 * α * u)) / 2 := by
  have hv : vStar VolumeLimitation.linear α = max (1 - α) 0 := by
    rcases lt_or_ge α 1 with h1 | h1
    · rw [max_eq_left (by linarith)]
      refine vStar_eq_of _ hα h1 ⟨by linarith, by linarith⟩ ?_
      rw [VolumeLimitation.linear_apply, max_eq_left (by linarith)]
      ring
    · rw [vStar_of_one_le _ h1, max_eq_right (by linarith)]
  refine ⟨hv, fun u hu ↦ ?_⟩
  have hrad : 0 ≤ (1 - α) ^ 2 + 4 * α * u := by nlinarith [hu.1]
  set s := √((1 - α) ^ 2 + 4 * α * u) with hs
  have hs2 : s ^ 2 = (1 - α) ^ 2 + 4 * α * u := Real.sq_sqrt hrad
  have habs : |1 - α| ≤ s := Real.abs_le_sqrt (by nlinarith [hu.1])
  have hle : s ≤ 1 + α := by
    rw [hs]
    calc √((1 - α) ^ 2 + 4 * α * u) ≤ √((1 + α) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hu.2])
      _ = 1 + α := Real.sqrt_sq (by linarith)
  set N := (1 - α + s) / 2 with hN
  have hN1 : N ≤ 1 := by rw [hN]; linarith
  have hNv : vStar VolumeLimitation.linear α ≤ N := by
    rw [hv, hN]
    exact max_le (by linarith [(abs_le.1 habs).2]) (by linarith [(abs_le.1 habs).1])
  have hFN : VolumeLimitation.linear N = 1 - N := by
    rw [VolumeLimitation.linear_apply, max_eq_left (by linarith)]
  have key : α * N - (1 - N) * N = α * u := by
    rw [hN]
    linear_combination (1 / 4 : ℝ) * hs2
  have hsd : stemDensity VolumeLimitation.linear α N = u := by
    rw [stemDensity, hFN]
    field_simp
    linarith
  have htd := totalDensity_eq _ hα ⟨hNv, hN1⟩ hsd
  refine ⟨by rw [slowManifoldGraph, htd, hN]; ring, ?_⟩
  rw [reaction_eq, htd, hFN, hN]
  ring

/-- **Invasion initial data.** A continuous, nonincreasing stem-cell density `u₀ : ℝ → [0, 1]`
with `u₀(x) → 1` as `x → -∞` that vanishes to the right of some threshold `x*`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Definition 2 and assumption A1. -/
def IsInvasionData (u₀ : ℝ → ℝ) : Prop :=
  Continuous u₀ ∧ Antitone u₀ ∧ (∀ x, u₀ x ∈ Icc (0 : ℝ) 1) ∧ Tendsto u₀ atBot (𝓝 1) ∧
    ∃ xStar, ∀ x, xStar < x → u₀ x = 0

/-- **Classical solution of the reduced equation.** A solution `u(x, τ)` of the reduced equation
`u_τ = d u_xx + f(u)` on the slow manifold, `f = reaction F α`, on `ℝ × [0, ∞)` with initial
data `u₀`: `u` is jointly continuous on `ℝ × [0, ∞)`, equals `u₀` at `τ = 0`, takes values in
`[0, 1]`, and for `τ > 0` is twice continuously differentiable in `x` and differentiable in `τ`
with `∂u/∂τ = d ∂²u/∂x² + f(u)`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
equation (11), assumption A1 and Theorem 1. -/
def IsReducedSolution (F : VolumeLimitation) (α d : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (univ ×ˢ Ici 0) ∧ (∀ x, u x 0 = u₀ x) ∧
    (∀ x τ, 0 ≤ τ → u x τ ∈ Icc (0 : ℝ) 1) ∧
    ∀ τ, 0 < τ → ContDiff ℝ 2 (fun y ↦ u y τ) ∧
      ∀ x, HasDerivAt (fun s ↦ u x s) (d * deriv (deriv fun y ↦ u y τ) x + reaction F α (u x τ)) τ

/-- **Travelling front of the reduced equation.** A front of speed `σ` of the reduced equation
`u_τ = d u_xx + f(u)`, `f = reaction F α`: a twice continuously differentiable profile `φ` with
`d φ'' + σ φ' + f(φ) = 0`, `0 < φ < 1`, `φ(z) → 1` as `z → -∞` and `φ(z) → 0` as `z → ∞`, so
that `u(x, τ) = φ(x - σ τ)` invades the empty state at speed `σ`
(`IsTravellingFront.isReducedSolution`).

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
section Travelling Wave Analysis: the ansatz `u(x, τ) = φ(x - σ τ)` with `φ(-∞) = 1` and `φ(∞) = 0`.
-/
def IsTravellingFront (F : VolumeLimitation) (α d σ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∀ z, d * deriv (deriv φ) z + σ * deriv φ z + reaction F α (φ z) = 0) ∧
    (∀ z, φ z ∈ Ioo (0 : ℝ) 1) ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0)

/-- **A travelling front is a solution of the reduced equation.** If `φ` is a travelling front of
speed `σ`, then `u(x, τ) = φ(x - σ τ)` is a classical solution of `u_τ = d u_xx + f(u)` with
initial data `φ`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
the travelling-wave ansatz `u(x, τ) = φ(x - σ τ)` of their travelling wave analysis. -/
theorem IsTravellingFront.isReducedSolution {F : VolumeLimitation} {α d σ : ℝ} {φ : ℝ → ℝ}
    (h : IsTravellingFront F α d σ φ) : IsReducedSolution F α d φ (fun x τ ↦ φ (x - σ * τ)) := by
  obtain ⟨hφ, hode, hrange, -, -⟩ := h
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  refine ⟨?_, fun x ↦ by simp, fun x τ _ ↦ Ioo_subset_Icc_self (hrange _), fun τ _ ↦
    ⟨hφ.comp (contDiff_id.sub contDiff_const), fun x ↦ ?_⟩⟩
  · exact (hφ.continuous.comp
      (continuous_fst.sub (continuous_const.mul continuous_snd))).continuousOn
  · have hd1 : deriv (fun y ↦ φ (y - σ * τ)) = fun y ↦ deriv φ (y - σ * τ) :=
      funext fun y ↦ deriv_comp_sub_const (f := φ) (a := σ * τ) (x := y)
    have hd2 : deriv (fun y ↦ deriv φ (y - σ * τ)) = fun y ↦ deriv (deriv φ) (y - σ * τ) :=
      funext fun y ↦ deriv_comp_sub_const (f := deriv φ) (a := σ * τ) (x := y)
    rw [hd1, hd2]
    have hlin : HasDerivAt (fun s ↦ x - σ * s) (-σ) τ := by
      simpa using ((hasDerivAt_id τ).const_mul σ).const_sub x
    have hcomp := (hdiff (x - σ * τ)).hasDerivAt.comp τ hlin
    refine hcomp.congr_deriv ?_
    linarith [hode (x - σ * τ)]

/-- **No reduced front below the minimal speed.** Let `α, d > 0` and `f'(0) = F(v*_α)`. If
`σ² < 4 d f'(0)`, the reduced equation `u_τ = d u_xx + f(u)` has no travelling front of speed `σ`.
Consequently every front of nonnegative speed `σ` has `σ ≥ σ*(α) = invasionSpeed d α`. The proof
writes the profile as `φ = e^{-σ z / (2d)} w`, where `d w'' + (F(n_α(φ)) - σ² / (4d)) w = 0`, and
compares `w` with a sine near `+∞` (Sturm), which forces `φ` to change sign.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Theorem 1 (the minimal speed `σ* = 2 √(d f'(0))` of the reduced fronts). -/
theorem not_isTravellingFront_of_sq_lt (F : VolumeLimitation) {α d σ : ℝ} {φ : ℝ → ℝ}
    (hα : 0 < α) (hd : 0 < d) :
    (σ ^ 2 < 4 * d * F (vStar F α) → ¬ IsTravellingFront F α d σ φ) ∧
      (0 ≤ σ → IsTravellingFront F α d σ φ → invasionSpeed d α ≤ σ) := by
  have hmain : σ ^ 2 < 4 * d * F (vStar F α) → ¬ IsTravellingFront F α d σ φ := by
    rintro hσ ⟨hφ, hode, hrange, -, hlim⟩
    set r := F (vStar F α) with hr_def
    have hU : ∀ z, HasDerivAt φ (deriv φ z) z := fun z ↦
      ((hφ.differentiable (by norm_num)) z).hasDerivAt
    have hU' : ∀ z, HasDerivAt (deriv φ) (deriv (deriv φ) z) z := fun z ↦
      (hφ.differentiable_deriv_two z).hasDerivAt
    have hU'' : ∀ z, deriv (deriv φ) z =
        -(σ * deriv φ z + F (totalDensity F α (φ z)) * φ z) / d := fun z ↦ by
      have := hode z
      rw [reaction_eq] at this
      field_simp
      linarith
    have hFU : Tendsto (fun z ↦ F (totalDensity F α (φ z))) atTop (𝓝 r) := by
      have hU0 : Tendsto φ atTop (𝓝[Icc 0 1] 0) := tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun z ↦ Ioo_subset_Icc_self (hrange z)⟩
      have := (continuousWithinAt_rate F hα).tendsto.comp hU0
      rwa [totalDensity_zero F hα] at this
    set δ := 4 * d * r - σ ^ 2 with hδ
    have hδpos : 0 < δ := by linarith
    have hgap : r - δ / (8 * d) < r := by
      have : 0 < δ / (8 * d) := by positivity
      linarith
    obtain ⟨Z, hZ⟩ := eventually_atTop.1 (hFU.eventually (lt_mem_nhds hgap))
    set k := √(δ / (8 * d ^ 2)) with hk
    have hkpos : 0 < k := Real.sqrt_pos.2 (by positivity)
    have hk2 : k ^ 2 = δ / (8 * d ^ 2) := Real.sq_sqrt (by positivity)
    set μ := σ / (2 * d) with hμ
    let w : ℝ → ℝ := fun z ↦ Real.exp (μ * z) * φ z
    let w' : ℝ → ℝ := fun z ↦ Real.exp (μ * z) * (μ * φ z + deriv φ z)
    let q : ℝ → ℝ := fun z ↦ (F (totalDensity F α (φ z)) - σ ^ 2 / (4 * d)) / d
    have hexp : ∀ z, HasDerivAt (fun z ↦ Real.exp (μ * z)) (Real.exp (μ * z) * μ) z := fun z ↦ by
      simpa using ((hasDerivAt_id z).const_mul μ).exp
    have hw : ∀ z, HasDerivAt w (w' z) z := fun z ↦ by
      convert (hexp z).mul (hU z) using 1
      simp only [w']
      ring
    have hw' : ∀ z, HasDerivAt w' (-(q z) * w z) z := fun z ↦ by
      convert (hexp z).mul (((hU z).const_mul μ).fun_add (hU' z)) using 1
      simp only [q, w, hμ]
      rw [hU'' z]
      field_simp
      ring
    let sn : ℝ → ℝ := fun z ↦ Real.sin (k * (z - Z))
    let cs : ℝ → ℝ := fun z ↦ k * Real.cos (k * (z - Z))
    have hlin : ∀ z, HasDerivAt (fun z ↦ k * (z - Z)) k z := fun z ↦ by
      simpa using ((hasDerivAt_id z).sub_const Z).const_mul k
    have hsn : ∀ z, HasDerivAt sn (cs z) z := fun z ↦ by
      convert (hlin z).sin using 1
      simp only [cs]
      ring
    have hcs : ∀ z, HasDerivAt cs (-(k ^ 2) * sn z) z := fun z ↦ by
      convert ((hlin z).cos).const_mul k using 1
      simp only [sn]
      ring
    let W : ℝ → ℝ := fun z ↦ w' z * sn z - w z * cs z
    have hW : ∀ z, HasDerivAt W ((k ^ 2 - q z) * w z * sn z) z := fun z ↦ by
      convert ((hw' z).mul (hsn z)).sub ((hw z).mul (hcs z)) using 1
      ring
    set b := Z + Real.pi / k with hb
    have hZb : Z ≤ b := by
      rw [hb]
      have := div_pos Real.pi_pos hkpos
      linarith
    have hanti : AntitoneOn W (Icc Z b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc Z b)
        (fun z _ ↦ (hW z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hW z).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
      rw [interior_Icc] at hz
      rw [(hW z).deriv]
      have hwpos : 0 < w z := mul_pos (Real.exp_pos _) (hrange z).1
      have hsnn : 0 ≤ sn z := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hz.1]) ?_
        have : z - Z ≤ Real.pi / k := by linarith [hz.2]
        calc k * (z - Z) ≤ k * (Real.pi / k) := mul_le_mul_of_nonneg_left this hkpos.le
          _ = Real.pi := by field_simp
      have hq : k ^ 2 ≤ q z := by
        have hFz := hZ z hz.1.le
        have e : q z = δ / (8 * d ^ 2) + (F (totalDensity F α (φ z)) - (r - δ / (8 * d))) / d := by
          simp only [q, hδ]
          field_simp
          ring
        rw [hk2, e]
        have : 0 ≤ (F (totalDensity F α (φ z)) - (r - δ / (8 * d))) / d :=
          div_nonneg (by linarith) hd.le
        linarith
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 hq) hwpos.le) hsnn
      nlinarith
    have hWle := hanti ⟨le_rfl, hZb⟩ ⟨hZb, le_rfl⟩ hZb
    have hWZ : W Z = -(w Z * k) := by simp [W, sn, cs]
    have hWb : W b = w b * k := by
      have : k * (b - Z) = Real.pi := by
        rw [hb]
        field_simp
        ring
      simp [W, sn, cs, this]
    have hwZ : 0 < w Z := mul_pos (Real.exp_pos _) (hrange Z).1
    have hwb : 0 < w b := mul_pos (Real.exp_pos _) (hrange b).1
    rw [hWZ, hWb] at hWle
    nlinarith [mul_pos hkpos hwZ, mul_pos hkpos hwb]
  refine ⟨hmain, fun hσ0 hfront ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  rw [(invasionSpeed_eq F hd hα).1] at hlt
  have hr0 : 0 ≤ d * F (vStar F α) := mul_nonneg hd.le (F.nonneg (vStar_mem F hα).1)
  have hs := Real.sq_sqrt hr0
  exact hmain (by nlinarith [mul_self_lt_mul_self hσ0 hlt]) hfront

end Domains.Biology.CancerGenomics.StemCellSlowManifold
