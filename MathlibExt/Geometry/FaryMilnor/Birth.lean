/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Defs
public import MathlibExt.Geometry.FaryMilnor.Birth.Planar

/-!
# A third maximum from a tangent great circle

If every unit direction in which the height of a smooth knot is nonconstant has at least two
strict local maxima, then some nonempty open set of directions has at least three.

Let `t₀` be a time at which `‖r t‖` is maximal, so that `⟪r, r'⟫ = 0` and
`⟪r, r''⟫ + ‖r'‖² ≤ 0` at `t₀`, and let `B` be a unit vector orthogonal to `r'(t₀)` and
`r''(t₀)`. If the height `⟪B, r⟫` is constant, the curve is planar and
`MathlibExt.Geometry.FaryMilnor.Birth.hasThreeBumps_of_planar` applies (a turning point of the
tangent angle, or else a contradiction with the rotation index `±1`). Otherwise `t₀` is a
degenerate critical point of `⟪±B, r⟫`: a strict local maximum of one of them is split into two
by tilting along `-r(t₀)`
(`MathlibExt.Geometry.FaryMilnor.Birth.hasThreeBumps_of_split`), and a critical point that is
neither a strict local maximum nor a local minimum gives birth to a new maximum by tilting along
`±r'(t₀)` (`MathlibExt.Geometry.FaryMilnor.Birth.hasThreeBumps_of_birth`); since the height is
analytic and nonconstant, these cases are exhaustive. Three bumps of one height persist for all
nearby directions (`MathlibExt.Geometry.FaryMilnor.Birth.exists_isOpen_of_hasThreeBumps`).

## References

* J. Milnor, *On the total curvature of knots*, Ann. of Math. (2) 52 (1950) 248–257.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

namespace Birth

variable {r : ℝ → Space}

/-- Any two vectors of `ℝ³` are orthogonal to a common unit vector. -/
theorem exists_unit_orthogonal (a c : Space) :
    ∃ B : Space, ‖B‖ = 1 ∧ inner ℝ B a = 0 ∧ inner ℝ B c = 0 := by
  set K := Submodule.span ℝ (Set.range ![a, c]) with hK
  have hKle : Module.finrank ℝ K ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) (b := ![a, c])
    rw [Fintype.card_fin] at this
    exact this
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace_fin] at hsum
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have ha : inner ℝ a x = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))) hx
  have hc : inner ℝ c x = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))) hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  · rw [real_inner_smul_left, real_inner_comm, ha, mul_zero]
  · rw [real_inner_smul_left, real_inner_comm, hc, mul_zero]

/-- A smooth knot attains the maximum of `‖r t‖²` at some `t₀`. -/
theorem exists_forall_norm_sq_le (hr : IsSmoothKnot r) :
    ∃ t₀, ∀ t, ‖r t‖ ^ 2 ≤ ‖r t₀‖ ^ 2 := by
  have hcont : Continuous fun t => ‖r t‖ ^ 2 :=
    ((contDiff_two hr).continuous.norm).pow 2
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 period_pos.le) (hcont.continuousOn (s := Icc 0 period))
  refine ⟨t₀, fun t => ?_⟩
  obtain ⟨s, hs, hrs⟩ := hr.periodic.exists_mem_Ico₀ period_pos t
  rw [hrs]
  exact ht₀ (Ico_subset_Icc_self hs)

/-- Under the two-maxima hypothesis, the height of a smooth knot in some nonzero direction has
three bumps in a period. -/
theorem exists_hasThreeBumps (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v) :
    ∃ v : Space, v ≠ 0 ∧ HasThreeBumps (height r v) := by
  obtain ⟨t₀, hmax⟩ := exists_forall_norm_sq_le hr
  -- first and second order conditions at the farthest point from the origin
  have hf : ∀ t, HasDerivAt (fun t => ‖r t‖ ^ 2) (2 * inner ℝ (r t) (deriv r t)) t :=
    fun t => (hasDerivAt_curve hr t).norm_sq
  have hloc : IsLocalMax (fun t => ‖r t‖ ^ 2) t₀ := Filter.Eventually.of_forall hmax
  have hd1 : inner ℝ (r t₀) (deriv r t₀) = 0 := by
    have := hloc.hasDerivAt_eq_zero (hf t₀); linarith
  have hd2 : inner ℝ (r t₀) (deriv (deriv r) t₀) + ‖deriv r t₀‖ ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hg : HasDerivAt (fun t => 2 * inner ℝ (r t) (deriv r t))
        (2 * (inner ℝ (r t₀) (deriv (deriv r) t₀) + ‖deriv r t₀‖ ^ 2)) t₀ := by
      have := ((hasDerivAt_curve hr t₀).inner ℝ (hasDerivAt_deriv_curve hr t₀)).const_mul 2
      rw [real_inner_self_eq_norm_sq] at this
      exact this
    obtain ⟨s, hs⟩ := (eventually_lt_of_deriv2_pos hf (by rw [hd1, mul_zero]) hg
      (by linarith)).exists
    linarith [hmax s]
  obtain ⟨B, hB, hB1, hB2⟩ := exists_unit_orthogonal (deriv r t₀) (deriv (deriv r) t₀)
  by_cases hconst : ∀ t, height r B t = height r B 0
  · exact hasThreeBumps_of_planar hr h2 hB hconst
  have hw1 : inner ℝ (-r t₀) (deriv r t₀) = 0 := by rw [inner_neg_left, hd1, neg_zero]
  have hw2 : 0 < inner ℝ (-r t₀) (deriv (deriv r) t₀) := by
    have hreg := hr.regular t₀
    unfold velocity at hreg
    have : 0 < ‖deriv r t₀‖ ^ 2 := by positivity
    rw [inner_neg_left]
    linarith
  by_cases hmB : IsStrictLocalMaxAt (height r B) t₀
  · exact hasThreeBumps_of_split hr h2 hB hmB hB1 hB2 hw1 hw2
  by_cases hmB' : IsStrictLocalMaxAt (height r (-B)) t₀
  · exact hasThreeBumps_of_split hr h2 (by rw [norm_neg, hB]) hmB'
      (by rw [inner_neg_left, hB1, neg_zero]) (by rw [inner_neg_left, hB2, neg_zero]) hw1 hw2
  by_cases hlow : ∃ᶠ c in 𝓝 t₀, height r B c < height r B t₀
  · exact hasThreeBumps_of_birth hr h2 hB hB1 hmB hlow
  -- otherwise `t₀` is a non-strict local minimum, so the height in the direction `B` is constant
  exfalso
  apply hconst
  rw [not_frequently] at hlow
  have hfr : ∃ᶠ s in 𝓝[≠] t₀, height r B s = height r B t₀ := by
    unfold IsStrictLocalMaxAt at hmB'
    rw [not_eventually] at hmB'
    refine (hmB'.and_eventually (nhdsWithin_le_nhds hlow)).mono fun s hs => ?_
    simp only [height_neg, neg_lt_neg_iff, not_lt] at hs
    exact le_antisymm hs.1 hs.2
  intro t
  rw [eq_of_frequently_eq (analyticAt_height hr B) hfr t,
    eq_of_frequently_eq (analyticAt_height hr B) hfr 0]

end Birth

/-- If in every unit direction with nonconstant height a smooth knot has at least two strict local
maxima of the height on a period, then on a nonempty open set of unit directions it has at least
three. -/
theorem exists_isOpen_three_le_maxCount {r : ℝ → Space} (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v) :
    ∃ U : Set (Metric.sphere (0 : Space) 1),
      IsOpen U ∧ U.Nonempty ∧ ∀ v ∈ U, 3 ≤ maxCount r (v : Space) := by
  obtain ⟨v, hv, h3⟩ := Birth.exists_hasThreeBumps hr h2
  exact Birth.exists_isOpen_of_hasThreeBumps hr hv h3

end MathlibExt.Geometry.FaryMilnor
