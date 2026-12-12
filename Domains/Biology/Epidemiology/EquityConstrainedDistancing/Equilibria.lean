/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EquityConstrainedDistancing.Dynamics
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Nash equilibria of the two-type social distancing game

An agent of type `j` playing `u` pays
`J j u = G j (I₀ + (1 - I₀)(1 - e^{-u F})) - s j 0 u ū 0 - s j 1 u ū 1` (`Model.cost`), where
`F = r ∫₀ᵀ I^f` is the infection pressure of the action distributions and `ū l` the mean action
of type `l`. A pair of action distributions is a Nash equilibrium when almost every agent of each
type plays an action that minimizes its cost over `[u_m, u_M]` (`Model.IsNashEquilibrium`).

## Main results

* `concaveOn_cost`: the cost is concave in the action.
* `bestResponse_endpoints`: the smaller endpoint cost is the minimum over `[u_m, u_M]`, and when
  `F > 0` every best response is `u_m` or `u_M`.
* `isNashEquilibrium_twoPoint_iff`: Proposition 2 of the source: if a fraction `ũ j` of type `j`
  plays `u_M` and the rest `u_m` (`Model.twoPoint`), the profile is a Nash equilibrium iff for
  each `j`, `Δ j = 0` when `0 < ũ j < 1`, `Δ j ≥ 0` when `ũ j = 0` and `Δ j ≤ 0` when `ũ j = 1`,
  where `Δ j = Model.costDiff M ũ j`.
* `eq_twoPoint_of_isNashEquilibrium`: if `T > 0`, every action distribution that is a Nash
  equilibrium is such a two-point profile.
* `twoPoint_forms`: Corollary 1 of the source: under equal valuation (and `T > 0`, `u_m < u_M`),
  the equilibrium fractions are `(0, 0)`, `(ũ 0, 0)`, `(1, 0)`, `(1, ũ 1)` or `(1, 1)`.
* `isNashEquilibrium_twoPoint_zero`: Corollary 2 of the source: if `u_m = 0`, everyone playing
  `u_m` is a Nash equilibrium.

## References

* I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Nash Social Distancing Games with Equity
  Constraints: How Inequality Aversion Affects the Spread of Epidemics", arXiv:2009.00146,
  Sections 2 and 3.
-/

@[expose] public section

open MeasureTheory Set

namespace Domains.Biology.Epidemiology.EquityConstrainedDistancing

namespace Model

variable (M : Model)

/-- **Mean action of a type in the two-type distancing game.** For action distributions `μ`, the
mean action of type `l` is `ū l = (∫ u dμ l(u)) / n l`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2. -/
noncomputable def meanAction (μ : Fin 2 → Measure ℝ) (l : Fin 2) : ℝ := (∫ u, u ∂μ l) / M.n l

/-- **Cost of an agent in the two-type distancing game.** For action distributions `μ`, an agent
of type `j` playing `u` pays
`G j (I₀ + (1 - I₀)(1 - e^{-u F})) - s j 0 u ū 0 - s j 1 u ū 1`, where `F` is the infection
pressure `infectionPressure M μ` and `ū l = (∫ u dμ l) / n l` the mean action of type `l`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2. -/
noncomputable def cost (μ : Fin 2 → Measure ℝ) (j : Fin 2) (u : ℝ) : ℝ :=
  M.G j * (M.I₀ + (1 - M.I₀) * (1 - Real.exp (-(u * M.infectionPressure μ)))) -
    M.s j 0 * u * M.meanAction μ 0 - M.s j 1 * u * M.meanAction μ 1

/-- **Nash equilibrium of the two-type distancing game.** Action distributions `μ` form a Nash
equilibrium when, for each type `j`, `μ j`-almost every action `u` minimizes the cost
`cost M μ j` over `[u_m, u_M]`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Sections 2–3. -/
def IsNashEquilibrium (μ : Fin 2 → Measure ℝ) : Prop :=
  ∀ j, ∀ᵐ u ∂μ j, ∀ v ∈ Icc M.um M.uM, M.cost μ j u ≤ M.cost μ j v

/-- **Two-point profile in the two-type distancing game.** For `ũ : Fin 2 → ℝ`, a fraction `ũ j`
of type `j` plays `u_M` and the rest plays `u_m`:
`twoPoint M ũ j = n j (1 - ũ j) δ_{u_m} + n j ũ j δ_{u_M}`, with the coefficients taken through
`ENNReal.ofReal` (so the formula holds for `ũ j ∈ [0, 1]`).

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 3. -/
noncomputable def twoPoint (ũ : Fin 2 → ℝ) : Fin 2 → Measure ℝ := fun j =>
  ENNReal.ofReal (M.n j * (1 - ũ j)) • Measure.dirac M.um +
    ENNReal.ofReal (M.n j * ũ j) • Measure.dirac M.uM

/-- **Cost difference of the two actions in a two-point profile.** For `ũ : Fin 2 → ℝ` and a type
`j`, `costDiff M ũ j = G j (1 - I₀)(e^{-u_m F} - e^{-u_M F}) - (u_M - u_m)(s j 0 ū 0 +
s j 1 ū 1)`, where `F = infectionPressure M (twoPoint M ũ)` and `ū l = u_m + (u_M - u_m) ũ l`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Proposition 2 (the
two sides of its conditions). -/
noncomputable def costDiff (ũ : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  M.G j * (1 - M.I₀) * (Real.exp (-(M.um * M.infectionPressure (M.twoPoint ũ))) -
      Real.exp (-(M.uM * M.infectionPressure (M.twoPoint ũ)))) -
    (M.uM - M.um) * (M.s j 0 * (M.um + (M.uM - M.um) * ũ 0) +
      M.s j 1 * (M.um + (M.uM - M.um) * ũ 1))

private theorem G_pos' (j : Fin 2) : 0 < M.G j := by
  fin_cases j
  · exact M.G_pos
  · exact M.G_pos.trans M.G_lt

section Cost

variable (μ : Fin 2 → Measure ℝ)

-- The cost is the constant `G j`, minus a convex exponential term, minus a linear term.
theorem cost_eq (j : Fin 2) (u : ℝ) : M.cost μ j u = M.G j -
    M.G j * (1 - M.I₀) * Real.exp (-(u * M.infectionPressure μ)) -
    u * (M.s j 0 * M.meanAction μ 0 + M.s j 1 * M.meanAction μ 1) := by
  unfold cost
  ring

/-- **Concavity of the cost in the two-type distancing game.** For any pair of measures `μ` and
any type `j`, the cost `u ↦ cost M μ j u` is concave on `ℝ`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2 (from the
second derivative `-G j (1 - I₀) F² e^{-u F}` of the cost). -/
theorem concaveOn_cost (j : Fin 2) : ConcaveOn ℝ univ (M.cost μ j) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set F := M.infectionPressure μ
  have hexp := convexOn_exp.2 (mem_univ (-(x * F))) (mem_univ (-(y * F))) ha hb hab
  simp only [smul_eq_mul] at hexp ⊢
  rw [show a * -(x * F) + b * -(y * F) = -((a * x + b * y) * F) by ring] at hexp
  have hG : 0 ≤ M.G j * (1 - M.I₀) :=
    mul_nonneg (M.G_pos' j).le (by linarith [M.I₀_lt_one])
  have key := mul_le_mul_of_nonneg_left hexp hG
  rw [cost_eq, cost_eq, cost_eq]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [key]

-- Along the segment from `x` to `y`, the cost lies above the chord; strictly so when `F > 0`.
private theorem chord_le_cost (j : Fin 2) {x y a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    a * M.cost μ j x + (1 - a) * M.cost μ j y ≤ M.cost μ j (a * x + (1 - a) * y) := by
  have := (M.concaveOn_cost μ j).2 (mem_univ x) (mem_univ y) ha.1 (sub_nonneg.2 ha.2)
    (by ring)
  simpa only [smul_eq_mul] using this

private theorem chord_lt_cost (hF : 0 < M.infectionPressure μ) (j : Fin 2) {x y a : ℝ} (hxy : x ≠ y)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    a * M.cost μ j x + (1 - a) * M.cost μ j y < M.cost μ j (a * x + (1 - a) * y) := by
  set F := M.infectionPressure μ
  have hne : -(x * F) ≠ -(y * F) := by
    intro h
    exact hxy (mul_right_cancel₀ hF.ne' (neg_inj.1 h))
  have hexp := strictConvexOn_exp.2 (mem_univ (-(x * F))) (mem_univ (-(y * F))) hne ha.1
    (sub_pos.2 ha.2) (by ring)
  simp only [smul_eq_mul] at hexp
  rw [show a * -(x * F) + (1 - a) * -(y * F) = -((a * x + (1 - a) * y) * F) by ring] at hexp
  have hG : 0 < M.G j * (1 - M.I₀) :=
    mul_pos (M.G_pos' j) (by linarith [M.I₀_lt_one])
  have key := mul_lt_mul_of_pos_left hexp hG
  rw [cost_eq, cost_eq, cost_eq]
  nlinarith [key]

/-- **Best responses at the endpoints in the two-type distancing game.** For any pair of measures
`μ` and any type `j`, `min (J j u_m) (J j u_M) ≤ J j u` for every `u ∈ [u_m, u_M]`, where
`J j = cost M μ j`; and if the infection pressure `F` of `μ` is positive, the inequality is strict
for `u_m < u < u_M`, so every best response is `u_m` or `u_M`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2 (from the
concavity of the cost, the possible minimizers are `u_m` and `u_M`). Not stated in the cited
source: the hypothesis `F > 0` for the strict part, without which it can fail (if `F = 0` and
`s j 0 ū 0 + s j 1 ū 1 = 0`, the cost is constant in `u`). -/
theorem bestResponse_endpoints (j : Fin 2) :
    (∀ u ∈ Icc M.um M.uM, min (M.cost μ j M.um) (M.cost μ j M.uM) ≤ M.cost μ j u) ∧
    (0 < M.infectionPressure μ → ∀ u ∈ Ioo M.um M.uM,
      min (M.cost μ j M.um) (M.cost μ j M.uM) < M.cost μ j u) := by
  constructor
  · intro u hu
    exact (M.concaveOn_cost μ j).min_le_of_mem_Icc (mem_univ _) (mem_univ _) hu
  · intro hF u hu
    have hlt : M.um < M.uM := hu.1.trans hu.2
    set a := (M.uM - u) / (M.uM - M.um)
    have ha : a ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos (by linarith [hu.2]) (by linarith)
      · rw [div_lt_one (by linarith)]; linarith [hu.1]
    have hu' : a * M.um + (1 - a) * M.uM = u := by
      simp only [a]
      field_simp
      ring
    have := M.chord_lt_cost μ hF j hlt.ne ha
    rw [hu'] at this
    calc min (M.cost μ j M.um) (M.cost μ j M.uM)
        = a * min (M.cost μ j M.um) (M.cost μ j M.uM) +
          (1 - a) * min (M.cost μ j M.um) (M.cost μ j M.uM) := by ring
      _ ≤ a * M.cost μ j M.um + (1 - a) * M.cost μ j M.uM := by
          gcongr
          · exact ha.1.le
          · exact min_le_left _ _
          · linarith [ha.2]
          · exact min_le_right _ _
      _ < M.cost μ j u := this

-- `u_m` is a best response iff it costs no more than `u_M`.
private theorem isMin_um_iff (j : Fin 2) :
    (∀ v ∈ Icc M.um M.uM, M.cost μ j M.um ≤ M.cost μ j v) ↔
      M.cost μ j M.um ≤ M.cost μ j M.uM := by
  refine ⟨fun h => h _ ⟨M.um_le_uM, le_rfl⟩, fun h v hv => ?_⟩
  have := (M.bestResponse_endpoints μ j).1 v hv
  rwa [min_eq_left h] at this

-- `u_M` is a best response iff it costs no more than `u_m`.
private theorem isMin_uM_iff (j : Fin 2) :
    (∀ v ∈ Icc M.um M.uM, M.cost μ j M.uM ≤ M.cost μ j v) ↔
      M.cost μ j M.uM ≤ M.cost μ j M.um := by
  refine ⟨fun h => h _ ⟨le_rfl, M.um_le_uM⟩, fun h v hv => ?_⟩
  have := (M.bestResponse_endpoints μ j).1 v hv
  rwa [min_eq_right h] at this

end Cost

section TwoPoint

variable {M} {ũ : Fin 2 → ℝ}

private theorem um_mem : M.um ∈ Icc M.um M.uM := ⟨le_rfl, M.um_le_uM⟩

private theorem uM_mem : M.uM ∈ Icc M.um M.uM := ⟨M.um_le_uM, le_rfl⟩

private theorem isActionDistribution_twoPoint (hũ : ∀ j, ũ j ∈ Icc (0 : ℝ) 1) :
    M.IsActionDistribution (M.twoPoint ũ) := by
  intro j
  have hn := M.n_pos j
  have h1 : 0 ≤ M.n j * (1 - ũ j) := mul_nonneg hn.le (sub_nonneg.2 (hũ j).2)
  have h2 : 0 ≤ M.n j * ũ j := mul_nonneg hn.le (hũ j).1
  constructor
  · simp only [twoPoint, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1 h2]
    congr 1
    ring
  · simp only [twoPoint, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Measure.dirac_apply, Measure.dirac_apply, indicator_of_notMem (not_not.2 um_mem),
      indicator_of_notMem (not_not.2 uM_mem), mul_zero, mul_zero, add_zero]

private theorem integral_twoPoint (hũ : ∀ j, ũ j ∈ Icc (0 : ℝ) 1) (j : Fin 2) (f : ℝ → ℝ) :
    ∫ u, f u ∂M.twoPoint ũ j = M.n j * (1 - ũ j) * f M.um + M.n j * ũ j * f M.uM := by
  have hn := M.n_pos j
  have h1 : 0 ≤ M.n j * (1 - ũ j) := mul_nonneg hn.le (sub_nonneg.2 (hũ j).2)
  have h2 : 0 ≤ M.n j * ũ j := mul_nonneg hn.le (hũ j).1
  have hi : ∀ a : ℝ, ∀ c : ℝ, Integrable f (ENNReal.ofReal c • Measure.dirac a) := fun a c =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [twoPoint, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal h2, smul_eq_mul, smul_eq_mul]

private theorem meanAction_twoPoint (hũ : ∀ j, ũ j ∈ Icc (0 : ℝ) 1) (l : Fin 2) :
    M.meanAction (M.twoPoint ũ) l = M.um + (M.uM - M.um) * ũ l := by
  rw [meanAction, integral_twoPoint hũ]
  field_simp [(M.n_pos l).ne']
  ring

private theorem costDiff_eq_cost_sub (hũ : ∀ j, ũ j ∈ Icc (0 : ℝ) 1) (j : Fin 2) :
    M.costDiff ũ j = M.cost (M.twoPoint ũ) j M.uM - M.cost (M.twoPoint ũ) j M.um := by
  rw [cost_eq, cost_eq, meanAction_twoPoint hũ, meanAction_twoPoint hũ, costDiff]
  ring

-- Almost every action of a scaled point mass satisfies `p` iff the mass is zero or `p` holds at
-- the point.
private theorem ae_smul_dirac_iff {p : ℝ → Prop} {c : ℝ} {a : ℝ} :
    (∀ᵐ u ∂(ENNReal.ofReal c • Measure.dirac a), p u) ↔ (0 < c → p a) := by
  by_cases hc : 0 < c
  · have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc
    rw [Measure.ae_ennreal_smul_measure_eq hc', ae_dirac_eq]
    simp [hc]
  · have : ENNReal.ofReal c = 0 := ENNReal.ofReal_eq_zero.2 (not_lt.1 hc)
    simp [this, hc]

/-- **Nash equilibria of two-point profiles in the two-type distancing game.** Let a fraction
`ũ j ∈ [0, 1]` of type `j` play `u_M` and the rest `u_m`, so that `ū j = u_m + (u_M - u_m) ũ j`,
and let `Δ j = G j (1 - I₀)(e^{-u_m F} - e^{-u_M F}) - (u_M - u_m)(s j 0 ū 0 + s j 1 ū 1)`, with
`F` the infection pressure of the profile (`Δ j = costDiff M ũ j`). The profile is a Nash
equilibrium iff for each type `j`: `Δ j = 0` if `0 < ũ j < 1`, `Δ j ≥ 0` if `ũ j = 0`, and
`Δ j ≤ 0` if `ũ j = 1`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Proposition 2. -/
theorem isNashEquilibrium_twoPoint_iff (hũ : ∀ j, ũ j ∈ Icc (0 : ℝ) 1) :
    M.IsNashEquilibrium (M.twoPoint ũ) ↔ ∀ j,
      (0 < ũ j ∧ ũ j < 1 → M.costDiff ũ j = 0) ∧ (ũ j = 0 → 0 ≤ M.costDiff ũ j) ∧
        (ũ j = 1 → M.costDiff ũ j ≤ 0) := by
  have hj : ∀ j, (∀ᵐ u ∂M.twoPoint ũ j, ∀ v ∈ Icc M.um M.uM,
      M.cost (M.twoPoint ũ) j u ≤ M.cost (M.twoPoint ũ) j v) ↔
      (ũ j < 1 → 0 ≤ M.costDiff ũ j) ∧ (0 < ũ j → M.costDiff ũ j ≤ 0) := by
    intro j
    have hn := M.n_pos j
    rw [twoPoint, ae_add_measure_iff, ae_smul_dirac_iff, ae_smul_dirac_iff, isMin_um_iff,
      isMin_uM_iff, costDiff_eq_cost_sub hũ]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => sub_nonneg.2 (h1 (mul_pos hn (sub_pos.2 h))),
        fun h => sub_nonpos.2 (h2 (mul_pos hn h))⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => sub_nonneg.1 (h1 ?_), fun h => sub_nonpos.1 (h2 ?_)⟩
      · by_contra h'
        push Not at h'
        have : 1 - ũ j ≤ 0 := by
          by_contra h''
          push Not at h''
          exact absurd (mul_pos hn h'') (not_lt.2 (by linarith))
        nlinarith
      · by_contra h'
        push Not at h'
        nlinarith
  simp only [IsNashEquilibrium, hj]
  refine forall_congr' fun j => ?_
  have h0 := (hũ j).1
  have h1 := (hũ j).2
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun h => le_antisymm (hb h.1) (ha h.2), fun h => ha (by linarith),
      fun h => hb (by linarith)⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h0.eq_or_lt with h' | h'
      · exact hb h'.symm
      · exact (ha ⟨h', h⟩).ge
    · rcases h1.eq_or_lt with h' | h'
      · exact hc h'
      · exact (ha ⟨h, h'⟩).le


private theorem integral_id_twoPoint_pos (hũ : ∀ j, ũ j ∈ Icc (0 : ℝ) 1) (hlt : M.um < M.uM)
    (h1 : 0 < ũ 1) : 0 < ∫ u, u ∂M.twoPoint ũ 0 + ∫ u, u ∂M.twoPoint ũ 1 := by
  rw [integral_twoPoint hũ 0 (fun u => u), integral_twoPoint hũ 1 (fun u => u)]
  have hn0 := M.n_pos 0
  have hn1 := M.n_pos 1
  have hum := M.um_nonneg
  have huM : 0 < M.uM := hum.trans_lt hlt
  have a1 : 0 ≤ M.n 0 * (1 - ũ 0) * M.um :=
    mul_nonneg (mul_nonneg hn0.le (sub_nonneg.2 (hũ 0).2)) hum
  have a2 : 0 ≤ M.n 0 * ũ 0 * M.uM := mul_nonneg (mul_nonneg hn0.le (hũ 0).1) huM.le
  have a3 : 0 ≤ M.n 1 * (1 - ũ 1) * M.um :=
    mul_nonneg (mul_nonneg hn1.le (sub_nonneg.2 (hũ 1).2)) hum
  have a4 : 0 < M.n 1 * ũ 1 * M.uM := mul_pos (mul_pos hn1 h1) huM
  linarith

/-- **Equilibrium forms under equal valuation in the two-type distancing game.** If both types
value interaction equally (`s 0 0 = s 1 0` and `s 0 1 = s 1 1`), `T > 0` and `u_m < u_M`, then
every Nash equilibrium of the form `twoPoint M ũ`, `ũ ∈ [0, 1]²`, is `(0, 0)`, `(ũ 0, 0)` with
`0 < ũ 0 < 1`, `(1, 0)`, `(1, ũ 1)` with `0 < ũ 1 < 1`, or `(1, 1)`; in particular `ũ 1 ≤ ũ 0`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Corollary 1 and its
proof, whose strict inequality needs `e^{-u_m F} > e^{-u_M F}`. Not stated in the cited source:
the hypotheses `T > 0` and `u_m < u_M`, which give that inequality here. -/
theorem twoPoint_forms (hT : 0 < M.T) (hlt : M.um < M.uM)
    (hs : M.s 0 0 = M.s 1 0 ∧ M.s 0 1 = M.s 1 1) (hũ : ∀ j, ũ j ∈ Icc (0 : ℝ) 1)
    (hne : M.IsNashEquilibrium (M.twoPoint ũ)) :
    (ũ 0 = 0 ∧ ũ 1 = 0) ∨ (0 < ũ 0 ∧ ũ 0 < 1 ∧ ũ 1 = 0) ∨ (ũ 0 = 1 ∧ ũ 1 = 0) ∨
      (ũ 0 = 1 ∧ 0 < ũ 1 ∧ ũ 1 < 1) ∨ (ũ 0 = 1 ∧ ũ 1 = 1) := by
  have key : ũ 0 = 1 ∨ ũ 1 = 0 := by
    by_contra h
    push Not at h
    obtain ⟨h0, h1⟩ := h
    have h0' : ũ 0 < 1 := lt_of_le_of_ne (hũ 0).2 h0
    have h1' : 0 < ũ 1 := lt_of_le_of_ne (hũ 1).1 (Ne.symm h1)
    have hc := (isNashEquilibrium_twoPoint_iff hũ).1 hne
    have g0 : 0 ≤ M.costDiff ũ 0 := by
      rcases (hũ 0).1.eq_or_lt with e | e
      · exact (hc 0).2.1 e.symm
      · exact ((hc 0).1 ⟨e, h0'⟩).ge
    have g1 : M.costDiff ũ 1 ≤ 0 := by
      rcases (hũ 1).2.eq_or_lt with e | e
      · exact (hc 1).2.2 e
      · exact ((hc 1).1 ⟨h1', e⟩).le
    have hF : 0 < M.infectionPressure (M.twoPoint ũ) :=
      M.infectionPressure_pos (isActionDistribution_twoPoint hũ) hT
        (integral_id_twoPoint_pos hũ hlt h1')
    have hE : Real.exp (-(M.uM * M.infectionPressure (M.twoPoint ũ))) <
        Real.exp (-(M.um * M.infectionPressure (M.twoPoint ũ))) :=
      Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_right hlt hF))
    have hdiff : M.costDiff ũ 1 - M.costDiff ũ 0 = (M.G 1 - M.G 0) * (1 - M.I₀) *
        (Real.exp (-(M.um * M.infectionPressure (M.twoPoint ũ))) -
          Real.exp (-(M.uM * M.infectionPressure (M.twoPoint ũ)))) := by
      simp only [costDiff, hs.1, hs.2]
      ring
    have hpos : 0 < (M.G 1 - M.G 0) * (1 - M.I₀) *
        (Real.exp (-(M.um * M.infectionPressure (M.twoPoint ũ))) -
          Real.exp (-(M.uM * M.infectionPressure (M.twoPoint ũ)))) :=
      mul_pos (mul_pos (sub_pos.2 M.G_lt) (by linarith [M.I₀_lt_one])) (sub_pos.2 hE)
    linarith
  have h00 := (hũ 0).1
  have h01 := (hũ 0).2
  have h10 := (hũ 1).1
  have h11 := (hũ 1).2
  rcases key with h | h
  · rcases h10.eq_or_lt with e | e
    · exact Or.inr (Or.inr (Or.inl ⟨h, e.symm⟩))
    · rcases h11.eq_or_lt with e' | e'
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, e'⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, e, e'⟩)))
  · rcases h00.eq_or_lt with e | e
    · exact Or.inl ⟨e.symm, h⟩
    · rcases h01.eq_or_lt with e' | e'
      · exact Or.inr (Or.inr (Or.inl ⟨e', h⟩))
      · exact Or.inr (Or.inl ⟨e, e', h⟩)

/-- **Doing nothing is an equilibrium when `u_m = 0` in the two-type distancing game.** If
`u_m = 0`, the profile in which every agent plays `u_m` (`ũ = (0, 0)`) is a Nash equilibrium.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Corollary 2. -/
theorem isNashEquilibrium_twoPoint_zero (hum : M.um = 0) :
    M.IsNashEquilibrium (M.twoPoint 0) := by
  have hũ : ∀ j, (0 : Fin 2 → ℝ) j ∈ Icc (0 : ℝ) 1 := fun j => by simp
  have hF : M.infectionPressure (M.twoPoint 0) = 0 := by
    have hfree : ∀ t, freeInfected (M.twoPoint 0) (M.solution (M.twoPoint 0)).2 t = 0 := by
      intro t
      simp only [freeInfected, integral_twoPoint hũ, hum]
      simp
    simp [infectionPressure, hfree]
  rw [isNashEquilibrium_twoPoint_iff hũ]
  intro j
  refine ⟨fun h => absurd h.1 (by simp), fun _ => ?_, fun h => absurd h (by simp)⟩
  simp [costDiff, hF, hum]
end TwoPoint

section General

variable {μ : Fin 2 → Measure ℝ}

-- When `T > 0`, almost every agent of a Nash equilibrium plays `u_m` or `u_M`.
private theorem ae_endpoint_of_isNashEquilibrium (hT : 0 < M.T) (hμ : M.IsActionDistribution μ)
    (hne : M.IsNashEquilibrium μ) (j : Fin 2) : ∀ᵐ u ∂μ j, u = M.um ∨ u = M.uM := by
  rcases (M.infectionPressure_nonneg hμ).eq_or_lt with hF | hF
  · have hm : ¬ 0 < ∫ u, u ∂μ 0 + ∫ u, u ∂μ 1 := fun h =>
      (M.infectionPressure_pos hμ hT h).ne' hF.symm
    have h0 := hμ.integral_id_nonneg 0
    have h1 := hμ.integral_id_nonneg 1
    have hj : ∫ u, u ∂μ j = 0 := by
      fin_cases j
      · simp only [Fin.zero_eta]; linarith
      · simp only [Fin.mk_one]; linarith
    have hfin := hμ.isFiniteMeasure j
    have hint : Integrable (fun u : ℝ => u) (μ j) :=
      integrable_of_continuousOn (hμ j).2 continuousOn_id measurable_id
    have hz : (fun u : ℝ => u) =ᵐ[μ j] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_nonneg (hμ j).2) hint).1 hj
    have hne0 : μ j ≠ 0 := by
      intro h
      have h2 := (hμ j).1
      rw [h, FunLike.coe_zero, Pi.zero_apply, eq_comm, ENNReal.ofReal_eq_zero] at h2
      linarith [M.n_pos j]
    have : (ae (μ j)).NeBot := ae_neBot.2 hne0
    obtain ⟨u₀, hu₀, hu₀'⟩ := (hz.and (ae_mem_Icc (hμ j).2)).exists
    simp only [Pi.zero_apply] at hu₀
    have hum : M.um = 0 := le_antisymm (hu₀ ▸ hu₀'.1) M.um_nonneg
    filter_upwards [hz] with u hu
    simp only [Pi.zero_apply] at hu
    exact Or.inl (hu.trans hum.symm)
  · filter_upwards [hne j, ae_mem_Icc (hμ j).2] with u hu hmem
    by_contra h
    push Not at h
    have hIoo : u ∈ Ioo M.um M.uM :=
      ⟨lt_of_le_of_ne hmem.1 (Ne.symm h.1), lt_of_le_of_ne hmem.2 h.2⟩
    have h3 := (M.bestResponse_endpoints μ j).2 hF u hIoo
    have h4 : M.cost μ j u ≤ min (M.cost μ j M.um) (M.cost μ j M.uM) :=
      le_min (hu M.um um_mem) (hu M.uM uM_mem)
    linarith

-- An action distribution carried by `{u_m, u_M}` is a two-point profile.
private theorem eq_twoPoint_of_ae (hlt : M.um < M.uM) (hμ : M.IsActionDistribution μ)
    (hae : ∀ j, ∀ᵐ u ∂μ j, u = M.um ∨ u = M.uM) :
    ∃ ũ : Fin 2 → ℝ, (∀ j, ũ j ∈ Icc (0 : ℝ) 1) ∧ μ = M.twoPoint ũ := by
  have key : ∀ j, ∃ x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧
      μ j = ENNReal.ofReal (M.n j * (1 - x)) • Measure.dirac M.um +
        ENNReal.ofReal (M.n j * x) • Measure.dirac M.uM := by
    intro j
    have hn := M.n_pos j
    set a := μ j {M.um}
    set b := μ j {M.uM}
    have hdisj : Disjoint ({M.um} : Set ℝ) {M.uM} := by
      simpa using hlt.ne
    have hnull : μ j ({M.um} ∪ {M.uM})ᶜ = 0 := by
      have := hae j
      rw [ae_iff] at this
      convert this using 2
      ext u
      simp [and_comm]
    have hsum : a + b = ENNReal.ofReal (M.n j) := by
      rw [← measure_union hdisj (measurableSet_singleton _), ← (hμ j).1,
        ← measure_add_measure_compl ((measurableSet_singleton M.um).union
          (measurableSet_singleton M.uM)), hnull, add_zero]
    have hb : b ≤ ENNReal.ofReal (M.n j) := hsum ▸ le_add_self
    have hbtop : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
    have hatop : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsum ▸ le_self_add)
    have hbr : b.toReal ≤ M.n j := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      rwa [ENNReal.toReal_ofReal hn.le] at this
    have har : a.toReal = M.n j - b.toReal := by
      have := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add hatop hbtop, ENNReal.toReal_ofReal hn.le] at this
      linarith
    refine ⟨b.toReal / M.n j, ⟨div_nonneg ENNReal.toReal_nonneg hn.le,
      (div_le_one hn).2 hbr⟩, ?_⟩
    have e1 : ENNReal.ofReal (M.n j * (1 - b.toReal / M.n j)) = a := by
      rw [show M.n j * (1 - b.toReal / M.n j) = a.toReal by rw [har]; field_simp,
        ENNReal.ofReal_toReal hatop]
    have e2 : ENNReal.ofReal (M.n j * (b.toReal / M.n j)) = b := by
      rw [show M.n j * (b.toReal / M.n j) = b.toReal by field_simp,
        ENNReal.ofReal_toReal hbtop]
    rw [e1, e2]
    ext s hs
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    rw [← measure_inter_conull (t := {M.um} ∪ {M.uM}) hnull, inter_union_distrib_left,
      measure_union (hdisj.mono inter_subset_right inter_subset_right)
        (hs.inter (measurableSet_singleton _))]
    by_cases h1 : M.um ∈ s <;> by_cases h2 : M.uM ∈ s <;>
      simp [h1, h2, inter_singleton_eq_empty.2, a, b]
  choose ũ hũ hμeq using key
  exact ⟨ũ, hũ, funext hμeq⟩

/-- **Nash equilibria are two-point profiles in the two-type distancing game.** If `T > 0`, every
action distribution `μ` that is a Nash equilibrium is a profile `twoPoint M ũ` with `ũ ∈ [0, 1]²`:
almost every agent plays `u_m` or `u_M`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2 (from the
concavity of the cost, the possible minimizers are `u_m` and `u_M`, so equilibria are sought among
distributions carried by `{u_m, u_M}`). Not stated in the cited source: the hypothesis `T > 0`,
without which the statement fails (if `T = 0`, every cost is constant in `u` when there are no
interaction benefits, and every action distribution is a Nash equilibrium). -/
theorem eq_twoPoint_of_isNashEquilibrium (hT : 0 < M.T) (hμ : M.IsActionDistribution μ)
    (hne : M.IsNashEquilibrium μ) :
    ∃ ũ : Fin 2 → ℝ, (∀ j, ũ j ∈ Icc (0 : ℝ) 1) ∧ μ = M.twoPoint ũ := by
  rcases M.um_le_uM.lt_or_eq with hlt | heq
  · exact M.eq_twoPoint_of_ae hlt hμ (M.ae_endpoint_of_isNashEquilibrium hT hμ hne)
  · -- if `u_m = u_M`, every action distribution is the point mass of mass `n j` at `u_m`
    refine ⟨0, fun j => by simp, funext fun j => ?_⟩
    have := hμ.isFiniteMeasure j
    have hc : μ j {M.um}ᶜ = 0 := by
      have h := (hμ j).2
      rwa [← heq, Icc_self] at h
    have hae : ∀ᵐ u ∂μ j, u ∈ ({M.um} : Set ℝ) := mem_ae_iff.2 hc
    have hmass : μ j {M.um} = ENNReal.ofReal (M.n j) := by
      rw [← (hμ j).1, ← measure_add_measure_compl (measurableSet_singleton M.um), hc, add_zero]
    rw [← Measure.restrict_eq_self_of_ae_mem hae, Measure.restrict_singleton, hmass, twoPoint]
    simp

end General


end Model

end Domains.Biology.Epidemiology.EquityConstrainedDistancing
