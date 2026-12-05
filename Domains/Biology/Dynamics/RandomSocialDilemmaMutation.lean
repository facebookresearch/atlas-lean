/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import MathlibExt.Analysis.SpecialFunctions.Integrals.AffineReciprocal
import MathlibExt.MeasureTheory.Measure.Lebesgue.AreaBySections

/-!
# Three equilibria of random replicator–mutator social dilemmas

In the replicator–mutator social dilemma (`ReplicatorMutatorSocialDilemma`) with temptation `T`,
sucker's payoff `S` and the mutation matrix of a real `q`, the equilibria are the roots in `[0, 1]`
of the cubic `(T + S - 1) x³ + (1 - T - 2 S + q (S - 1 - T)) x² + (S + q (T - S)) x`, and
`numEquilibria T S q` counts them, with infinitely many counted as `0`. A random social dilemma
draws `(T, S)` uniformly from the rectangle of its game (`payoffRectangle`): `[1, 2] × [-1, 0]` for
the Prisoner's Dilemma (PD), `[1, 2] × [0, 1]` for the Snow-Drift game (SD), `[0, 1] × [-1, 0]` for
the Stag Hunt (SH) and `[0, 1] × [0, 1]` for the Harmony game (H); `probEquilibria G q k` is the
probability of exactly `k` equilibria.

For `q > 0`, three equilibria means `c < 0`, `X < 0` and `X² + 4 q c > 0`, where
`c = S + q (T - S)` and `X = (1 - q) (T - 1) + q S` (`numEquilibria_eq`). In the coordinates `X`
and `Y = c - q = q (T - 1) + (1 - q) S`, a linear change of variables with Jacobian `1 - 2 q`, this
says that `(X, Y)` lies between the parabola `Y = -X² / (4 q) - q` and the line `Y = -q`, with
`X < 0`; on the payoff squares, where `X ≥ -1`, this is the region `D` up to one point. The SH
square maps onto the quadrilateral `D₁`, and the PD square onto a parallelogram whose part in
`X ≤ 0` is the triangle `D₂`, so `p₃^SH = Area(D ∩ D₁) / (1 - 2 q)` and
`p₃^PD = Area(D ∩ D₂) / (1 - 2 q)`. The areas are integrals of piecewise quadratic functions whose
breakpoints are where the parabola crosses the sides of the polygons; their closed forms change at
`q = 4 / 9` and, for PD, at `q = (3 - √5) / 2`.

## Main definitions

* `probEquilibria G q k`: the probability of exactly `k` equilibria in the random social dilemma
  `G`, for a real `q`.
* `threeEquilibriaRegion q`, `stagHuntQuadrilateral q`, `prisonersDilemmaTriangle q`: the regions
  `D`, `D₁` and `D₂` of the `(X, Y)` plane.

## Main results

* `probEquilibria_randomSocialDilemma`: the probabilities of two equilibria for `0 < q ≤ 1 / 2` in
  the four games, the equilibria without mutation, the probabilities of three equilibria in the
  Stag Hunt and the Prisoner's Dilemma for `0 < q < 1 / 2` as areas and in closed form, the bound
  `p₃^PD ≤ q / (2 (1 - q))`, and `p₁ = 1 - p₂ - p₃`.

## Implementation notes

The probability of a payoff event is the area of its image under the change of variables divided
by `1 - 2 q` (`Measure.addHaar_image_linearMap`). Each area is the integral over `[-1, 0]` of the
length of the vertical section, `max (g x - f x) 0`
(`MeasureTheory.volume_eq_ofReal_intervalIntegral_of_sections`), which splits into the integral for
a polygon minus that for its part below the parabola. On each piece the integrand is a quadratic,
and the closed forms with `√q` and `√(1 - 2 q)` follow by `linear_combination` from `(√q)² = q`
and `(√(1 - 2 q))² = 1 - 2 q`. Two equilibria for `0 < q ≤ 1 / 2` means, up to a null set,
`S + q (T - S) > 0`.

## References

* M. H. Duong and T. A. Han, "Statistics of the number of equilibria in random social dilemma
  evolutionary games with mutation", *The European Physical Journal B* 94 (2021), 171,
  https://doi.org/10.1140/epjb/s10051-021-00181-0, Theorems 1–4, Propositions 1 and 2 and
  Lemma 2; preprint arXiv:2107.06025v1, where these are Theorems 1.1, 1.2, 2.3 and 2.6,
  Propositions 2.2 and 2.4 and Lemma 2.5.
* M. H. Duong and T. A. Han, "On equilibrium properties of the replicator–mutator equation in
  deterministic and random games", *Dynamic Games and Applications* 10 (2020), 641–663,
  https://doi.org/10.1007/s13235-019-00338-8; preprint arXiv:1904.09805v2, §3.1 (the
  probabilities of two equilibria).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.RandomSocialDilemmaMutation

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma

noncomputable section

-- The payoff rectangle of each random social dilemma: `[1, 2] × [-1, 0]` for the Prisoner's
-- Dilemma, `[1, 2] × [0, 1]` for the Snow-Drift game, `[0, 1] × [-1, 0]` for the Stag Hunt and
-- `[0, 1] × [0, 1]` for the Harmony game, as sets of pairs `(T, S)`.
def payoffRectangle : SocialDilemma → Set (ℝ × ℝ)
  | .prisonersDilemma => Icc 1 2 ×ˢ Icc (-1) 0
  | .snowDrift => Icc 1 2 ×ˢ Icc 0 1
  | .stagHunt => Icc 0 1 ×ˢ Icc (-1) 0
  | .harmony => Icc 0 1 ×ˢ Icc 0 1

/-- **Probability of `k` equilibria in a random replicator–mutator social dilemma.** For one of the
four games `G`, a real `q` and `k : ℕ`, the probability, under the uniform law on the payoff
rectangle of `G` (`payoffRectangle G`: `[1, 2] × [-1, 0]` for the Prisoner's Dilemma,
`[1, 2] × [0, 1]` for the Snow-Drift game, `[0, 1] × [-1, 0]` for the Stag Hunt and
`[0, 1] × [0, 1]` for the Harmony game), of the set of payoffs `(T, S)` for which the
replicator–mutator social dilemma with temptation `T`, sucker's payoff `S` and the matrix
`mutation q` has exactly `k` equilibria (`numEquilibria T S q = k`, with infinitely many
equilibria counted as `0`). The uniform law is Lebesgue measure restricted to the rectangle and
divided by its area, `volume[|payoffRectangle G]`.

Duong and Han's version: `T` and `S` independent and uniform on the intervals of each game
(`T ∼ U(1, 2)` and `S ∼ U(-1, 0)` for the Prisoner's Dilemma, and so on), for a mutation probability
`q` with `0 < q ≤ 1/2` in their results.

Source: M. H. Duong and T. A. Han, "Statistics of the number of equilibria in random social
dilemma evolutionary games with mutation", *Eur. Phys. J. B* 94 (2021), 171, §1.2 (random social
dilemmas, with `T` and `S` uniform on the intervals of each game, and the probabilities of one,
two and three equilibria); M. H. Duong and T. A. Han, "On equilibrium properties of the
replicator–mutator equation in deterministic and random games", *Dyn. Games Appl.* 10 (2020),
641–663, §3.1 of the preprint arXiv:1904.09805v2 (the same probabilities, introduced there). -/
def probEquilibria (G : SocialDilemma) (q : ℝ) (k : ℕ) : ℝ :=
  (volume[|payoffRectangle G]).real {p : ℝ × ℝ | numEquilibria p.1 p.2 q = k}

-- The region `D` of the payoff plane where the dynamics with mutation probability `q` has three
-- equilibria, bounded by `-1 < x < 0` and `-x² / (4 q) - q < y < -q`.
def threeEquilibriaRegion (q : ℝ) : Set (ℝ × ℝ) :=
  {p | -1 < p.1 ∧ p.1 < 0 ∧ -p.1 ^ 2 / (4 * q) - q < p.2 ∧ p.2 < -q}

-- The closed quadrilateral `D₁` with vertices `(-1, -1)`, `(-(1 - q), -q)`, `(0, 0)` and
-- `(-q, -(1 - q))`: the convex hull of the four points.
def stagHuntQuadrilateral (q : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(-1, -1), (-(1 - q), -q), (0, 0), (-q, -(1 - q))}

-- The closed triangle `D₂` with vertices `(-q, -(1 - q))`, `(0, -(1 - 2 q) / (1 - q))` and
-- `(0, 0)`: the convex hull of the three points.
def prisonersDilemmaTriangle (q : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(-q, -(1 - q)), (0, -(1 - 2 * q) / (1 - q)), (0, 0)}

-- The linear change of payoff coordinates `(T - 1, S) ↦ (X, Y)`.
private def payoffMap (q : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  ((1 - q) • LinearMap.fst ℝ ℝ ℝ + q • LinearMap.snd ℝ ℝ ℝ).prod
    (q • LinearMap.fst ℝ ℝ ℝ + (1 - q) • LinearMap.snd ℝ ℝ ℝ)

private theorem payoffMap_apply (q : ℝ) (p : ℝ × ℝ) :
    payoffMap q p = ((1 - q) * p.1 + q * p.2, q * p.1 + (1 - q) * p.2) := by
  simp [payoffMap]

private theorem det_payoffMap (q : ℝ) : LinearMap.det (payoffMap q) = 1 - 2 * q := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, payoffMap]
  ring

private theorem mem_image_payoffMap {q : ℝ} (hq : q < 1 / 2) (K : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    p ∈ payoffMap q '' K ↔
      (((1 - q) * p.1 - q * p.2) / (1 - 2 * q), ((1 - q) * p.2 - q * p.1) / (1 - 2 * q)) ∈ K := by
  have h : (1 - q * 2) ≠ 0 := by linarith
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [payoffMap_apply]
    convert hk using 2 <;> field_simp <;> ring
  · intro hk
    refine ⟨_, hk, ?_⟩
    rw [payoffMap_apply]
    ext <;> simp only <;> field_simp <;> ring

private theorem convexHull_pair_eq_Icc : convexHull ℝ ({-1, 0} : Set ℝ) = Icc (-1) 0 := by
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]

private theorem stagHuntQuadrilateral_eq (q : ℝ) :
    stagHuntQuadrilateral q = payoffMap q '' (Icc (-1) 0 ×ˢ Icc (-1) 0) := by
  rw [← convexHull_pair_eq_Icc, ← convexHull_prod, LinearMap.image_convexHull,
    stagHuntQuadrilateral]
  congr 1
  have e1 : payoffMap q (-1, -1) = (-1, -1) := by rw [payoffMap_apply]; ext <;> simp <;> ring
  have e2 : payoffMap q (-1, 0) = (-(1 - q), -q) := by rw [payoffMap_apply]; ext <;> simp
  have e3 : payoffMap q (0, -1) = (-q, -(1 - q)) := by rw [payoffMap_apply]; ext <;> simp
  have e4 : payoffMap q (0, 0) = (0, 0) := by rw [payoffMap_apply]; ext <;> simp
  simp only [Set.insert_prod, Set.singleton_prod, Set.image_insert_eq, Set.image_singleton, e1,
    e2, e3, e4, Set.insert_union, Set.singleton_union]
  ext p
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-! ### The sides of the polygons and the parabola

As functions of the first coordinate `x`: the lower boundary `y = -x² / (4 q) - q` of `D` and the
lines through the vertices `A = (-1, -1)`, `B = (-(1 - q), -q)`, `C = (-q, -(1 - q))` and
`O = (0, 0)` of `D₁`. The line `AC` also carries the side `MN` of `D₂`, and `CO` its side `MO`.
-/

private def parabola (q x : ℝ) : ℝ := -x ^ 2 / (4 * q) - q
private def lineAC (q x : ℝ) : ℝ := (q * x - (1 - 2 * q)) / (1 - q)
private def lineCO (q x : ℝ) : ℝ := (1 - q) * x / q
private def lineAB (q x : ℝ) : ℝ := ((1 - q) * x + (1 - 2 * q)) / q
private def lineBO (q x : ℝ) : ℝ := q * x / (1 - q)

private theorem continuous_parabola (q : ℝ) : Continuous (parabola q) := by
  unfold parabola; fun_prop
private theorem continuous_lineAC (q : ℝ) : Continuous (lineAC q) := by unfold lineAC; fun_prop
private theorem continuous_lineCO (q : ℝ) : Continuous (lineCO q) := by unfold lineCO; fun_prop
private theorem continuous_lineAB (q : ℝ) : Continuous (lineAB q) := by unfold lineAB; fun_prop
private theorem continuous_lineBO (q : ℝ) : Continuous (lineBO q) := by unfold lineBO; fun_prop

section Sides

variable {q : ℝ} (hq : 0 < q) (hq1 : q < 1 / 2) (x : ℝ)
include hq hq1

private theorem lineCO_sub_lineAC :
    lineCO q x - lineAC q x = (1 - 2 * q) * (x + q) / (q * (1 - q)) := by
  have : 1 - q ≠ 0 := by linarith
  unfold lineCO lineAC; field_simp; ring

private theorem lineAB_sub_lineBO :
    lineAB q x - lineBO q x = (1 - 2 * q) * (x + (1 - q)) / (q * (1 - q)) := by
  have : 1 - q ≠ 0 := by linarith
  unfold lineAB lineBO; field_simp; ring

private theorem lineAB_sub_lineAC :
    lineAB q x - lineAC q x = (1 - 2 * q) * (x + 1) / (q * (1 - q)) := by
  have : 1 - q ≠ 0 := by linarith
  unfold lineAB lineAC; field_simp; ring

omit hq1 in
private theorem lineAB_add : lineAB q x + q = (1 - q) * (x + (1 - q)) / q := by
  unfold lineAB; field_simp; ring

private theorem lineBO_add : lineBO q x + q = q * (x + (1 - q)) / (1 - q) := by
  have : 1 - q ≠ 0 := by linarith
  unfold lineBO; field_simp

private theorem neg_sub_lineCO : -q - lineCO q x = (1 - q) * (-q ^ 2 / (1 - q) - x) / q := by
  have : 1 - q ≠ 0 := by linarith
  unfold lineCO; field_simp

private theorem neg_sub_lineAC : -q - lineAC q x = q * ((q ^ 2 - 3 * q + 1) / q - x) / (1 - q) := by
  have : 1 - q ≠ 0 := by linarith
  unfold lineAC; field_simp; ring

omit hq1 in
private theorem parabola_sub_lineAB :
    parabola q x - lineAB q x = -(x + 2 * (1 - q)) ^ 2 / (4 * q) := by
  unfold parabola lineAB; field_simp; ring

omit hq hq1 in
private theorem parabola_add : parabola q x + q = -x ^ 2 / (4 * q) := by
  unfold parabola; ring

private theorem parabola_sub_lineBO : parabola q x - lineBO q x =
    -((x + 2 * q ^ 2 / (1 - q)) ^ 2 + 4 * q ^ 2 * (1 - 2 * q) / (1 - q) ^ 2) / (4 * q) := by
  have : 1 - q ≠ 0 := by linarith
  unfold parabola lineBO; field_simp; ring

omit hq1 in
private theorem parabola_le_neg : parabola q x ≤ -q := by
  have := parabola_add (q := q) x
  have h : -x ^ 2 / (4 * q) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  linarith

omit hq1 in
private theorem parabola_le_lineAB : parabola q x ≤ lineAB q x := by
  have := parabola_sub_lineAB hq x
  have h : -(x + 2 * (1 - q)) ^ 2 / (4 * q) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x + 2 * (1 - q))]) (by linarith)
  linarith

private theorem parabola_le_lineBO : parabola q x ≤ lineBO q x := by
  have := parabola_sub_lineBO hq hq1 x
  have h1 : 0 < 1 - q := by linarith
  have h : 0 ≤ (x + 2 * q ^ 2 / (1 - q)) ^ 2 + 4 * q ^ 2 * (1 - 2 * q) / (1 - q) ^ 2 := by
    have : 0 ≤ 4 * q ^ 2 * (1 - 2 * q) / (1 - q) ^ 2 := by
      apply div_nonneg _ (by positivity); nlinarith
    positivity
  have h' : -((x + 2 * q ^ 2 / (1 - q)) ^ 2 + 4 * q ^ 2 * (1 - 2 * q) / (1 - q) ^ 2) / (4 * q)
      ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

end Sides

/-! ### Integrals of piecewise quadratic functions -/

-- The integral of a function that agrees with a quadratic on the interval (`integral_quadratic`).
private theorem integral_eq_quadratic {φ : ℝ → ℝ} {a b α β γ : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, φ x = α * x ^ 2 + β * x + γ) :
    ∫ x in a..b, φ x = α * (b ^ 3 - a ^ 3) / 3 + β * (b ^ 2 - a ^ 2) / 2 + γ * (b - a) := by
  rw [intervalIntegral.integral_congr (g := fun x => γ + β * x + α * x ^ 2)
    (fun x hx => by rw [h x (by rwa [uIcc_of_le hab] at hx)]; ring), integral_quadratic γ β α a b]
  dsimp only
  ring

private theorem integral_eq_zero_of_eqOn {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, φ x = 0) : ∫ x in a..b, φ x = 0 := by
  rw [integral_eq_quadratic (α := 0) (β := 0) (γ := 0) hab (fun x hx => by rw [h x hx]; ring)]
  ring

/-! ### The Stag Hunt quadrilateral below the line `y = -q` -/

-- The upper and lower boundaries of `D₁ ∩ {y < -q}` over `[-1, 0]`.
private def upperSH (q x : ℝ) : ℝ := min (min (-q) (lineAB q x)) (lineBO q x)
private def lowerSH (q x : ℝ) : ℝ := max (lineCO q x) (lineAC q x)

private theorem continuous_upperSH (q : ℝ) : Continuous (upperSH q) := by
  unfold upperSH; exact ((continuous_const.min (continuous_lineAB q)).min (continuous_lineBO q))

private theorem continuous_lowerSH (q : ℝ) : Continuous (lowerSH q) := by
  unfold lowerSH; exact (continuous_lineCO q).max (continuous_lineAC q)

private theorem integral_polygonSH {q : ℝ} (hq : 0 < q) (hq1 : q < 1 / 2) :
    ∫ x in (-1 : ℝ)..0, max (upperSH q x - lowerSH q x) 0 =
      (1 - 2 * q) * (2 - 3 * q) / (2 * (1 - q)) := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - 2 * q := by linarith
  have hqq : 0 < q * (1 - q) := by positivity
  set xI := -q ^ 2 / (1 - q) with hxI
  have hxI0 : xI ≤ 0 := by rw [hxI]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) h1.le
  have hxIq : -q ≤ xI := by
    rw [hxI, le_div_iff₀ h1]; nlinarith
  have hc : Continuous fun x => max (upperSH q x - lowerSH q x) 0 :=
    ((continuous_upperSH q).sub (continuous_lowerSH q)).max continuous_const
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => max (upperSH q x - lowerSH q x) 0) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have p1 : ∫ x in (-1 : ℝ)..(-(1 - q)), max (upperSH q x - lowerSH q x) 0 =
      0 * ((-(1 - q)) ^ 3 - (-1) ^ 3) / 3 +
        (1 - 2 * q) / (q * (1 - q)) * ((-(1 - q)) ^ 2 - (-1) ^ 2) / 2 +
          (1 - 2 * q) / (q * (1 - q)) * (-(1 - q) - (-1)) := by
    refine integral_eq_quadratic (by linarith) (fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := hx
    have e1 := lineAB_add hq x
    have e2 := lineAB_sub_lineBO hq hq1 x
    have e3 := lineCO_sub_lineAC hq hq1 x
    have e4 := lineAB_sub_lineAC hq hq1 x
    have i1 : (1 - q) * (x + (1 - q)) / q ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)) hq.le
    have i2 : (1 - 2 * q) * (x + (1 - q)) / (q * (1 - q)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)) hqq.le
    have i3 : (1 - 2 * q) * (x + q) / (q * (1 - q)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)) hqq.le
    have i4 : 0 ≤ (1 - 2 * q) * (x + 1) / (q * (1 - q)) :=
      div_nonneg (mul_nonneg h2.le (by linarith)) hqq.le
    have hG : upperSH q x = lineAB q x := by
      unfold upperSH
      rw [min_eq_right (by linarith : lineAB q x ≤ -q),
        min_eq_left (by linarith : lineAB q x ≤ lineBO q x)]
    have hF : lowerSH q x = lineAC q x := max_eq_right (by linarith : lineCO q x ≤ lineAC q x)
    rw [hG, hF, max_eq_left (by linarith : 0 ≤ lineAB q x - lineAC q x), e4]
    field_simp
    ring
  have p2 : ∫ x in (-(1 - q) : ℝ)..(-q), max (upperSH q x - lowerSH q x) 0 =
      0 * ((-q) ^ 3 - (-(1 - q)) ^ 3) / 3 + (-q / (1 - q)) * ((-q) ^ 2 - (-(1 - q)) ^ 2) / 2 +
        (q ^ 2 - 3 * q + 1) / (1 - q) * (-q - (-(1 - q))) := by
    refine integral_eq_quadratic (by linarith) (fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := hx
    have e1 := lineAB_add hq x
    have e2 := lineBO_add hq hq1 x
    have e3 := lineCO_sub_lineAC hq hq1 x
    have e5 := neg_sub_lineAC hq hq1 x
    have i1 : 0 ≤ (1 - q) * (x + (1 - q)) / q :=
      div_nonneg (mul_nonneg h1.le (by linarith)) hq.le
    have i2 : 0 ≤ q * (x + (1 - q)) / (1 - q) :=
      div_nonneg (mul_nonneg hq.le (by linarith)) h1.le
    have i3 : (1 - 2 * q) * (x + q) / (q * (1 - q)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)) hqq.le
    have i5 : 0 ≤ q * ((q ^ 2 - 3 * q + 1) / q - x) / (1 - q) := by
      apply div_nonneg (mul_nonneg hq.le _) h1.le
      rw [sub_nonneg, le_div_iff₀ hq]; nlinarith
    have hG : upperSH q x = -q := by
      unfold upperSH
      rw [min_eq_left (by linarith : -q ≤ lineAB q x), min_eq_left (by linarith : -q ≤ lineBO q x)]
    have hF : lowerSH q x = lineAC q x := max_eq_right (by linarith : lineCO q x ≤ lineAC q x)
    rw [hG, hF, max_eq_left (by linarith : 0 ≤ -q - lineAC q x), e5]
    field_simp
    ring
  have p3 : ∫ x in (-q : ℝ)..xI, max (upperSH q x - lowerSH q x) 0 =
      0 * (xI ^ 3 - (-q) ^ 3) / 3 + (-(1 - q) / q) * (xI ^ 2 - (-q) ^ 2) / 2 +
        (-q) * (xI - (-q)) := by
    refine integral_eq_quadratic hxIq (fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := hx
    have e1 := lineAB_add hq x
    have e2 := lineBO_add hq hq1 x
    have e3 := lineCO_sub_lineAC hq hq1 x
    have e6 := neg_sub_lineCO hq hq1 x
    have i1 : 0 ≤ (1 - q) * (x + (1 - q)) / q :=
      div_nonneg (mul_nonneg h1.le (by linarith)) hq.le
    have i2 : 0 ≤ q * (x + (1 - q)) / (1 - q) :=
      div_nonneg (mul_nonneg hq.le (by linarith)) h1.le
    have i3 : 0 ≤ (1 - 2 * q) * (x + q) / (q * (1 - q)) :=
      div_nonneg (mul_nonneg h2.le (by linarith)) hqq.le
    have i6 : 0 ≤ (1 - q) * (-q ^ 2 / (1 - q) - x) / q :=
      div_nonneg (mul_nonneg h1.le (by linarith)) hq.le
    have hG : upperSH q x = -q := by
      unfold upperSH
      rw [min_eq_left (by linarith : -q ≤ lineAB q x), min_eq_left (by linarith : -q ≤ lineBO q x)]
    have hF : lowerSH q x = lineCO q x := max_eq_left (by linarith : lineAC q x ≤ lineCO q x)
    rw [hG, hF, max_eq_left (by linarith : 0 ≤ -q - lineCO q x)]
    unfold lineCO
    field_simp
    ring
  have p4 : ∫ x in xI..(0 : ℝ), max (upperSH q x - lowerSH q x) 0 = 0 := by
    refine integral_eq_zero_of_eqOn hxI0 (fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := hx
    have e1 := lineAB_add hq x
    have e2 := lineBO_add hq hq1 x
    have e3 := lineCO_sub_lineAC hq hq1 x
    have e6 := neg_sub_lineCO hq hq1 x
    have i1 : 0 ≤ (1 - q) * (x + (1 - q)) / q :=
      div_nonneg (mul_nonneg h1.le (by linarith)) hq.le
    have i2 : 0 ≤ q * (x + (1 - q)) / (1 - q) :=
      div_nonneg (mul_nonneg hq.le (by linarith)) h1.le
    have i3 : 0 ≤ (1 - 2 * q) * (x + q) / (q * (1 - q)) :=
      div_nonneg (mul_nonneg h2.le (by linarith)) hqq.le
    have i6 : (1 - q) * (-q ^ 2 / (1 - q) - x) / q ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)) hq.le
    have hG : upperSH q x = -q := by
      unfold upperSH
      rw [min_eq_left (by linarith : -q ≤ lineAB q x), min_eq_left (by linarith : -q ≤ lineBO q x)]
    have hF : lowerSH q x = lineCO q x := max_eq_left (by linarith : lineAC q x ≤ lineCO q x)
    rw [hG, hF, max_eq_right (by linarith : -q - lineCO q x ≤ 0)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-(1 - q))) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(1 - q)) (-q)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-q) xI) (hi _ 0), p1, p2, p3, p4, hxI]
  field_simp
  ring

/-! ### Where the parabola crosses the sides

The roots `s = √q` and `r = √(1 - 2 q)` enter as variables with `s ^ 2 = q` and `r ^ 2 = 1 - 2 q`.
-/

section Crossings

variable {q s r : ℝ} (hq : 0 < q) (hq1 : q < 1 / 2) (hs : 0 < s) (hsq : s ^ 2 = q)
  (hr : 0 < r) (hrq : r ^ 2 = 1 - 2 * q)

-- Where the parabola meets the line `AC`.
private def xOne (q s : ℝ) : ℝ := (-2 * q ^ 2 - 2 * s * (1 - 2 * q)) / (1 - q)
private def xTwo (q s : ℝ) : ℝ := (-2 * q ^ 2 + 2 * s * (1 - 2 * q)) / (1 - q)
-- Where the parabola meets the line `CO`.
private def xF (q r : ℝ) : ℝ := 2 * (q - 1 + r)
private def xF' (q r : ℝ) : ℝ := 2 * (q - 1 - r)

include hq hq1 hs hsq in
private theorem parabola_sub_lineAC_eq (x : ℝ) :
    parabola q x - lineAC q x = -((x - xOne q s) * (x - xTwo q s)) / (4 * q) := by
  subst hsq
  have h1 : 1 - s ^ 2 ≠ 0 := by nlinarith
  unfold parabola lineAC xOne xTwo
  field_simp
  ring

include hq hrq in
private theorem parabola_sub_lineCO_eq (x : ℝ) :
    parabola q x - lineCO q x = -((x - xF q r) * (x - xF' q r)) / (4 * q) := by
  unfold parabola lineCO xF xF'
  field_simp
  linear_combination (-4) * hrq

include hq hq1 hsq in
private theorem neg_one_le_xOne : -1 ≤ xOne q s := by
  subst hsq
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  unfold xOne
  rw [le_div_iff₀ h1]
  nlinarith [sq_nonneg (s - 1),
    mul_nonneg (sq_nonneg (s - 1)) (by nlinarith : (0:ℝ) ≤ 1 - 2 * s ^ 2)]

include hq hq1 hs hsq in
private theorem xOne_le_neg : xOne q s ≤ -q := by
  subst hsq
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  unfold xOne
  rw [div_le_iff₀ h1]
  nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by nlinarith : (0:ℝ) ≤ 3 * s + 2), hs]

include hq hq1 hs hsq in
private theorem xOne_le_xTwo : xOne q s ≤ xTwo q s := by
  subst hsq
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  unfold xOne xTwo
  apply div_le_div_of_nonneg_right _ h1.le
  nlinarith [mul_pos hs (by nlinarith : (0:ℝ) < 1 - 2 * s ^ 2)]

include hq hq1 hs hsq in
private theorem xTwo_le_neg_of_le (h : 4 / 9 ≤ q) : xTwo q s ≤ -q := by
  subst hsq
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have hs23 : 2 / 3 ≤ s := by nlinarith
  unfold xTwo
  rw [div_le_iff₀ h1]
  nlinarith [mul_nonneg (mul_nonneg hs.le (by linarith : (0:ℝ) ≤ 3 * s - 2))
    (by linarith : (0:ℝ) ≤ s + 1)]

include hq hq1 hs hsq in
private theorem neg_le_xTwo_of_le (h : q ≤ 4 / 9) : -q ≤ xTwo q s := by
  subst hsq
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have hs23 : s ≤ 2 / 3 := by nlinarith
  unfold xTwo
  rw [le_div_iff₀ h1]
  nlinarith [mul_nonneg (mul_nonneg hs.le (by linarith : (0:ℝ) ≤ 2 - 3 * s))
    (by linarith : (0:ℝ) ≤ s + 1)]

include hq hr hrq in
private theorem neg_le_xF_of_le (h : q ≤ 4 / 9) : -q ≤ xF q r := by
  unfold xF
  nlinarith [sq_nonneg (2 * r - (2 - 3 * q))]

include hq hq1 hrq in
private theorem xF_lt_neg_of_lt (h : 4 / 9 < q) : xF q r < -q := by
  unfold xF
  nlinarith [sq_nonneg (2 * r - (2 - 3 * q))]

include hq hq1 hr hrq in
private theorem xF_le_zero : xF q r ≤ 0 := by
  unfold xF
  nlinarith

include hq hq1 hr in
private theorem xF'_lt_neg : xF' q r < -q := by
  unfold xF'
  nlinarith

include hr in
private theorem xF'_lt_xF : xF' q r < xF q r := by
  unfold xF xF'
  linarith

end Crossings

/-! ### The Stag Hunt quadrilateral below the parabola -/

section StagHuntCurved

variable {q s r : ℝ} (hq : 0 < q) (hq1 : q < 1 / 2) (hs : 0 < s) (hsq : s ^ 2 = q)
  (hr : 0 < r) (hrq : r ^ 2 = 1 - 2 * q)
include hq hq1 hs hsq hr hrq

omit hs hsq hr hrq in
private theorem lowerSH_eq_lineAC {x : ℝ} (hx : x ≤ -q) : lowerSH q x = lineAC q x := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - 2 * q := by linarith
  have e3 := lineCO_sub_lineAC hq hq1 x
  have i3 : (1 - 2 * q) * (x + q) / (q * (1 - q)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith))
      (by positivity)
  exact max_eq_right (by linarith)

omit hs hsq hr hrq in
private theorem lowerSH_eq_lineCO {x : ℝ} (hx : -q ≤ x) : lowerSH q x = lineCO q x := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - 2 * q := by linarith
  have e3 := lineCO_sub_lineAC hq hq1 x
  have i3 : 0 ≤ (1 - 2 * q) * (x + q) / (q * (1 - q)) :=
    div_nonneg (mul_nonneg h2.le (by linarith)) (by positivity)
  exact max_eq_left (by linarith)

omit hr hrq in
private theorem parabola_sub_lineAC_nonpos_of_le {x : ℝ} (hx : x ≤ xOne q s) :
    parabola q x - lineAC q x ≤ 0 := by
  rw [parabola_sub_lineAC_eq hq hq1 hs hsq]
  have h12 := xOne_le_xTwo hq hq1 hs hsq
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ xOne q s - x) (by linarith : (0:ℝ) ≤ xTwo q s - x)]

omit hr hrq in
private theorem parabola_sub_lineAC_nonpos_of_ge {x : ℝ} (hx : xTwo q s ≤ x) :
    parabola q x - lineAC q x ≤ 0 := by
  rw [parabola_sub_lineAC_eq hq hq1 hs hsq]
  have h12 := xOne_le_xTwo hq hq1 hs hsq
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - xOne q s) (by linarith : (0:ℝ) ≤ x - xTwo q s)]

omit hr hrq in
private theorem parabola_sub_lineAC_nonneg {x : ℝ} (hx1 : xOne q s ≤ x) (hx2 : x ≤ xTwo q s) :
    0 ≤ parabola q x - lineAC q x := by
  rw [parabola_sub_lineAC_eq hq hq1 hs hsq]
  apply div_nonneg _ (by linarith)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - xOne q s) (by linarith : (0:ℝ) ≤ xTwo q s - x)]

omit hq1 hs hsq in
private theorem parabola_sub_lineCO_nonpos_of_ge {x : ℝ} (hx : xF q r ≤ x) :
    parabola q x - lineCO q x ≤ 0 := by
  rw [parabola_sub_lineCO_eq hq hrq]
  have h := xF'_lt_xF (q := q) hr
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - xF q r) (by linarith : (0:ℝ) ≤ x - xF' q r)]

omit hs hsq in
private theorem parabola_sub_lineCO_nonneg {x : ℝ} (hx1 : -q ≤ x) (hx2 : x ≤ xF q r) :
    0 ≤ parabola q x - lineCO q x := by
  rw [parabola_sub_lineCO_eq hq hrq]
  have h := xF'_lt_neg hq hq1 hr
  apply div_nonneg _ (by linarith)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ xF q r - x) (by linarith : (0:ℝ) ≤ x - xF' q r)]

omit hs hsq hr hrq in
private theorem parabola_sub_lineAC_quad (x : ℝ) : parabola q x - lineAC q x =
    (-1 / (4 * q)) * x ^ 2 + (-q / (1 - q)) * x + ((1 - 2 * q) / (1 - q) - q) := by
  have : 1 - q ≠ 0 := by linarith
  unfold parabola lineAC; field_simp; ring

omit hq1 hs hsq hr hrq in
private theorem parabola_sub_lineCO_quad (x : ℝ) : parabola q x - lineCO q x =
    (-1 / (4 * q)) * x ^ 2 + (-(1 - q) / q) * x + (-q) := by
  unfold parabola lineCO; field_simp; ring

private theorem integral_curvedSH_of_lt (h49 : 4 / 9 < q) :
    ∫ x in (-1 : ℝ)..0, max (parabola q x - lowerSH q x) 0 =
      8 * s * (1 - 2 * q) ^ 3 / (3 * (1 - q) ^ 3) := by
  have hx1 := neg_one_le_xOne hq hq1 hsq
  have hx12 := xOne_le_xTwo hq hq1 hs hsq
  have hx2 := xTwo_le_neg_of_le hq hq1 hs hsq h49.le
  have hF := xF_lt_neg_of_lt hq hq1 hrq h49
  have hc : Continuous fun x => max (parabola q x - lowerSH q x) 0 :=
    ((continuous_parabola q).sub (continuous_lowerSH q)).max continuous_const
  have hi : ∀ a b : ℝ,
      IntervalIntegrable (fun x => max (parabola q x - lowerSH q x) 0) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have p1 : ∫ x in (-1 : ℝ)..(xOne q s), max (parabola q x - lowerSH q x) 0 = 0 :=
    integral_eq_zero_of_eqOn hx1 (fun x hx => by
      rw [lowerSH_eq_lineAC hq hq1 (by linarith [hx.2]),
        max_eq_right (parabola_sub_lineAC_nonpos_of_le hq hq1 hs hsq hx.2)])
  have p2 : ∫ x in (xOne q s)..(xTwo q s), max (parabola q x - lowerSH q x) 0 =
      (-1 / (4 * q)) * (xTwo q s ^ 3 - xOne q s ^ 3) / 3 +
        (-q / (1 - q)) * (xTwo q s ^ 2 - xOne q s ^ 2) / 2 +
          ((1 - 2 * q) / (1 - q) - q) * (xTwo q s - xOne q s) :=
    integral_eq_quadratic hx12 (fun x hx => by
      rw [lowerSH_eq_lineAC hq hq1 (by linarith [hx.2]),
        max_eq_left (parabola_sub_lineAC_nonneg hq hq1 hs hsq hx.1 hx.2),
        parabola_sub_lineAC_quad hq hq1])
  have p3 : ∫ x in (xTwo q s)..(-q), max (parabola q x - lowerSH q x) 0 = 0 :=
    integral_eq_zero_of_eqOn hx2 (fun x hx => by
      rw [lowerSH_eq_lineAC hq hq1 hx.2,
        max_eq_right (parabola_sub_lineAC_nonpos_of_ge hq hq1 hs hsq hx.1)])
  have p4 : ∫ x in (-q)..(0 : ℝ), max (parabola q x - lowerSH q x) 0 = 0 :=
    integral_eq_zero_of_eqOn (by linarith) (fun x hx => by
      rw [lowerSH_eq_lineCO hq hq1 hx.1,
        max_eq_right (parabola_sub_lineCO_nonpos_of_ge hq hr hrq (by linarith [hx.1]))])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (xOne q s)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (xOne q s) (xTwo q s)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (xTwo q s) (-q)) (hi _ 0),
    p1, p2, p3, p4]
  subst hsq
  have h1 : 1 - s ^ 2 ≠ 0 := by nlinarith
  unfold xOne xTwo
  field_simp
  ring

private theorem integral_curvedSH_of_le (h49 : q ≤ 4 / 9) :
    ∫ x in (-1 : ℝ)..0, max (parabola q x - lowerSH q x) 0 =
      (3 * s + 2) ^ 2 * s * (5 * q * s + 3 * q ^ 2 - 9 * q - 3 * s + 4) / (12 * (s + 1) ^ 3) +
        (-27 * q ^ 3 - 18 * q ^ 2 - 32 * r * q + 48 * q + 16 * r - 16) / (12 * q) := by
  have hx1 := neg_one_le_xOne hq hq1 hsq
  have hx1q := xOne_le_neg hq hq1 hs hsq
  have hx2 := neg_le_xTwo_of_le hq hq1 hs hsq h49
  have hF := neg_le_xF_of_le hq hr hrq h49
  have hF0 := xF_le_zero hq hq1 hr hrq
  have hc : Continuous fun x => max (parabola q x - lowerSH q x) 0 :=
    ((continuous_parabola q).sub (continuous_lowerSH q)).max continuous_const
  have hi : ∀ a b : ℝ,
      IntervalIntegrable (fun x => max (parabola q x - lowerSH q x) 0) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have p1 : ∫ x in (-1 : ℝ)..(xOne q s), max (parabola q x - lowerSH q x) 0 = 0 :=
    integral_eq_zero_of_eqOn hx1 (fun x hx => by
      rw [lowerSH_eq_lineAC hq hq1 (by linarith [hx.2]),
        max_eq_right (parabola_sub_lineAC_nonpos_of_le hq hq1 hs hsq hx.2)])
  have p2 : ∫ x in (xOne q s)..(-q), max (parabola q x - lowerSH q x) 0 =
      (-1 / (4 * q)) * ((-q) ^ 3 - xOne q s ^ 3) / 3 +
        (-q / (1 - q)) * ((-q) ^ 2 - xOne q s ^ 2) / 2 +
          ((1 - 2 * q) / (1 - q) - q) * (-q - xOne q s) :=
    integral_eq_quadratic hx1q (fun x hx => by
      rw [lowerSH_eq_lineAC hq hq1 hx.2,
        max_eq_left (parabola_sub_lineAC_nonneg hq hq1 hs hsq hx.1 (by linarith [hx.2])),
        parabola_sub_lineAC_quad hq hq1])
  have p3 : ∫ x in (-q)..(xF q r), max (parabola q x - lowerSH q x) 0 =
      (-1 / (4 * q)) * (xF q r ^ 3 - (-q) ^ 3) / 3 +
        (-(1 - q) / q) * (xF q r ^ 2 - (-q) ^ 2) / 2 + (-q) * (xF q r - (-q)) :=
    integral_eq_quadratic hF (fun x hx => by
      rw [lowerSH_eq_lineCO hq hq1 hx.1,
        max_eq_left (parabola_sub_lineCO_nonneg hq hq1 hr hrq hx.1 hx.2),
        parabola_sub_lineCO_quad hq])
  have p4 : ∫ x in (xF q r)..(0 : ℝ), max (parabola q x - lowerSH q x) 0 = 0 :=
    integral_eq_zero_of_eqOn hF0 (fun x hx => by
      rw [lowerSH_eq_lineCO hq hq1 (by linarith [hx.1]),
        max_eq_right (parabola_sub_lineCO_nonpos_of_ge hq hr hrq hx.1)])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (xOne q s)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (xOne q s) (-q)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-q) (xF q r)) (hi _ 0),
    p1, p2, p3, p4]
  subst hsq
  have h1 : 1 - s ^ 2 ≠ 0 := by nlinarith
  have h2 : s + 1 ≠ 0 := by linarith
  unfold xOne xF
  field_simp
  linear_combination (192 * r * (s - 1) ^ 3 * (s + 1) ^ 6) * hrq

end StagHuntCurved

/-! ### The Prisoner's Dilemma triangle -/

section PrisonersDilemmaPolygon

private def upperPD (q x : ℝ) : ℝ := min (-q) (lineCO q x)

private theorem continuous_upperPD (q : ℝ) : Continuous (upperPD q) := by
  unfold upperPD; exact continuous_const.min (continuous_lineCO q)

variable {q s r : ℝ} (hq : 0 < q) (hq1 : q < 1 / 2) (hs : 0 < s) (hsq : s ^ 2 = q)
  (hr : 0 < r) (hrq : r ^ 2 = 1 - 2 * q)

include hq hq1 in
private theorem lineCO_sub_lineAC_quad (x : ℝ) : lineCO q x - lineAC q x =
    0 * x ^ 2 + (1 - 2 * q) / (q * (1 - q)) * x + (1 - 2 * q) / (1 - q) := by
  rw [lineCO_sub_lineAC hq hq1]
  have : 1 - q ≠ 0 := by linarith
  field_simp
  ring

include hq hq1 in
private theorem neg_sub_lineAC_quad (x : ℝ) : -q - lineAC q x =
    0 * x ^ 2 + (-q / (1 - q)) * x + (q ^ 2 - 3 * q + 1) / (1 - q) := by
  have : 1 - q ≠ 0 := by linarith
  unfold lineAC; field_simp; ring

include hq hq1 in
private theorem lineCO_le_lineAC {x : ℝ} (hx : x ≤ -q) : lineCO q x ≤ lineAC q x := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - 2 * q := by linarith
  have e3 := lineCO_sub_lineAC hq hq1 x
  have i3 : (1 - 2 * q) * (x + q) / (q * (1 - q)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith))
      (by positivity)
  linarith

include hq hq1 in
private theorem lineAC_le_lineCO {x : ℝ} (hx : -q ≤ x) : lineAC q x ≤ lineCO q x := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - 2 * q := by linarith
  have e3 := lineCO_sub_lineAC hq hq1 x
  have i3 : 0 ≤ (1 - 2 * q) * (x + q) / (q * (1 - q)) :=
    div_nonneg (mul_nonneg h2.le (by linarith)) (by positivity)
  linarith

include hq hq1 in
private theorem lineCO_le_neg {x : ℝ} (hx : x ≤ -q ^ 2 / (1 - q)) : lineCO q x ≤ -q := by
  have h1 : 0 < 1 - q := by linarith
  have e6 := neg_sub_lineCO hq hq1 x
  have i6 : 0 ≤ (1 - q) * (-q ^ 2 / (1 - q) - x) / q :=
    div_nonneg (mul_nonneg h1.le (by linarith)) hq.le
  linarith

include hq hq1 in
private theorem neg_le_lineCO {x : ℝ} (hx : -q ^ 2 / (1 - q) ≤ x) : -q ≤ lineCO q x := by
  have h1 : 0 < 1 - q := by linarith
  have e6 := neg_sub_lineCO hq hq1 x
  have i6 : (1 - q) * (-q ^ 2 / (1 - q) - x) / q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)) hq.le
  linarith

include hq hq1 in
private theorem lineAC_le_neg {x : ℝ} (hx : x ≤ (q ^ 2 - 3 * q + 1) / q) : lineAC q x ≤ -q := by
  have h1 : 0 < 1 - q := by linarith
  have e5 := neg_sub_lineAC hq hq1 x
  have i5 : 0 ≤ q * ((q ^ 2 - 3 * q + 1) / q - x) / (1 - q) :=
    div_nonneg (mul_nonneg hq.le (by linarith)) h1.le
  linarith

include hq hq1 in
private theorem neg_le_lineAC {x : ℝ} (hx : (q ^ 2 - 3 * q + 1) / q ≤ x) : -q ≤ lineAC q x := by
  have h1 : 0 < 1 - q := by linarith
  have e5 := neg_sub_lineAC hq hq1 x
  have i5 : q * ((q ^ 2 - 3 * q + 1) / q - x) / (1 - q) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith)) h1.le
  linarith

include hq hq1 in
private theorem xI_bounds : -q ≤ -q ^ 2 / (1 - q) ∧ -q ^ 2 / (1 - q) ≤ 0 := by
  have h1 : 0 < 1 - q := by linarith
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by nlinarith) h1.le⟩
  rw [le_div_iff₀ h1]; nlinarith

include hq hq1 in
private theorem xI_le_xP : -q ^ 2 / (1 - q) ≤ (q ^ 2 - 3 * q + 1) / q := by
  have h1 : 0 < 1 - q := by linarith
  rw [div_le_div_iff₀ h1 hq]
  nlinarith [sq_nonneg (1 - 2 * q)]

-- The PD polygon integral, when `q ^ 2 - 3 q + 1 ≥ 0`.
include hq hq1 in
private theorem integral_polygonPD_of_nonneg (h : 0 ≤ q ^ 2 - 3 * q + 1) :
    ∫ x in (-1 : ℝ)..0, max (upperPD q x - lineAC q x) 0 =
      (0 * ((-q ^ 2 / (1 - q)) ^ 3 - (-q) ^ 3) / 3 +
        (1 - 2 * q) / (q * (1 - q)) * ((-q ^ 2 / (1 - q)) ^ 2 - (-q) ^ 2) / 2 +
          (1 - 2 * q) / (1 - q) * (-q ^ 2 / (1 - q) - (-q))) +
      (0 * (0 ^ 3 - (-q ^ 2 / (1 - q)) ^ 3) / 3 +
        (-q / (1 - q)) * (0 ^ 2 - (-q ^ 2 / (1 - q)) ^ 2) / 2 +
          (q ^ 2 - 3 * q + 1) / (1 - q) * (0 - (-q ^ 2 / (1 - q)))) := by
  obtain ⟨hI1, hI2⟩ := xI_bounds hq hq1
  have hP : 0 ≤ (q ^ 2 - 3 * q + 1) / q := div_nonneg h hq.le
  have hc : Continuous fun x => max (upperPD q x - lineAC q x) 0 :=
    ((continuous_upperPD q).sub (continuous_lineAC q)).max continuous_const
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => max (upperPD q x - lineAC q x) 0) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have p1 : ∫ x in (-1 : ℝ)..(-q), max (upperPD q x - lineAC q x) 0 = 0 :=
    integral_eq_zero_of_eqOn (by linarith) (fun x hx => by
      have := lineCO_le_lineAC hq hq1 hx.2
      have : upperPD q x ≤ lineCO q x := min_le_right _ _
      exact max_eq_right (by linarith))
  have p2 := integral_eq_quadratic (φ := fun x => max (upperPD q x - lineAC q x) 0) hI1
    (fun x hx => by
      have h1 := lineCO_le_neg hq hq1 hx.2
      have h2 := lineAC_le_lineCO hq hq1 hx.1
      simp only [upperPD]
      rw [min_eq_right h1, max_eq_left (by linarith), lineCO_sub_lineAC_quad hq hq1])
  have p3 := integral_eq_quadratic (φ := fun x => max (upperPD q x - lineAC q x) 0) hI2
    (fun x hx => by
      have h1 := neg_le_lineCO hq hq1 hx.1
      have h2 := lineAC_le_neg hq hq1 (hx.2.trans hP)
      simp only [upperPD]
      rw [min_eq_left h1, max_eq_left (by linarith), neg_sub_lineAC_quad hq hq1])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-q)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-q) (-q ^ 2 / (1 - q))) (hi _ 0),
    p1, p2, p3, zero_add]

-- The PD polygon integral, when `q ^ 2 - 3 q + 1 ≤ 0`.
include hq hq1 in
private theorem integral_polygonPD_of_nonpos (h : q ^ 2 - 3 * q + 1 ≤ 0) :
    ∫ x in (-1 : ℝ)..0, max (upperPD q x - lineAC q x) 0 =
      (0 * ((-q ^ 2 / (1 - q)) ^ 3 - (-q) ^ 3) / 3 +
        (1 - 2 * q) / (q * (1 - q)) * ((-q ^ 2 / (1 - q)) ^ 2 - (-q) ^ 2) / 2 +
          (1 - 2 * q) / (1 - q) * (-q ^ 2 / (1 - q) - (-q))) +
      (0 * (((q ^ 2 - 3 * q + 1) / q) ^ 3 - (-q ^ 2 / (1 - q)) ^ 3) / 3 +
        (-q / (1 - q)) * (((q ^ 2 - 3 * q + 1) / q) ^ 2 - (-q ^ 2 / (1 - q)) ^ 2) / 2 +
          (q ^ 2 - 3 * q + 1) / (1 - q) * ((q ^ 2 - 3 * q + 1) / q - (-q ^ 2 / (1 - q)))) := by
  obtain ⟨hI1, hI2⟩ := xI_bounds hq hq1
  have hIP := xI_le_xP hq hq1
  have hP : (q ^ 2 - 3 * q + 1) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hq.le
  have hc : Continuous fun x => max (upperPD q x - lineAC q x) 0 :=
    ((continuous_upperPD q).sub (continuous_lineAC q)).max continuous_const
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => max (upperPD q x - lineAC q x) 0) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have p1 : ∫ x in (-1 : ℝ)..(-q), max (upperPD q x - lineAC q x) 0 = 0 :=
    integral_eq_zero_of_eqOn (by linarith) (fun x hx => by
      have := lineCO_le_lineAC hq hq1 hx.2
      have : upperPD q x ≤ lineCO q x := min_le_right _ _
      exact max_eq_right (by linarith))
  have p2 := integral_eq_quadratic (φ := fun x => max (upperPD q x - lineAC q x) 0) hI1
    (fun x hx => by
      have h1 := lineCO_le_neg hq hq1 hx.2
      have h2 := lineAC_le_lineCO hq hq1 hx.1
      simp only [upperPD]
      rw [min_eq_right h1, max_eq_left (by linarith), lineCO_sub_lineAC_quad hq hq1])
  have p3 := integral_eq_quadratic (φ := fun x => max (upperPD q x - lineAC q x) 0) hIP
    (fun x hx => by
      have h1 := neg_le_lineCO hq hq1 hx.1
      have h2 := lineAC_le_neg hq hq1 hx.2
      simp only [upperPD]
      rw [min_eq_left h1, max_eq_left (by linarith), neg_sub_lineAC_quad hq hq1])
  have p4 : ∫ x in ((q ^ 2 - 3 * q + 1) / q)..(0 : ℝ), max (upperPD q x - lineAC q x) 0 = 0 :=
    integral_eq_zero_of_eqOn hP (fun x hx => by
      have h1 := neg_le_lineCO hq hq1 (hIP.trans hx.1)
      have h2 := neg_le_lineAC hq hq1 hx.1
      have : upperPD q x ≤ -q := min_le_left _ _
      exact max_eq_right (by linarith))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-q)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-q) (-q ^ 2 / (1 - q))) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-q ^ 2 / (1 - q))
      ((q ^ 2 - 3 * q + 1) / q)) (hi _ 0), p1, p2, p3, p4, zero_add, add_zero]

end PrisonersDilemmaPolygon

section PrisonersDilemmaCurved

variable {q s r : ℝ} (hq : 0 < q) (hq1 : q < 1 / 2) (hs : 0 < s) (hsq : s ^ 2 = q)
  (hr : 0 < r) (hrq : r ^ 2 = 1 - 2 * q)

include hq hq1 hs hsq in
private theorem xTwo_nonneg_of (h : 0 ≤ q ^ 2 - 3 * q + 1) : 0 ≤ xTwo q s := by
  subst hsq
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have hs1 : s < 1 := by nlinarith
  have hk : s ^ 2 + s - 1 ≤ 0 := by
    by_contra hk
    rw [not_le] at hk
    have : s ^ 2 - s - 1 < 0 := by nlinarith
    nlinarith [mul_pos_of_neg_of_neg (by linarith : -(s ^ 2 + s - 1) < 0) this]
  unfold xTwo
  apply div_nonneg _ h1.le
  nlinarith [mul_nonneg (mul_nonneg hs.le (by linarith : (0:ℝ) ≤ s + 1))
    (by linarith : (0:ℝ) ≤ -(s ^ 2 + s - 1))]

include hq hq1 hs hsq in
private theorem xTwo_nonpos_of (h : q ^ 2 - 3 * q + 1 ≤ 0) : xTwo q s ≤ 0 := by
  subst hsq
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have hs1 : s < 1 := by nlinarith
  have hk : 0 ≤ s ^ 2 + s - 1 := by
    by_contra hk
    rw [not_le] at hk
    have : s ^ 2 - s - 1 < 0 := by nlinarith
    nlinarith [mul_pos_of_neg_of_neg hk this]
  unfold xTwo
  apply div_nonpos_of_nonpos_of_nonneg _ h1.le
  nlinarith [mul_nonneg (mul_nonneg hs.le (by linarith : (0:ℝ) ≤ s + 1)) hk]

include hq hq1 hs hsq hr hrq in
private theorem xF_le_xTwo (h49 : q ≤ 4 / 9) : xF q r ≤ xTwo q s := by
  have hF := neg_le_xF_of_le hq hr hrq h49
  have hx1 := xOne_le_neg hq hq1 hs hsq
  have hx12 := xOne_le_xTwo hq hq1 hs hsq
  have e1 := parabola_sub_lineAC_eq hq hq1 hs hsq (xF q r)
  have e2 := parabola_sub_lineCO_eq hq hrq (xF q r)
  have e3 := lineAC_le_lineCO hq hq1 hF
  rw [sub_self, zero_mul, neg_zero, zero_div] at e2
  have h4 : 0 ≤ -((xF q r - xOne q s) * (xF q r - xTwo q s)) / (4 * q) := by linarith
  have h5 : (xF q r - xOne q s) * (xF q r - xTwo q s) ≤ 0 := by
    have := (div_nonneg_iff.mp h4)
    rcases this with ⟨ha, _⟩ | ⟨_, hb⟩
    · linarith
    · linarith
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_pos (by linarith : (0:ℝ) < xF q r - xOne q s)
    (by linarith : (0:ℝ) < xF q r - xTwo q s)]

include hq hq1 hs hsq hr hrq

omit hs hsq in
private theorem min_upperPD_parabola_eq_lineCO {x : ℝ} (hx1 : -q ≤ x) (hx2 : x ≤ xF q r) :
    min (upperPD q x) (parabola q x) = lineCO q x := by
  have h1 := parabola_sub_lineCO_nonneg hq hq1 hr hrq hx1 hx2
  have h2 := parabola_le_neg hq x
  unfold upperPD
  rw [min_eq_right (by linarith : lineCO q x ≤ -q), min_eq_left (by linarith)]

omit hq1 hs hsq in
private theorem min_upperPD_parabola_eq_parabola {x : ℝ} (hx : xF q r ≤ x) :
    min (upperPD q x) (parabola q x) = parabola q x := by
  have h1 := parabola_sub_lineCO_nonpos_of_ge hq hr hrq hx
  have h2 := parabola_le_neg hq x
  exact min_eq_right (le_min h2 (by linarith))

omit hr hrq in
private theorem integral_curvedPD_of_le (h49 : 4 / 9 ≤ q) :
    ∫ x in (-1 : ℝ)..0, max (min (upperPD q x) (parabola q x) - lineAC q x) 0 = 0 := by
  have hx2 := xTwo_le_neg_of_le hq hq1 hs hsq h49
  have hc : Continuous fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0 :=
    (((continuous_upperPD q).min (continuous_parabola q)).sub (continuous_lineAC q)).max
      continuous_const
  have hi : ∀ a b : ℝ, IntervalIntegrable
      (fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have p1 : ∫ x in (-1 : ℝ)..(-q), max (min (upperPD q x) (parabola q x) - lineAC q x) 0 = 0 :=
    integral_eq_zero_of_eqOn (by linarith) (fun x hx => by
      have := lineCO_le_lineAC hq hq1 hx.2
      have : min (upperPD q x) (parabola q x) ≤ lineCO q x :=
        (min_le_left _ _).trans (min_le_right _ _)
      exact max_eq_right (by linarith))
  have p2 : ∫ x in (-q)..(0 : ℝ), max (min (upperPD q x) (parabola q x) - lineAC q x) 0 = 0 :=
    integral_eq_zero_of_eqOn (by linarith) (fun x hx => by
      have := parabola_sub_lineAC_nonpos_of_ge hq hq1 hs hsq (hx2.trans hx.1)
      have : min (upperPD q x) (parabola q x) ≤ parabola q x := min_le_right _ _
      exact max_eq_right (by linarith))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-q)) (hi _ 0), p1, p2,
    add_zero]

private theorem integral_curvedPD_of_nonneg (h49 : q ≤ 4 / 9) (h : 0 ≤ q ^ 2 - 3 * q + 1) :
    ∫ x in (-1 : ℝ)..0, max (min (upperPD q x) (parabola q x) - lineAC q x) 0 =
      (0 * (xF q r ^ 3 - (-q) ^ 3) / 3 +
        (1 - 2 * q) / (q * (1 - q)) * (xF q r ^ 2 - (-q) ^ 2) / 2 +
          (1 - 2 * q) / (1 - q) * (xF q r - (-q))) +
      ((-1 / (4 * q)) * (0 ^ 3 - xF q r ^ 3) / 3 +
        (-q / (1 - q)) * (0 ^ 2 - xF q r ^ 2) / 2 +
          ((1 - 2 * q) / (1 - q) - q) * (0 - xF q r)) := by
  have hF := neg_le_xF_of_le hq hr hrq h49
  have hF0 := xF_le_zero hq hq1 hr hrq
  have hx1 := xOne_le_neg hq hq1 hs hsq
  have hx2 := xTwo_nonneg_of hq hq1 hs hsq h
  have hc : Continuous fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0 :=
    (((continuous_upperPD q).min (continuous_parabola q)).sub (continuous_lineAC q)).max
      continuous_const
  have hi : ∀ a b : ℝ, IntervalIntegrable
      (fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have p1 : ∫ x in (-1 : ℝ)..(-q), max (min (upperPD q x) (parabola q x) - lineAC q x) 0 = 0 :=
    integral_eq_zero_of_eqOn (by linarith) (fun x hx => by
      have := lineCO_le_lineAC hq hq1 hx.2
      have : min (upperPD q x) (parabola q x) ≤ lineCO q x :=
        (min_le_left _ _).trans (min_le_right _ _)
      exact max_eq_right (by linarith))
  have p2 := integral_eq_quadratic
    (φ := fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0) hF (fun x hx => by
      have := lineAC_le_lineCO hq hq1 hx.1
      rw [min_upperPD_parabola_eq_lineCO hq hq1 hr hrq hx.1 hx.2, max_eq_left (by linarith),
        lineCO_sub_lineAC_quad hq hq1])
  have p3 := integral_eq_quadratic
    (φ := fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0) hF0 (fun x hx => by
      have := parabola_sub_lineAC_nonneg hq hq1 hs hsq (by linarith [hx.1]) (hx.2.trans hx2)
      rw [min_upperPD_parabola_eq_parabola hq hr hrq hx.1, max_eq_left this,
        parabola_sub_lineAC_quad hq hq1])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-q)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-q) (xF q r)) (hi _ 0),
    p1, p2, p3, zero_add]

private theorem integral_curvedPD_of_nonpos (h49 : q ≤ 4 / 9) (h : q ^ 2 - 3 * q + 1 ≤ 0) :
    ∫ x in (-1 : ℝ)..0, max (min (upperPD q x) (parabola q x) - lineAC q x) 0 =
      (0 * (xF q r ^ 3 - (-q) ^ 3) / 3 +
        (1 - 2 * q) / (q * (1 - q)) * (xF q r ^ 2 - (-q) ^ 2) / 2 +
          (1 - 2 * q) / (1 - q) * (xF q r - (-q))) +
      ((-1 / (4 * q)) * (xTwo q s ^ 3 - xF q r ^ 3) / 3 +
        (-q / (1 - q)) * (xTwo q s ^ 2 - xF q r ^ 2) / 2 +
          ((1 - 2 * q) / (1 - q) - q) * (xTwo q s - xF q r)) := by
  have hF := neg_le_xF_of_le hq hr hrq h49
  have hx1 := xOne_le_neg hq hq1 hs hsq
  have hx2 := xTwo_nonpos_of hq hq1 hs hsq h
  have hF2 := xF_le_xTwo hq hq1 hs hsq hr hrq h49
  have hc : Continuous fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0 :=
    (((continuous_upperPD q).min (continuous_parabola q)).sub (continuous_lineAC q)).max
      continuous_const
  have hi : ∀ a b : ℝ, IntervalIntegrable
      (fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have p1 : ∫ x in (-1 : ℝ)..(-q), max (min (upperPD q x) (parabola q x) - lineAC q x) 0 = 0 :=
    integral_eq_zero_of_eqOn (by linarith) (fun x hx => by
      have := lineCO_le_lineAC hq hq1 hx.2
      have : min (upperPD q x) (parabola q x) ≤ lineCO q x :=
        (min_le_left _ _).trans (min_le_right _ _)
      exact max_eq_right (by linarith))
  have p2 := integral_eq_quadratic
    (φ := fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0) hF (fun x hx => by
      have := lineAC_le_lineCO hq hq1 hx.1
      rw [min_upperPD_parabola_eq_lineCO hq hq1 hr hrq hx.1 hx.2, max_eq_left (by linarith),
        lineCO_sub_lineAC_quad hq hq1])
  have p3 := integral_eq_quadratic
    (φ := fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0) hF2 (fun x hx => by
      have := parabola_sub_lineAC_nonneg hq hq1 hs hsq (by linarith [hx.1]) hx.2
      rw [min_upperPD_parabola_eq_parabola hq hr hrq hx.1, max_eq_left this,
        parabola_sub_lineAC_quad hq hq1])
  have p4 : ∫ x in (xTwo q s)..(0 : ℝ), max (min (upperPD q x) (parabola q x) - lineAC q x) 0 = 0 :=
    integral_eq_zero_of_eqOn hx2 (fun x hx => by
      have := parabola_sub_lineAC_nonpos_of_ge hq hq1 hs hsq hx.1
      have : min (upperPD q x) (parabola q x) ≤ parabola q x := min_le_right _ _
      exact max_eq_right (by linarith))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-q)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-q) (xF q r)) (hi _ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (xF q r) (xTwo q s)) (hi _ 0),
    p1, p2, p3, p4, zero_add, add_zero]

end PrisonersDilemmaCurved

section PrisonersDilemmaArea

variable {q s r : ℝ} (hq : 0 < q) (hq1 : q < 1 / 2) (hs : 0 < s) (hsq : s ^ 2 = q)
  (hr : 0 < r) (hrq : r ^ 2 = 1 - 2 * q)
include hq hq1 hs hsq hr hrq

private theorem integral_PD_of_nonneg (h : 0 ≤ q ^ 2 - 3 * q + 1) :
    (∫ x in (-1 : ℝ)..0, max (upperPD q x - lineAC q x) 0) -
        ∫ x in (-1 : ℝ)..0, max (min (upperPD q x) (parabola q x) - lineAC q x) 0 =
      -(2 * (q ^ 3 + 3 * q ^ 2 + (4 * r - 6) * q - 2 * r + 2)) / (3 * q) -
        1 / 2 * (q ^ 3 / (1 - q)) := by
  have h49 : q ≤ 4 / 9 := by nlinarith
  rw [integral_polygonPD_of_nonneg hq hq1 h, integral_curvedPD_of_nonneg hq hq1 hs hsq hr hrq h49 h]
  have h1 : 1 - q ≠ 0 := by linarith
  unfold xF
  field_simp
  linear_combination (16 * r * (q - 1) ^ 3) * hrq

private theorem integral_PD_of_nonpos (h49 : q ≤ 4 / 9) (h : q ^ 2 - 3 * q + 1 ≤ 0) :
    (∫ x in (-1 : ℝ)..0, max (upperPD q x - lineAC q x) 0) -
        ∫ x in (-1 : ℝ)..0, max (min (upperPD q x) (parabola q x) - lineAC q x) 0 =
      (1 - 2 * q) * ((-16 * (r - 1) * (q * s) + 2 * (q ^ 2 * s) + 15 * q ^ 3 +
        (8 * r - 25) * q ^ 2 + q - 8 * r + 2 * s * (8 * r - 5) + 5) /
          (6 * (s - 1) ^ 3 * (q * s + q))) := by
  rw [integral_polygonPD_of_nonpos hq hq1 h, integral_curvedPD_of_nonpos hq hq1 hs hsq hr hrq h49 h]
  subst hsq
  have h1 : 1 - s ^ 2 ≠ 0 := by nlinarith
  have h2 : s - 1 ≠ 0 := by nlinarith
  have h3 : s ^ 2 * s + s ^ 2 ≠ 0 := by positivity
  unfold xF xTwo
  field_simp
  linear_combination (96 * r * s ^ 4 * (s - 1) ^ 6 * (s + 1) ^ 4) * hrq

omit hr hrq in
private theorem integral_PD_of_lt (h49 : 4 / 9 < q) :
    (∫ x in (-1 : ℝ)..0, max (upperPD q x - lineAC q x) 0) -
        ∫ x in (-1 : ℝ)..0, max (min (upperPD q x) (parabola q x) - lineAC q x) 0 =
      (1 - 2 * q) ^ 3 / (2 * q * (1 - q)) := by
  have h : q ^ 2 - 3 * q + 1 ≤ 0 := by nlinarith
  rw [integral_polygonPD_of_nonpos hq hq1 h, integral_curvedPD_of_le hq hq1 hs hsq h49.le]
  have h1 : 1 - q ≠ 0 := by linarith
  field_simp
  ring

end PrisonersDilemmaArea

/-! ### Section lengths, measurability and the images of the payoff squares -/

section Sections

variable {q : ℝ}

private theorem max_sub_max_eq (g p f : ℝ) :
    max (g - max p f) 0 = max (g - f) 0 - max (min g p - f) 0 := by
  rcases le_total p f with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.2 ((min_le_right g p).trans h))]
    ring
  · rw [max_eq_left h]
    rcases le_total p g with h' | h'
    · rw [min_eq_right h', max_eq_left (sub_nonneg.2 h'), max_eq_left (sub_nonneg.2 h),
        max_eq_left (by linarith)]
      ring
    · rw [min_eq_left h', max_eq_right (by linarith)]
      ring

private theorem measurableSet_threeEquilibriaRegion (q : ℝ) :
    MeasurableSet (threeEquilibriaRegion q) := by
  change MeasurableSet ({p : ℝ × ℝ | -1 < p.1} ∩ ({p : ℝ × ℝ | p.1 < 0} ∩
    ({p : ℝ × ℝ | -p.1 ^ 2 / (4 * q) - q < p.2} ∩ {p : ℝ × ℝ | p.2 < -q})))
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt (f := fun p : ℝ × ℝ => -p.1 ^ 2 / (4 * q) - q) (g := Prod.snd)
        (by fun_prop) measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)))

private theorem measurableSet_image_payoffMap (q : ℝ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    MeasurableSet (payoffMap q '' K) :=
  (hK.image (payoffMap q).continuous_of_finiteDimensional).isClosed.measurableSet

private theorem mem_image_Icc_SH (hq : 0 < q) (hq1 : q < 1 / 2) (p : ℝ × ℝ) :
    p ∈ payoffMap q '' (Icc (-1) 0 ×ˢ Icc (-1) 0) ↔
      lineCO q p.1 ≤ p.2 ∧ p.2 ≤ lineAB q p.1 ∧ lineAC q p.1 ≤ p.2 ∧ p.2 ≤ lineBO q p.1 := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - 2 * q := by linarith
  rw [mem_image_payoffMap hq1]
  simp only [mem_prod, mem_Icc, lineCO, lineAB, lineAC, lineBO]
  rw [le_div_iff₀ h2, div_le_iff₀ h2, le_div_iff₀ h2, div_le_iff₀ h2, div_le_iff₀ hq,
    le_div_iff₀ hq, div_le_iff₀ h1, le_div_iff₀ h1]
  constructor
  · rintro ⟨⟨a1, a2⟩, b1, b2⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a1, a2, b1, b2⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem mem_image_Icc_PD (hq : 0 < q) (hq1 : q < 1 / 2) {p : ℝ × ℝ} (hp : p.1 ≤ 0) :
    p ∈ payoffMap q '' (Icc 0 1 ×ˢ Icc (-1) 0) ↔ lineAC q p.1 ≤ p.2 ∧ p.2 ≤ lineCO q p.1 := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - 2 * q := by linarith
  rw [mem_image_payoffMap hq1]
  simp only [mem_prod, mem_Icc, lineCO, lineAC]
  rw [le_div_iff₀ h2, div_le_iff₀ h2, le_div_iff₀ h2, div_le_iff₀ h2, div_le_iff₀ h1,
    le_div_iff₀ hq]
  constructor
  · rintro ⟨⟨a1, a2⟩, b1, b2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a1, a2⟩
    refine ⟨⟨by linarith, ?_⟩, by linarith, ?_⟩
    · nlinarith
    · nlinarith

end Sections

/-! ### The areas of `D ∩ D₁` and `D ∩ D₂` -/

section Areas

variable {q : ℝ}

private theorem prisonersDilemmaTriangle_subset (hq : 0 < q) (hq1 : q < 1 / 2) :
    prisonersDilemmaTriangle q ⊆ payoffMap q '' (Icc 0 1 ×ˢ Icc (-1) 0) := by
  have h1 : 0 < 1 - q := by linarith
  refine convexHull_min ?_ ((convex_Icc 0 1).prod (convex_Icc (-1) 0) |>.linear_image _)
  rintro p (rfl | rfl | rfl)
  · refine ⟨(0, -1), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
    rw [payoffMap_apply]; ext <;> simp
  · refine ⟨(q / (1 - q), -1), ⟨⟨div_nonneg hq.le h1.le, ?_⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
    · rw [div_le_one h1]; linarith
    · rw [payoffMap_apply]; ext <;> simp <;> field_simp <;> ring
  · refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, le_rfl⟩⟩, ?_⟩
    rw [payoffMap_apply]; ext <;> simp

private theorem image_inter_subset_prisonersDilemmaTriangle (hq : 0 < q) (hq1 : q < 1 / 2) :
    payoffMap q '' (Icc 0 1 ×ˢ Icc (-1) 0) ∩ {p | p.1 ≤ 0} ⊆ prisonersDilemmaTriangle q := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 1 - q * 2 ≠ 0 := by linarith
  rintro p ⟨⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩, hx⟩
  rw [payoffMap_apply] at hx ⊢
  simp only [mem_ofPred_eq] at hx hu0 hu1 hv0 hv1
  refine mem_convexHull_of_exists_fintype
    ![-((1 - q) * u + q * v) / q, (1 - q) * u / q, 1 + v]
    ![(-q, -(1 - q)), (0, -(1 - 2 * q) / (1 - q)), (0, 0)] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · change 0 ≤ -((1 - q) * u + q * v) / q
      exact div_nonneg (by linarith) hq.le
    · change 0 ≤ (1 - q) * u / q
      exact div_nonneg (mul_nonneg h1.le hu0) hq.le
    · change 0 ≤ 1 + v
      linarith
  · rw [Fin.sum_univ_three]
    change -((1 - q) * u + q * v) / q + (1 - q) * u / q + (1 + v) = 1
    field_simp
    ring
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    change (-((1 - q) * u + q * v) / q) • ((-q, -(1 - q)) : ℝ × ℝ) +
        ((1 - q) * u / q) • ((0, -(1 - 2 * q) / (1 - q)) : ℝ × ℝ) + (1 + v) • ((0, 0) : ℝ × ℝ) = _
    ext <;> simp <;> field_simp <;> ring

private theorem threeEquilibriaRegion_inter_triangle (hq : 0 < q) (hq1 : q < 1 / 2) :
    threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q =
      threeEquilibriaRegion q ∩ payoffMap q '' (Icc 0 1 ×ˢ Icc (-1) 0) := by
  apply Subset.antisymm
  · exact inter_subset_inter_right _ (prisonersDilemmaTriangle_subset hq hq1)
  · rintro p ⟨hD, hP⟩
    exact ⟨hD, image_inter_subset_prisonersDilemmaTriangle hq hq1 ⟨hP, hD.2.1.le⟩⟩

private theorem volume_inter_stagHuntQuadrilateral (hq : 0 < q) (hq1 : q < 1 / 2) :
    volume (threeEquilibriaRegion q ∩ stagHuntQuadrilateral q) =
      ENNReal.ofReal (∫ x in (-1 : ℝ)..0,
        max (upperSH q x - max (parabola q x) (lowerSH q x)) 0) := by
  rw [stagHuntQuadrilateral_eq]
  apply volume_eq_ofReal_intervalIntegral_of_sections ((measurableSet_threeEquilibriaRegion q).inter
    (measurableSet_image_payoffMap q (isCompact_Icc.prod isCompact_Icc)))
    ((continuous_parabola q).max (continuous_lowerSH q)) (continuous_upperSH q) (by norm_num)
  · intro x hx y hy
    simp only [mem_Ioo, max_lt_iff, lt_min_iff, upperSH, lowerSH] at hy
    exact ⟨⟨hx.1, hx.2, hy.1.1, hy.2.1.1⟩, (mem_image_Icc_SH hq hq1 (x, y)).2
      ⟨hy.1.2.1.le, hy.2.1.2.le, hy.1.2.2.le, hy.2.2.le⟩⟩
  · rintro x hx y ⟨hD, hK⟩
    rw [mem_image_Icc_SH hq hq1] at hK
    exact ⟨max_le hD.2.2.1.le (max_le hK.1 hK.2.2.1),
      le_min (le_min hD.2.2.2.le hK.2.1) hK.2.2.2⟩
  · intro x hx
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hD
    exact absurd ⟨hD.1.le, hD.2.1.le⟩ hx

private theorem volume_inter_prisonersDilemmaTriangle (hq : 0 < q) (hq1 : q < 1 / 2) :
    volume (threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q) =
      ENNReal.ofReal (∫ x in (-1 : ℝ)..0,
        max (upperPD q x - max (parabola q x) (lineAC q x)) 0) := by
  rw [threeEquilibriaRegion_inter_triangle hq hq1]
  apply volume_eq_ofReal_intervalIntegral_of_sections ((measurableSet_threeEquilibriaRegion q).inter
    (measurableSet_image_payoffMap q (isCompact_Icc.prod isCompact_Icc)))
    ((continuous_parabola q).max (continuous_lineAC q)) (continuous_upperPD q) (by norm_num)
  · intro x hx y hy
    simp only [mem_Ioo, max_lt_iff, lt_min_iff, upperPD] at hy
    exact ⟨⟨hx.1, hx.2, hy.1.1, hy.2.1⟩,
      (mem_image_Icc_PD hq hq1 (p := (x, y)) hx.2.le).2 ⟨hy.1.2.le, hy.2.2.le⟩⟩
  · rintro x hx y ⟨hD, hK⟩
    rw [mem_image_Icc_PD hq hq1 (p := (x, y)) hx.2.le] at hK
    exact ⟨max_le hD.2.2.1.le hK.1, le_min hD.2.2.2.le hK.2⟩
  · intro x hx
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hD
    exact absurd ⟨hD.1.le, hD.2.1.le⟩ hx

end Areas

/-! ### Equilibrium counts in the coordinates `(X, Y)` -/

section Counts

-- The region `D` without its bound `-1 < x`.
private def parabolicRegion (q : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < 0 ∧ -p.1 ^ 2 / (4 * q) - q < p.2 ∧ p.2 < -q}

-- In the coordinates `(X, Y) = payoffMap q (T - 1, S)`, `X = xTerm T S q` and
-- `Y = cTerm T S q - q`.
private theorem payoffMap_shift_fst (q T S : ℝ) : (payoffMap q (T - 1, S)).1 = xTerm T S q := by
  rw [payoffMap_apply]; rfl

private theorem payoffMap_shift_snd (q T S : ℝ) :
    (payoffMap q (T - 1, S)).2 = cTerm T S q - q := by
  rw [payoffMap_apply]; unfold cTerm; ring

private theorem cTerm_eq' (T S q : ℝ) : cTerm T S q = q * T + (1 - q) * S := by
  unfold cTerm; ring

private theorem delta_eq' (T S q : ℝ) : delta T S q =
    ((1 - q) * (T - 1) + q * S) ^ 2 + 4 * q * (q * T + (1 - q) * S) := by
  unfold delta xTerm; rw [cTerm_eq']

-- Three equilibria for `q > 0` (`c < 0`, `X < 0` and `Δ > 0`, by `numEquilibria_eq_three_iff`)
-- means that `(X, Y)` lies in the parabolic region.
private theorem numEquilibria_eq_three_iff_mem_parabolicRegion {q : ℝ} (hq : 0 < q) (T S : ℝ) :
    numEquilibria T S q = 3 ↔ payoffMap q (T - 1, S) ∈ parabolicRegion q := by
  rw [numEquilibria_eq_three_iff hq]
  simp only [parabolicRegion, mem_ofPred_eq, payoffMap_shift_fst, payoffMap_shift_snd, delta]
  have h4q : (0 : ℝ) < 4 * q := by positivity
  constructor
  · rintro ⟨hc, hX, hΔ⟩
    refine ⟨hX, ?_, by linarith⟩
    have : -xTerm T S q ^ 2 / (4 * q) < cTerm T S q := by
      rw [div_lt_iff₀ h4q]; linarith
    linarith
  · rintro ⟨hX, hΔ, hc⟩
    have : -xTerm T S q ^ 2 / (4 * q) < cTerm T S q := by linarith
    rw [div_lt_iff₀ h4q] at this
    exact ⟨by linarith, hX, by linarith⟩

-- Two equilibria when `c > 0`.
private theorem numEquilibria_eq_two_of_pos {q : ℝ} (hq : 0 < q) {T S : ℝ}
    (h : 0 < q * T + (1 - q) * S) : numEquilibria T S q = 2 := by
  rw [numEquilibria_eq hq, ite_eq_left (by rw [cTerm_eq']; exact h)]

-- Two equilibria only when `c > 0`, `c = 0` or `Δ = 0`.
private theorem pos_or_of_numEquilibria_eq_two {q : ℝ} (hq : 0 < q) {T S : ℝ}
    (h : numEquilibria T S q = 2) :
    0 < q * T + (1 - q) * S ∨ q * T + (1 - q) * S = 0 ∨
      ((1 - q) * (T - 1) + q * S) ^ 2 + 4 * q * (q * T + (1 - q) * S) = 0 := by
  rw [← delta_eq', ← cTerm_eq']
  rcases lt_trichotomy 0 (cTerm T S q) with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1.symm)
  · right; right
    rw [numEquilibria_eq hq, ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne] at h
    by_cases h3 : xTerm T S q < 0 ∧ 0 < delta T S q
    · rw [ite_eq_left h3] at h
      omega
    · rw [ite_eq_right h3] at h
      by_cases h4 : xTerm T S q < 0 ∧ delta T S q = 0
      · exact h4.2
      · rw [ite_eq_right h4] at h
        omega

end Counts

/-! ### From probabilities to areas -/

section Reduction

-- The mass of the payoff pairs with `k` equilibria under the normalized Lebesgue measure on `R`.
private def probOn (R : Set (ℝ × ℝ)) (q : ℝ) (k : ℕ) : ℝ :=
  (volume[|R]).real {p : ℝ × ℝ | numEquilibria p.1 p.2 q = k}

private theorem volume_singleton_prod (p : ℝ × ℝ) : volume ({p} : Set (ℝ × ℝ)) = 0 := by
  rw [show ({p} : Set (ℝ × ℝ)) = {p.1} ×ˢ {p.2} by simp, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

private theorem measurableSet_numEquilibria {q : ℝ} (hq : 0 < q) (k : ℕ) :
    MeasurableSet {p : ℝ × ℝ | numEquilibria p.1 p.2 q = k} :=
  measurable_numEquilibria hq (measurableSet_singleton k)

-- Reduction to an area, for a unit rectangle `R` that is the translate of `K` by `(1, 0)`.
private theorem probOn_three_eq {q : ℝ} (hq : 0 < q) (hq1 : q < 1 / 2)
    {R K : Set (ℝ × ℝ)} (hR : MeasurableSet R) (hR1 : volume R = 1)
    (hRK : R = (fun p : ℝ × ℝ => p + (-1, 0)) ⁻¹' K) :
    probOn R q 3 = (volume (payoffMap q '' K ∩ parabolicRegion q)).toReal / (1 - 2 * q) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    Measure.prod.instIsAddRightInvariant
  have h2 : 0 < 1 - 2 * q := by linarith
  unfold probOn
  rw [measureReal_def, cond_apply hR, hR1, inv_one, one_mul]
  have hE : R ∩ {p : ℝ × ℝ | numEquilibria p.1 p.2 q = 3} =
      (fun p : ℝ × ℝ => p + (-1, 0)) ⁻¹' (K ∩ payoffMap q ⁻¹' parabolicRegion q) := by
    rw [hRK]
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq,
      numEquilibria_eq_three_iff_mem_parabolicRegion hq]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;>
      · convert h2 using 2; ext <;> simp; ring
  rw [hE, measure_preimage_add_right]
  have himg := Measure.addHaar_image_linearMap volume (payoffMap q)
    (K ∩ payoffMap q ⁻¹' parabolicRegion q)
  rw [image_inter_preimage, det_payoffMap, abs_of_pos h2] at himg
  rw [himg, ENNReal.toReal_mul, ENNReal.toReal_ofReal h2.le]
  field_simp

end Reduction

/-! ### Probabilities of three equilibria -/

section ThreeEquilibria

open ProbabilityTheory

variable {q : ℝ}

private theorem integral_SH_eq (hq : 0 < q) (hq1 : q < 1 / 2) :
    ∫ x in (-1 : ℝ)..0, max (upperSH q x - max (parabola q x) (lowerSH q x)) 0 =
      (1 - 2 * q) * (2 - 3 * q) / (2 * (1 - q)) -
        ∫ x in (-1 : ℝ)..0, max (parabola q x - lowerSH q x) 0 := by
  rw [← integral_polygonSH hq hq1]
  have i1 : IntervalIntegrable (fun x => max (upperSH q x - lowerSH q x) 0) volume (-1) 0 :=
    (((continuous_upperSH q).sub (continuous_lowerSH q)).max
      continuous_const).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => max (parabola q x - lowerSH q x) 0) volume (-1) 0 :=
    (((continuous_parabola q).sub (continuous_lowerSH q)).max
      continuous_const).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub i1 i2]
  congr 1
  ext x
  rw [max_sub_max_eq, min_eq_right]
  exact le_min (le_min (parabola_le_neg hq x) (parabola_le_lineAB hq x))
    (parabola_le_lineBO hq hq1 x)

private theorem real_volume_inter_stagHuntQuadrilateral (hq : 0 < q) (hq1 : q < 1 / 2) :
    volume.real (threeEquilibriaRegion q ∩ stagHuntQuadrilateral q) =
      (1 - 2 * q) * (2 - 3 * q) / (2 * (1 - q)) -
        ∫ x in (-1 : ℝ)..0, max (parabola q x - lowerSH q x) 0 := by
  rw [measureReal_def, volume_inter_stagHuntQuadrilateral hq hq1, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg (by norm_num) (fun x _ => le_max_right _ _))]
  exact integral_SH_eq hq hq1

private theorem integral_PD_eq (q : ℝ) :
    ∫ x in (-1 : ℝ)..0, max (upperPD q x - max (parabola q x) (lineAC q x)) 0 =
      (∫ x in (-1 : ℝ)..0, max (upperPD q x - lineAC q x) 0) -
        ∫ x in (-1 : ℝ)..0, max (min (upperPD q x) (parabola q x) - lineAC q x) 0 := by
  have i1 : IntervalIntegrable (fun x => max (upperPD q x - lineAC q x) 0) volume (-1) 0 :=
    (((continuous_upperPD q).sub (continuous_lineAC q)).max continuous_const).intervalIntegrable _ _
  have i2 : IntervalIntegrable
      (fun x => max (min (upperPD q x) (parabola q x) - lineAC q x) 0) volume
      (-1) 0 :=
    ((((continuous_upperPD q).min (continuous_parabola q)).sub (continuous_lineAC q)).max
      continuous_const).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub i1 i2]
  congr 1
  ext x
  rw [max_sub_max_eq]

private theorem real_volume_inter_prisonersDilemmaTriangle (hq : 0 < q) (hq1 : q < 1 / 2) :
    volume.real (threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q) =
      (∫ x in (-1 : ℝ)..0, max (upperPD q x - lineAC q x) 0) -
        ∫ x in (-1 : ℝ)..0, max (min (upperPD q x) (parabola q x) - lineAC q x) 0 := by
  rw [measureReal_def, volume_inter_prisonersDilemmaTriangle hq hq1, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg (by norm_num) (fun x _ => le_max_right _ _))]
  exact integral_PD_eq q

-- The bound behind `p₃^PD ≤ q / (2 (1 - q))`: `D ∩ D₂` lies in `D₂`, of area
-- `q (1 - 2 q) / (2 (1 - q))`.
private theorem real_volume_inter_prisonersDilemmaTriangle_le (hq : 0 < q) (hq1 : q < 1 / 2) :
    volume.real (threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q) ≤
      q * (1 - 2 * q) / (2 * (1 - q)) := by
  rw [measureReal_def, volume_inter_prisonersDilemmaTriangle hq hq1,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (by norm_num)
      (fun x _ => le_max_right _ _))]
  have h1 : 0 < 1 - q := by linarith
  have hc : Continuous fun x => max (lineCO q x - lineAC q x) 0 :=
    ((continuous_lineCO q).sub (continuous_lineAC q)).max continuous_const
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => max (lineCO q x - lineAC q x) 0) volume a b :=
    fun a b => hc.intervalIntegrable a b
  calc ∫ x in (-1 : ℝ)..0, max (upperPD q x - max (parabola q x) (lineAC q x)) 0
      ≤ ∫ x in (-1 : ℝ)..0, max (lineCO q x - lineAC q x) 0 := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          ((((continuous_upperPD q).sub ((continuous_parabola q).max (continuous_lineAC q))).max
            continuous_const).intervalIntegrable _ _) (hi _ _)
        intro x _
        change max (upperPD q x - max (parabola q x) (lineAC q x)) 0 ≤
          max (lineCO q x - lineAC q x) 0
        apply max_le_max_right
        have : upperPD q x ≤ lineCO q x := min_le_right _ _
        have : lineAC q x ≤ max (parabola q x) (lineAC q x) := le_max_right _ _
        linarith
    _ = q * (1 - 2 * q) / (2 * (1 - q)) := by
        have p1 : ∫ x in (-1 : ℝ)..(-q), max (lineCO q x - lineAC q x) 0 = 0 :=
          integral_eq_zero_of_eqOn (by linarith) (fun x hx => max_eq_right
            (by linarith [lineCO_le_lineAC hq hq1 hx.2]))
        have p2 := integral_eq_quadratic (φ := fun x => max (lineCO q x - lineAC q x) 0)
          (by linarith : -q ≤ (0 : ℝ)) (fun x hx => by
            rw [max_eq_left (by linarith [lineAC_le_lineCO hq hq1 hx.1]),
              lineCO_sub_lineAC_quad hq hq1])
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-q)) (hi _ 0), p1, p2]
        field_simp
        ring

private theorem volume_stagHuntRect : volume (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; norm_num

private theorem volume_prisonersDilemmaRect : volume (Icc (1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 0) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; norm_num

private theorem stagHuntRect_eq : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0 =
    (fun p : ℝ × ℝ => p + (-1, 0)) ⁻¹' (Icc (-1) 0 ×ˢ Icc (-1) 0) := by
  ext ⟨T, S⟩
  simp only [mem_prod, mem_Icc, mem_preimage, Prod.mk_add_mk, add_zero]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

private theorem prisonersDilemmaRect_eq : Icc (1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 0 =
    (fun p : ℝ × ℝ => p + (-1, 0)) ⁻¹' (Icc 0 1 ×ˢ Icc (-1) 0) := by
  ext ⟨T, S⟩
  simp only [mem_prod, mem_Icc, mem_preimage, Prod.mk_add_mk, add_zero]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

private theorem volume_stagHuntQuadrilateral_inter_parabolic (hq : 0 < q) (hq1 : q < 1 / 2) :
    volume (payoffMap q '' (Icc (-1) 0 ×ˢ Icc (-1) 0) ∩ parabolicRegion q) =
      volume (threeEquilibriaRegion q ∩ stagHuntQuadrilateral q) := by
  rw [stagHuntQuadrilateral_eq]
  apply le_antisymm
  · calc volume (payoffMap q '' (Icc (-1) 0 ×ˢ Icc (-1) 0) ∩ parabolicRegion q)
        ≤ volume ((threeEquilibriaRegion q ∩ payoffMap q '' (Icc (-1) 0 ×ˢ Icc (-1) 0)) ∪
            {((-1 : ℝ), (-1 : ℝ))}) := by
          apply measure_mono
          rintro p ⟨⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩, hP⟩
          have hP' := hP
          rw [payoffMap_apply] at hP ⊢
          simp only [parabolicRegion, mem_ofPred_eq] at hP
          rcases eq_or_lt_of_le (show -1 ≤ (1 - q) * u + q * v by nlinarith) with h | h
          · right
            have hu : u = -1 := by nlinarith
            have hv : v = -1 := by nlinarith
            subst hu hv
            simp only [mem_singleton_iff, Prod.mk.injEq]
            constructor <;> ring
          · left
            refine ⟨⟨h, hP.1, hP.2.1, hP.2.2⟩, ⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, ?_⟩
            rw [payoffMap_apply]
      _ ≤ volume (threeEquilibriaRegion q ∩ payoffMap q '' (Icc (-1) 0 ×ˢ Icc (-1) 0)) +
            volume ({((-1 : ℝ), (-1 : ℝ))} : Set (ℝ × ℝ)) := measure_union_le _ _
      _ = _ := by rw [volume_singleton_prod, add_zero]
  · apply measure_mono
    rintro p ⟨hD, hK⟩
    exact ⟨hK, hD.2.1, hD.2.2.1, hD.2.2.2⟩

private theorem prisonersDilemmaImage_inter_parabolic (hq : 0 < q) (hq1 : q < 1 / 2) :
    payoffMap q '' (Icc 0 1 ×ˢ Icc (-1) 0) ∩ parabolicRegion q =
      threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q := by
  rw [threeEquilibriaRegion_inter_triangle hq hq1]
  ext p
  constructor
  · rintro ⟨hK, hP⟩
    obtain ⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩ := hK
    refine ⟨⟨?_, hP.1, hP.2.1, hP.2.2⟩, ⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩
    rw [payoffMap_apply]
    simp only at hu0 hv0 ⊢
    nlinarith
  · rintro ⟨hD, hK⟩
    exact ⟨hK, hD.2.1, hD.2.2.1, hD.2.2.2⟩

private theorem probThree_stagHunt (hq : 0 < q) (hq1 : q < 1 / 2) :
    probOn (Icc 0 1 ×ˢ Icc (-1) 0) q 3 =
      volume.real (threeEquilibriaRegion q ∩ stagHuntQuadrilateral q) / (1 - 2 * q) := by
  rw [probOn_three_eq hq hq1 (measurableSet_Icc.prod measurableSet_Icc)
    volume_stagHuntRect stagHuntRect_eq, volume_stagHuntQuadrilateral_inter_parabolic hq hq1,
    measureReal_def]

private theorem probThree_prisonersDilemma (hq : 0 < q) (hq1 : q < 1 / 2) :
    probOn (Icc 1 2 ×ˢ Icc (-1) 0) q 3 =
      volume.real (threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q) / (1 - 2 * q) := by
  rw [probOn_three_eq hq hq1 (measurableSet_Icc.prod measurableSet_Icc)
    volume_prisonersDilemmaRect prisonersDilemmaRect_eq,
    prisonersDilemmaImage_inter_parabolic hq hq1, measureReal_def]

private theorem quad_iff (hq : 0 < q) (hq1 : q < 1 / 2) :
    q ≤ (3 - √5) / 2 ↔ 0 ≤ q ^ 2 - 3 * q + 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have hfac : q ^ 2 - 3 * q + 1 = (q - (3 - √5) / 2) * (q - (3 + √5) / 2) := by
    linear_combination (1 / 4) * h5
  rw [hfac]
  constructor
  · intro h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)
  · intro h
    by_contra hc
    rw [not_le] at hc
    have : (q - (3 - √5) / 2) * (q - (3 + √5) / 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
    linarith

end ThreeEquilibria

/-! ### Two equilibria, and no mutation -/

section TwoEquilibria

open ProbabilityTheory

variable {q : ℝ}

private theorem finite_quadratic_roots {a b c : ℝ} (ha : a ≠ 0) :
    {x : ℝ | a * x ^ 2 + b * x + c = 0}.Finite := by
  rcases Set.eq_empty_or_nonempty {x : ℝ | a * x ^ 2 + b * x + c = 0} with h | ⟨x₀, hx₀⟩
  · rw [h]; exact Set.finite_empty
  · apply (Set.toFinite {x₀, -b / a - x₀}).subset
    intro x hx
    simp only [mem_ofPred_eq] at hx hx₀
    have : (x - x₀) * (a * (x + x₀) + b) = 0 := by linear_combination hx - hx₀
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · right
      simp only [mem_singleton_iff]
      field_simp
      linarith

private theorem volume_eq_zero_of_sections {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (h : ∀ x, (Prod.mk x ⁻¹' E).Finite) : volume E = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hE]
  simp [(h _).measure_zero]

private theorem volume_exceptional (hq : 0 < q) (hq1 : q < 1) :
    volume ({p : ℝ × ℝ | q * p.1 + (1 - q) * p.2 = 0} ∪
      {p : ℝ × ℝ | ((1 - q) * (p.1 - 1) + q * p.2) ^ 2 + 4 * q * (q * p.1 + (1 - q) * p.2) = 0})
      = 0 := by
  apply measure_union_null
  · apply volume_eq_zero_of_sections
    · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
    · intro x
      have h1 : 1 - q ≠ 0 := by linarith
      apply (Set.finite_singleton (-q * x / (1 - q))).subset
      intro y hy
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff] at hy ⊢
      field_simp
      linarith
  · apply volume_eq_zero_of_sections
    · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
    · intro x
      convert finite_quadratic_roots (a := q ^ 2) (b := 2 * q * (1 - q) * (x - 1) + 4 * q * (1 - q))
        (c := (1 - q) ^ 2 * (x - 1) ^ 2 + 4 * q ^ 2 * x) (by positivity) using 1
      ext y
      simp only [mem_preimage, mem_ofPred_eq]
      constructor <;> intro h <;> linear_combination h

-- On a rectangle of area `1`, `p₂` is the area of `{c > 0}`: the two events differ by a null set.
private theorem real_cond_numEquilibria_two {R : Set (ℝ × ℝ)} (hq : 0 < q) (hq1 : q < 1)
    (hR : MeasurableSet R) (hR1 : volume R = 1) :
    probOn R q 2 =
      (volume (R ∩ {p : ℝ × ℝ | 0 < q * p.1 + (1 - q) * p.2})).toReal := by
  unfold probOn
  rw [measureReal_def, cond_apply hR, hR1, inv_one, one_mul]
  congr 1
  apply measure_congr
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ (volume_exceptional hq hq1)
    rintro p ⟨⟨hR, h2⟩, hn⟩
    rcases pos_or_of_numEquilibria_eq_two hq h2 with h | h | h
    · exact absurd ⟨hR, h⟩ hn
    · exact Or.inl h
    · exact Or.inr h
  · rw [Set.sdiff_eq_empty.mpr, measure_empty]
    rintro p ⟨hR, h⟩
    exact ⟨hR, numEquilibria_eq_two_of_pos hq h⟩

private theorem measurableSet_pos_c (q : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 < q * p.1 + (1 - q) * p.2} :=
  measurableSet_lt measurable_const (by fun_prop)

-- The area of `{c > 0}` in a rectangle `[a, b] × [-1, 0]`.
private theorem volume_rect_inter_pos {a b : ℝ} (hq1 : q < 1) (hab : a ≤ b) :
    volume (Icc a b ×ˢ Icc (-1) 0 ∩ {p : ℝ × ℝ | 0 < q * p.1 + (1 - q) * p.2}) =
      ENNReal.ofReal (∫ x in a..b, max (0 - max (-1) (-q * x / (1 - q))) 0) := by
  have h1 : 0 < 1 - q := by linarith
  apply volume_eq_ofReal_intervalIntegral_of_sections
    ((measurableSet_Icc.prod measurableSet_Icc).inter (measurableSet_pos_c q))
    (continuous_const.max (by fun_prop)) continuous_const hab
  · intro x hx y hy
    simp only [mem_Ioo, max_lt_iff] at hy
    refine ⟨⟨Ioo_subset_Icc_self hx, ⟨hy.1.1.le, hy.2.le⟩⟩, ?_⟩
    have := hy.1.2
    rw [div_lt_iff₀ h1] at this
    simp only [mem_ofPred_eq]
    linarith
  · intro x hx y hy
    obtain ⟨⟨_, hy1, hy2⟩, hy3⟩ := hy
    simp only [mem_ofPred_eq] at hy3
    refine ⟨max_le hy1 ?_, hy2⟩
    rw [div_le_iff₀ h1]
    linarith
  · intro x hx
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false, not_and]
    intro h; exact absurd h.1 hx

-- The area of `{c > 0}` in a rectangle `[a, b] × [0, 1]` with `0 ≤ a`.
private theorem volume_rect_inter_pos' {a b : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    volume (Icc a b ×ˢ Icc 0 1 ∩ {p : ℝ × ℝ | 0 < q * p.1 + (1 - q) * p.2}) =
      ENNReal.ofReal (b - a) := by
  have h1 : 0 < 1 - q := by linarith
  rw [volume_eq_ofReal_intervalIntegral_of_sections (f := fun _ => 0) (g := fun _ => 1)
    ((measurableSet_Icc.prod measurableSet_Icc).inter (measurableSet_pos_c q))
    continuous_const continuous_const hab]
  · simp
  · intro x hx y hy
    refine ⟨⟨Ioo_subset_Icc_self hx, ⟨hy.1.le, hy.2.le⟩⟩, ?_⟩
    simp only [mem_ofPred_eq]
    nlinarith [hy.1, hx.1]
  · intro x hx y hy
    exact hy.1.2
  · intro x hx
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false, not_and]
    intro h; exact absurd h.1 hx

private theorem probTwo_stagHunt (hq : 0 < q) (hq1 : q ≤ 1 / 2) :
    probOn (Icc 0 1 ×ˢ Icc (-1) 0) q 2 = q / (2 * (1 - q)) := by
  have h1 : 0 < 1 - q := by linarith
  rw [real_cond_numEquilibria_two hq (by linarith) (measurableSet_Icc.prod measurableSet_Icc)
    volume_stagHuntRect, volume_rect_inter_pos (by linarith) zero_le_one,
    integral_eq_quadratic (α := 0) (β := q / (1 - q)) (γ := 0) zero_le_one (fun x hx => by
      have : -1 ≤ -q * x / (1 - q) := by
        rw [le_div_iff₀ h1]; nlinarith [hx.1, hx.2]
      rw [max_eq_right this, max_eq_left (by
        have : -q * x / (1 - q) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1]) h1.le
        linarith)]
      field_simp; ring),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp; ring

private theorem probTwo_prisonersDilemma_of_le (hq : 0 < q) (hq1 : q ≤ 1 / 3) :
    probOn (Icc 1 2 ×ˢ Icc (-1) 0) q 2 = 3 * q / (2 * (1 - q)) := by
  have h1 : 0 < 1 - q := by linarith
  rw [real_cond_numEquilibria_two hq (by linarith) (measurableSet_Icc.prod measurableSet_Icc)
    volume_prisonersDilemmaRect, volume_rect_inter_pos (by linarith) one_le_two,
    integral_eq_quadratic (α := 0) (β := q / (1 - q)) (γ := 0) one_le_two (fun x hx => by
      have : -1 ≤ -q * x / (1 - q) := by
        rw [le_div_iff₀ h1]; nlinarith [hx.1, hx.2]
      rw [max_eq_right this, max_eq_left (by
        have : -q * x / (1 - q) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1]) h1.le
        linarith)]
      field_simp; ring),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp; ring

private theorem probTwo_prisonersDilemma_of_ge (hq : 1 / 3 ≤ q) (hq1 : q ≤ 1 / 2) :
    probOn (Icc 1 2 ×ˢ Icc (-1) 0) q 2 = 3 - 1 / (2 * q * (1 - q)) := by
  have hq0 : 0 < q := by linarith
  have h1 : 0 < 1 - q := by linarith
  have hT1 : 1 ≤ (1 - q) / q := by rw [le_div_iff₀ hq0]; linarith
  have hT2 : (1 - q) / q ≤ 2 := by rw [div_le_iff₀ hq0]; linarith
  have hc : Continuous fun x : ℝ => max (0 - max (-1) (-q * x / (1 - q))) 0 := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => max (0 - max (-1) (-q * x / (1 - q))) 0)
      volume a b := fun a b => hc.intervalIntegrable a b
  have p1 := integral_eq_quadratic (φ := fun x : ℝ => max (0 - max (-1) (-q * x / (1 - q))) 0)
    (α := 0) (β := q / (1 - q)) (γ := 0) hT1 (fun x hx => by
      have : -1 ≤ -q * x / (1 - q) := by
        rw [le_div_iff₀ h1]
        have := hx.2
        rw [le_div_iff₀ hq0] at this
        nlinarith
      rw [max_eq_right this, max_eq_left (by
        have : -q * x / (1 - q) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1]) h1.le
        linarith)]
      field_simp; ring)
  have p2 := integral_eq_quadratic (φ := fun x : ℝ => max (0 - max (-1) (-q * x / (1 - q))) 0)
    (α := 0) (β := 0) (γ := 1) hT2 (fun x hx => by
      have : -q * x / (1 - q) ≤ -1 := by
        rw [div_le_iff₀ h1]
        have := hx.1
        rw [div_le_iff₀ hq0] at this
        nlinarith
      rw [max_eq_left this, max_eq_left (by norm_num)]
      ring)
  rw [real_cond_numEquilibria_two hq0 (by linarith) (measurableSet_Icc.prod measurableSet_Icc)
    volume_prisonersDilemmaRect, volume_rect_inter_pos (by linarith) one_le_two,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 1 ((1 - q) / q)) (hi _ 2), p1, p2,
    ENNReal.toReal_ofReal]
  · field_simp; ring
  · rw [← p1, ← p2]
    exact add_nonneg (intervalIntegral.integral_nonneg hT1 (fun _ _ => le_max_right _ _))
      (intervalIntegral.integral_nonneg hT2 (fun _ _ => le_max_right _ _))

private theorem probTwo_snowdrift (hq : 0 < q) (hq1 : q ≤ 1 / 2) :
    probOn (Icc 1 2 ×ˢ Icc 0 1) q 2 = 1 := by
  rw [real_cond_numEquilibria_two hq (by linarith) (measurableSet_Icc.prod measurableSet_Icc)
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; norm_num),
    volume_rect_inter_pos' hq (by linarith) zero_le_one one_le_two]
  norm_num

private theorem probTwo_harmony (hq : 0 < q) (hq1 : q ≤ 1 / 2) :
    probOn (Icc 0 1 ×ˢ Icc 0 1) q 2 = 1 := by
  rw [real_cond_numEquilibria_two hq (by linarith) (measurableSet_Icc.prod measurableSet_Icc)
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num),
    volume_rect_inter_pos' hq (by linarith) le_rfl zero_le_one]
  norm_num

-- Without mutation, `ẋ = x (x - 1) ((T + S - 1) x - S)`.
private theorem field_zero (T S x : ℝ) :
    replicatorMutatorField (payoff T S).mulVec (mutation 0) ![x, 1 - x] 0 =
      x * (x - 1) * ((T + S - 1) * x - S) := by
  rw [replicatorMutatorField_zero]; ring

private theorem mem_equilibria_zero_iff {T S x : ℝ} :
    x ∈ equilibria T S 0 ↔ x ∈ Icc 0 1 ∧ x * (x - 1) * ((T + S - 1) * x - S) = 0 := by
  rw [mem_equilibria_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linear_combination h2⟩

private theorem numEquilibria_zero_eq_three {T S : ℝ} (h : (1 < T ∧ 0 < S ∧ S < 1) ∨
    (0 < T ∧ T < 1 ∧ S < 0)) : numEquilibria T S 0 = 3 := by
  have hd : T + S - 1 ≠ 0 := by rcases h with h | h <;> intro h' <;> linarith
  have hx1 : 0 < S / (T + S - 1) ∧ S / (T + S - 1) < 1 := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨div_pos h2 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg h3 (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  have : equilibria T S 0 = {0, S / (T + S - 1), 1} := by
    ext x
    simp only [mem_equilibria_zero_iff, mem_Icc, mem_insert_iff, mem_singleton_iff,
      mul_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨_, (h | h) | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · right; left; field_simp; linarith
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨le_rfl, zero_le_one⟩, Or.inl (Or.inl rfl)⟩
      · exact ⟨⟨hx1.1.le, hx1.2.le⟩, Or.inr (by field_simp)⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, Or.inl (Or.inr rfl)⟩
  rw [numEquilibria, this, Set.ncard_insert_of_notMem, Set.ncard_pair]
  · exact ne_of_lt hx1.2
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨ne_of_lt hx1.1, zero_ne_one⟩

private theorem numEquilibria_zero_eq_two {T S : ℝ} (h : (1 < T ∧ S < 0) ∨ (T < 1 ∧ 0 < S)) :
    numEquilibria T S 0 = 2 := by
  have hS : S ≠ 0 := by rcases h with h | h <;> intro h' <;> linarith
  have : equilibria T S 0 = {0, 1} := by
    ext x
    simp only [mem_equilibria_zero_iff, mem_Icc, mem_insert_iff, mem_singleton_iff,
      mul_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, (h' | h') | h'⟩
      · exact Or.inl h'
      · exact Or.inr h'
      · exfalso
        rcases eq_or_lt_of_le hx0 with rfl | hx0'
        · simp at h'; exact hS h'.symm
        rcases eq_or_lt_of_le hx1 with rfl | hx1'
        · rcases h with h | h <;> linarith
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · nlinarith
        · nlinarith
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, zero_le_one⟩, Or.inl (Or.inl rfl)⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, Or.inl (Or.inr rfl)⟩
  rw [numEquilibria, this, Set.ncard_pair zero_ne_one]

-- Without mutation and for `T + S ≠ 1`, the roots of `ẋ` are `0`, `1` and `S / (T + S - 1)`.
private theorem roots_zero {T S x : ℝ} (h : T + S ≠ 1) :
    replicatorMutatorField (payoff T S).mulVec (mutation 0) ![x, 1 - x] 0 = 0 ↔
      x = 0 ∨ x = 1 ∨ x = S / (T + S - 1) := by
  have hd : T + S - 1 ≠ 0 := sub_ne_zero.mpr h
  rw [field_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_div_iff hd]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by linear_combination h2))
  · rintro (h0 | h1 | h2)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (by linear_combination h2)

private theorem zero_mem_equilibria (T S q : ℝ) : (0 : ℝ) ∈ equilibria T S q := by
  rw [mem_equilibria_iff]
  exact ⟨⟨le_rfl, zero_le_one⟩, by ring⟩

-- Without mutation and unless `T = 1` and `S = 0` (where `ẋ = 0`), the equilibria lie in
-- `{0, 1, S / (T + S - 1)}`, so there are one, two or three.
private theorem numEquilibria_zero_mem {T S : ℝ} (h : T ≠ 1 ∨ S ≠ 0) :
    numEquilibria T S 0 = 1 ∨ numEquilibria T S 0 = 2 ∨ numEquilibria T S 0 = 3 := by
  have hsub : equilibria T S 0 ⊆ {0, 1, S / (T + S - 1)} := by
    intro x hx
    rw [mem_equilibria_zero_iff] at hx
    obtain ⟨-, hx⟩ := hx
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases mul_eq_zero.mp hx with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl (by linarith))
    · right; right
      by_cases hd : T + S - 1 = 0
      · exfalso
        rw [hd, zero_mul, zero_sub, neg_eq_zero] at h2
        rcases h with hT | hS
        · exact hT (by linarith)
        · exact hS h2
      · rw [eq_div_iff hd]
        linear_combination h2
  have hfin : (equilibria T S 0).Finite := (Set.toFinite _).subset hsub
  have hle : numEquilibria T S 0 ≤ 3 := by
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_insert_le _ _).trans ?_
    have := Set.ncard_insert_le (1 : ℝ) {S / (T + S - 1)}
    rw [Set.ncard_singleton] at this
    omega
  have hpos : 0 < numEquilibria T S 0 :=
    (Set.ncard_pos hfin).mpr ⟨0, zero_mem_equilibria T S 0⟩
  omega

private theorem volume_payoffRectangle (G : SocialDilemma) : volume (payoffRectangle G) = 1 := by
  cases G <;> simp only [payoffRectangle] <;>
    rw [Measure.volume_eq_prod, Measure.prod_prod] <;> simp only [Real.volume_Icc] <;> norm_num

-- `p₁ = 1 - p₂ - p₃` on a rectangle of area `1`.
private theorem probOn_one_eq {R : Set (ℝ × ℝ)} (hq : 0 < q) (hR1 : volume R = 1) :
    probOn R q 1 = 1 - probOn R q 2 - probOn R q 3 := by
  have : IsProbabilityMeasure (volume[|R]) :=
    cond_isProbabilityMeasure_of_finite (by rw [hR1]; exact one_ne_zero)
      (by rw [hR1]; exact ENNReal.one_ne_top)
  have hm := measurableSet_numEquilibria hq
  have hu : {p : ℝ × ℝ | numEquilibria p.1 p.2 q = 1} =
      ({p : ℝ × ℝ | numEquilibria p.1 p.2 q = 2} ∪
        {p : ℝ × ℝ | numEquilibria p.1 p.2 q = 3})ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or]
    rcases numEquilibria_mem hq p.1 p.2 with h | h | h <;> simp [h]
  unfold probOn
  rw [hu, probReal_compl_eq_one_sub ((hm 2).union (hm 3)), measureReal_union _ (hm 3)]
  · ring
  · rw [Set.disjoint_left]
    intro p hp hp'
    simp only [mem_ofPred_eq] at hp hp'
    omega

-- When `p₂ = 1`, also `p₁ = p₃ = 0`, as `p₁ = 1 - p₂ - p₃` and both are nonnegative.
private theorem probEquilibria_one_three_eq_zero {G : SocialDilemma} (hq : 0 < q)
    (h2 : probEquilibria G q 2 = 1) : probEquilibria G q 1 = 0 ∧ probEquilibria G q 3 = 0 := by
  have h : probEquilibria G q 1 = 1 - probEquilibria G q 2 - probEquilibria G q 3 :=
    probOn_one_eq hq (volume_payoffRectangle G)
  have h1 : 0 ≤ probEquilibria G q 1 := measureReal_nonneg
  have h3 : 0 ≤ probEquilibria G q 3 := measureReal_nonneg
  constructor <;> linarith

end TwoEquilibria

private theorem probThree_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (probOn (Icc 0 1 ×ˢ Icc (-1) 0) q 3 =
        volume.real (threeEquilibriaRegion q ∩ stagHuntQuadrilateral q) / (1 - 2 * q) ∧
      (4 / 9 < q → probOn (Icc 0 1 ×ˢ Icc (-1) 0) q 3 =
        1 - q / (2 * (1 - q)) - 8 * √q * (1 - 2 * q) ^ 2 / (3 * (1 - q) ^ 3)) ∧
      (q ≤ 4 / 9 → probOn (Icc 0 1 ×ˢ Icc (-1) 0) q 3 =
        1 - q / (2 * (1 - q)) - 1 / (1 - 2 * q) *
          ((3 * √q + 2) ^ 2 * √q * (5 * (q * √q) + 3 * q ^ 2 - 9 * q - 3 * √q + 4) /
              (12 * (√q + 1) ^ 3) +
            (-27 * q ^ 3 - 18 * q ^ 2 - 32 * √(1 - 2 * q) * q + 48 * q + 16 * √(1 - 2 * q) - 16) /
              (12 * q)))) ∧
    (probOn (Icc 1 2 ×ˢ Icc (-1) 0) q 3 =
        volume.real (threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q) / (1 - 2 * q) ∧
      (4 / 9 < q → probOn (Icc 1 2 ×ˢ Icc (-1) 0) q 3 =
        (1 - 2 * q) ^ 2 / (2 * q * (1 - q))) ∧
      ((3 - √5) / 2 < q → q ≤ 4 / 9 → probOn (Icc 1 2 ×ˢ Icc (-1) 0) q 3 =
        (-16 * (√(1 - 2 * q) - 1) * (q * √q) + 2 * (q ^ 2 * √q) + 15 * q ^ 3 +
            (8 * √(1 - 2 * q) - 25) * q ^ 2 + q - 8 * √(1 - 2 * q) +
            2 * √q * (8 * √(1 - 2 * q) - 5) + 5) /
          (6 * (√q - 1) ^ 3 * (q * √q + q))) ∧
      (q ≤ (3 - √5) / 2 → probOn (Icc 1 2 ×ˢ Icc (-1) 0) q 3 =
        1 / (1 - 2 * q) *
          (-(2 * (q ^ 3 + 3 * q ^ 2 + (4 * √(1 - 2 * q) - 6) * q - 2 * √(1 - 2 * q) + 2)) /
              (3 * q) - 1 / 2 * (q ^ 3 / (1 - q)))) ∧
      probOn (Icc 1 2 ×ˢ Icc (-1) 0) q 3 ≤ q / (2 * (1 - q))) := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - 2 * q := by linarith
  have h2' : 1 - q * 2 ≠ 0 := by linarith
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq0.le
  have hr : 0 < √(1 - 2 * q) := Real.sqrt_pos.2 h2
  have hrq : √(1 - 2 * q) ^ 2 = 1 - 2 * q := Real.sq_sqrt h2.le
  rw [probThree_stagHunt hq0 hq1, probThree_prisonersDilemma hq0 hq1,
    real_volume_inter_stagHuntQuadrilateral hq0 hq1,
    real_volume_inter_prisonersDilemmaTriangle hq0 hq1]
  refine ⟨⟨rfl, fun h49 => ?_, fun h49 => ?_⟩, ⟨rfl, fun h49 => ?_, fun h35 h49 => ?_,
    fun h35 => ?_, ?_⟩⟩
  · rw [integral_curvedSH_of_lt hq0 hq1 hs hsq hr hrq h49]
    field_simp
    ring
  · rw [integral_curvedSH_of_le hq0 hq1 hs hsq hr hrq h49]
    field_simp
    ring
  · rw [integral_PD_of_lt hq0 hq1 hs hsq h49]
    field_simp
  · have h : q ^ 2 - 3 * q + 1 ≤ 0 := by
      have := (quad_iff hq0 hq1).not.mp (not_le.mpr h35)
      linarith
    rw [integral_PD_of_nonpos hq0 hq1 hs hsq hr hrq h49 h]
    field_simp
  · rw [integral_PD_of_nonneg hq0 hq1 hs hsq hr hrq ((quad_iff hq0 hq1).mp h35)]
    ring
  · rw [← real_volume_inter_prisonersDilemmaTriangle hq0 hq1]
    calc volume.real (threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q) / (1 - 2 * q)
        ≤ q * (1 - 2 * q) / (2 * (1 - q)) / (1 - 2 * q) :=
          div_le_div_of_nonneg_right (real_volume_inter_prisonersDilemmaTriangle_le hq0 hq1) h2.le
      _ = q / (2 * (1 - q)) := by field_simp

/-- **Equilibrium counts of replicator–mutator dynamics in uniformly random social dilemmas.**
For the replicator–mutator social dilemma with temptation $T$, sucker's payoff $S$ and a real
$q$ (payoffs $a_{11} = 1$, $a_{12} = S$, $a_{21} = T$, $a_{22} = 0$, mutation matrix
`mutation q`), whose equilibria (`equilibria`) are counted by `numEquilibria` with infinitely many
counted as $0$, write $p_k^G$ for `probEquilibria G q k`: the area of the set of payoffs
$(T, S)$ in the rectangle of the game $G$ with exactly $k$ equilibria, divided by the area of the
rectangle, which is the probability of exactly $k$ equilibria when $T$ and $S$ are drawn
independently and uniformly from the rectangle's sides. The rectangles are
$[1, 2] \times [-1, 0]$ for the Prisoner's Dilemma (PD), $[0, 1] \times [-1, 0]$ for the Stag Hunt
(SH), $[1, 2] \times [0, 1]$ for the Snow-Drift game (SD) and $[0, 1] \times [0, 1]$ for the
Harmony game (H). Then:

1. For all real $T$, $S$ and $q$, the right-hand side $\dot x$ of the dynamics, the first
   component of `replicatorMutatorField` in the state $(x, 1 - x)$, is
   $(T+S-1)x^3 + (1 - T - 2S + q(S - 1 - T))x^2 + (S + q(T - S))x$, and the equilibria are its
   roots in $[0, 1]$ (`replicatorMutatorField_zero` and `mem_equilibria_iff`); $x = 0$ is always
   one, and for $q \ge 0$ there are $1$, $2$ or $3$ equilibria unless $q = 0$, $T = 1$ and
   $S = 0$ (where $\dot x = 0$ for every $x$).
2. For $0 < q \le 1/2$: $p_2^{SD} = p_2^{H} = 1$ and $p_1^{SD} = p_3^{SD} = p_1^{H} = p_3^{H} = 0$,
   $p_2^{SH} = \frac{q}{2(1-q)}$, and
   $p_2^{PD} = \frac{3q}{2(1-q)}$ for $q \le 1/3$, $p_2^{PD} = 3 - \frac{1}{2q(1-q)}$ for
   $q \ge 1/3$.
3. Without mutation, $\dot x$ is $x\,[(T+S-1)x^2 + (1-T-2S)x + S] = x\,(x-1)\,((T+S-1)x - S)$,
   and for $T + S \ne 1$ its roots are exactly $0$, $1$ and $S/(T+S-1)$; every SD and SH game
   (`SocialDilemma.Ordering`) has three equilibria, every PD and H game has two, and $T = 3/2$,
   $S = 1/2$ give $\dot x = x(x - 1/2)(x - 1)$.
4. For $0 < q < 1/2$, let $D = \{(x, y) : -1 < x < 0,\ -x^2/(4q) - q < y < -q\}$
   (`threeEquilibriaRegion q`), let $D_1$ be the quadrilateral with vertices $(-1, -1)$,
   $(-(1-q), -q)$, $(0, 0)$, $(-q, -(1-q))$ (`stagHuntQuadrilateral q`, their convex hull), and let
   $D_2$ be the triangle with vertices $(-q, -(1-q))$, $(0, -(1-2q)/(1-q))$, $(0, 0)$
   (`prisonersDilemmaTriangle q`). With Area the Lebesgue measure (`volume.real`):
    * $p_3^{SH} = \mathrm{Area}(D \cap D_1)/(1-2q)$; it equals
      $1 - \frac{q}{2(1-q)} - \frac{8\sqrt{q}\,(1-2q)^2}{3(1-q)^3}$ for $4/9 < q < 1/2$, and
      $1 - \frac{q}{2(1-q)} - \frac{1}{1-2q}\Big[\frac{(3\sqrt{q}+2)^2\sqrt{q}\,(5q^{3/2} + 3q^2 -
      9q - 3\sqrt{q} + 4)}{12(\sqrt{q}+1)^3} + \frac{-27q^3 - 18q^2 - 32\sqrt{1-2q}\,q + 48q +
      16\sqrt{1-2q} - 16}{12q}\Big]$ for $0 < q \le 4/9$;
    * $p_3^{PD} = \mathrm{Area}(D \cap D_2)/(1-2q)$; it equals $\frac{(1-2q)^2}{2q(1-q)}$ for
      $4/9 < q < 1/2$,
      $\frac{-16(\sqrt{1-2q}-1)q^{3/2} + 2q^{5/2} + 15q^3 + (8\sqrt{1-2q}-25)q^2 + q -
      8\sqrt{1-2q} + 2\sqrt{q}\,(8\sqrt{1-2q}-5) + 5}{6(\sqrt{q}-1)^3(q^{3/2}+q)}$ for
      $(3-\sqrt5)/2 < q \le 4/9$, and
      $\frac{1}{1-2q}\Big[-\frac{2(q^3 + 3q^2 + (4\sqrt{1-2q}-6)q - 2\sqrt{1-2q} + 2)}{3q} -
      \frac{q^3}{2(1-q)}\Big]$ for $0 < q \le (3-\sqrt5)/2$; and in all cases
      $p_3^{PD} \le \frac{q}{2(1-q)}$.
5. In each of the four games, $p_1 = 1 - p_2 - p_3$ for $q > 0$.

Duong and Han's version: payoffs with $0 \le T \le 2$ and $-1 \le S \le 1$; items 2 and 4 for the
same ranges of $q$, except that they write the last formula for $p_3^{PD}$ for
$0 \le q \le (3-\sqrt5)/2$; the cubic and the equilibrium $x = 0$ of item 1, and the factorization
of item 3, whose roots they name $0$, $1$ and $S/(T+S-1)$ without the condition $T + S \ne 1$; and
item 5 for SH and PD with $0 < q < 1/2$. They take $q$ to be a mutation probability.

Source: M. H. Duong and T. A. Han, "Statistics of the number of equilibria in random social
dilemma evolutionary games with mutation", *Eur. Phys. J. B* 94 (2021), 171: §1.2 (the random
games and their payoff ranges), §2.2 (the cubic and $x = 0$ in item 1; the cubic without
mutation, its roots and its counts in item 3), Theorems 2, 3 and 4, Propositions 1 and 2 and
Lemma 2 (item 4), and Box 1 (item 5); preprint arXiv:2107.06025v1, where these theorems are
Theorems 1.2, 2.3 and 2.6, the propositions Propositions 2.2 and 2.4, and the lemma Lemma 2.5.
Item 2 is from M. H. Duong and T. A. Han, "On equilibrium properties of the replicator–mutator
equation in deterministic and random games", *Dyn. Games Appl.* 10 (2020), 641–663, §3.1 of the
preprint arXiv:1904.09805v2, which the 2021 paper restates as its Theorem 1 (Theorem 1.1 of
arXiv:2107.06025v1). -/
theorem probEquilibria_randomSocialDilemma :
    (∀ T S q x : ℝ,
      replicatorMutatorField (payoff T S).mulVec (mutation q) ![x, 1 - x] 0 =
        (T + S - 1) * x ^ 3 + (1 - T - 2 * S + q * (S - 1 - T)) * x ^ 2 + (S + q * (T - S)) * x ∧
      (x ∈ equilibria T S q ↔ x ∈ Icc 0 1 ∧
        (T + S - 1) * x ^ 3 + (1 - T - 2 * S + q * (S - 1 - T)) * x ^ 2 +
          (S + q * (T - S)) * x = 0)) ∧
    (∀ T S q : ℝ, 0 ∈ equilibria T S q) ∧
    (∀ T S q : ℝ, 0 ≤ q → (q ≠ 0 ∨ T ≠ 1 ∨ S ≠ 0) →
      numEquilibria T S q = 1 ∨ numEquilibria T S q = 2 ∨ numEquilibria T S q = 3) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 / 2 →
      probEquilibria .snowDrift q 2 = 1 ∧ probEquilibria .harmony q 2 = 1 ∧
      probEquilibria .snowDrift q 1 = 0 ∧ probEquilibria .snowDrift q 3 = 0 ∧
      probEquilibria .harmony q 1 = 0 ∧ probEquilibria .harmony q 3 = 0 ∧
      probEquilibria .stagHunt q 2 = q / (2 * (1 - q)) ∧
      (q ≤ 1 / 3 → probEquilibria .prisonersDilemma q 2 = 3 * q / (2 * (1 - q))) ∧
      (1 / 3 ≤ q → probEquilibria .prisonersDilemma q 2 = 3 - 1 / (2 * q * (1 - q)))) ∧
    (∀ T S x : ℝ,
      replicatorMutatorField (payoff T S).mulVec (mutation 0) ![x, 1 - x] 0 =
        x * ((T + S - 1) * x ^ 2 + (1 - T - 2 * S) * x + S) ∧
      replicatorMutatorField (payoff T S).mulVec (mutation 0) ![x, 1 - x] 0 =
        x * (x - 1) * ((T + S - 1) * x - S)) ∧
    (∀ T S x : ℝ, T + S ≠ 1 →
      (replicatorMutatorField (payoff T S).mulVec (mutation 0) ![x, 1 - x] 0 = 0 ↔
        x = 0 ∨ x = 1 ∨ x = S / (T + S - 1))) ∧
    (∀ T S : ℝ, SocialDilemma.snowDrift.Ordering T S ∨ SocialDilemma.stagHunt.Ordering T S →
      numEquilibria T S 0 = 3) ∧
    (∀ T S : ℝ, SocialDilemma.prisonersDilemma.Ordering T S ∨
      SocialDilemma.harmony.Ordering T S → numEquilibria T S 0 = 2) ∧
    (∀ x : ℝ, replicatorMutatorField (payoff (3 / 2) (1 / 2)).mulVec (mutation 0) ![x, 1 - x] 0 =
      x * (x - 1 / 2) * (x - 1)) ∧
    (∀ q : ℝ, 0 < q → q < 1 / 2 →
      (probEquilibria .stagHunt q 3 =
          volume.real (threeEquilibriaRegion q ∩ stagHuntQuadrilateral q) / (1 - 2 * q) ∧
        (4 / 9 < q → probEquilibria .stagHunt q 3 =
          1 - q / (2 * (1 - q)) - 8 * √q * (1 - 2 * q) ^ 2 / (3 * (1 - q) ^ 3)) ∧
        (q ≤ 4 / 9 → probEquilibria .stagHunt q 3 =
          1 - q / (2 * (1 - q)) - 1 / (1 - 2 * q) *
            ((3 * √q + 2) ^ 2 * √q * (5 * (q * √q) + 3 * q ^ 2 - 9 * q - 3 * √q + 4) /
                (12 * (√q + 1) ^ 3) +
              (-27 * q ^ 3 - 18 * q ^ 2 - 32 * √(1 - 2 * q) * q + 48 * q +
                  16 * √(1 - 2 * q) - 16) / (12 * q)))) ∧
      (probEquilibria .prisonersDilemma q 3 =
          volume.real (threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q) / (1 - 2 * q) ∧
        (4 / 9 < q → probEquilibria .prisonersDilemma q 3 =
          (1 - 2 * q) ^ 2 / (2 * q * (1 - q))) ∧
        ((3 - √5) / 2 < q → q ≤ 4 / 9 → probEquilibria .prisonersDilemma q 3 =
          (-16 * (√(1 - 2 * q) - 1) * (q * √q) + 2 * (q ^ 2 * √q) + 15 * q ^ 3 +
              (8 * √(1 - 2 * q) - 25) * q ^ 2 + q - 8 * √(1 - 2 * q) +
              2 * √q * (8 * √(1 - 2 * q) - 5) + 5) /
            (6 * (√q - 1) ^ 3 * (q * √q + q))) ∧
        (q ≤ (3 - √5) / 2 → probEquilibria .prisonersDilemma q 3 =
          1 / (1 - 2 * q) *
            (-(2 * (q ^ 3 + 3 * q ^ 2 + (4 * √(1 - 2 * q) - 6) * q - 2 * √(1 - 2 * q) + 2)) /
                (3 * q) - 1 / 2 * (q ^ 3 / (1 - q)))) ∧
        probEquilibria .prisonersDilemma q 3 ≤ q / (2 * (1 - q)))) ∧
    ∀ (G : SocialDilemma) (q : ℝ), 0 < q →
      probEquilibria G q 1 = 1 - probEquilibria G q 2 - probEquilibria G q 3 := by
  refine ⟨fun T S q x => ⟨replicatorMutatorField_zero T S q x, mem_equilibria_iff⟩,
    zero_mem_equilibria, fun T S q hq h => ?_,
    fun q hq hq1 => ?_,
    fun T S x => ⟨by rw [replicatorMutatorField_zero]; ring, field_zero T S x⟩,
    fun T S x h => roots_zero h,
    fun T S h => numEquilibria_zero_eq_three ?_, fun T S h => numEquilibria_zero_eq_two ?_,
    fun x => by rw [replicatorMutatorField_zero]; ring,
    fun q hq hq1 => probThree_eq hq hq1,
    fun G q hq => probOn_one_eq hq (volume_payoffRectangle G)⟩
  · rcases hq.lt_or_eq with hq | rfl
    · exact numEquilibria_mem hq T S
    · exact numEquilibria_zero_mem (h.resolve_left fun h' => h' rfl)
  · have hSD : probEquilibria .snowDrift q 2 = 1 := probTwo_snowdrift hq hq1
    have hH : probEquilibria .harmony q 2 = 1 := probTwo_harmony hq hq1
    exact ⟨hSD, hH, (probEquilibria_one_three_eq_zero hq hSD).1,
      (probEquilibria_one_three_eq_zero hq hSD).2, (probEquilibria_one_three_eq_zero hq hH).1,
      (probEquilibria_one_three_eq_zero hq hH).2, probTwo_stagHunt hq hq1,
      fun h => probTwo_prisonersDilemma_of_le hq h, fun h => probTwo_prisonersDilemma_of_ge h hq1⟩
  · simp only [SocialDilemma.Ordering] at h
    rcases h with ⟨h1, -, h3, h4⟩ | ⟨h1, h2, -, h4⟩
    · exact Or.inl ⟨h1, h3, h4⟩
    · exact Or.inr ⟨h1, h2, h4⟩
  · simp only [SocialDilemma.Ordering] at h
    rcases h with ⟨h1, -, -, h4⟩ | ⟨-, h2, h3, -⟩
    · exact Or.inl ⟨h1, h4⟩
    · exact Or.inr ⟨h2, h3⟩

end

end Domains.Biology.Dynamics.RandomSocialDilemmaMutation
