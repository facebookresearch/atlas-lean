/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NearIntegerDistancePointsSharedDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Points with distances far from integers, lower bound (Erdős Problem 466)

We use the points `(16^n, 4^n)`. Their distinct-point distances lie between an integer plus
`1/4` and that integer plus `1/2`, giving a separation independent of the number of points.

## Main results

* `MathlibExt.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466Wanted.nearIntegerDistancePointsUnbounded` formalizes [Erdős Problem 466](https://www.erdosproblems.com/466).
* `MathlibExt.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466Wanted.nearIntegerDistancePointsUnbounded_holds` proves [Erdős Problem 466](https://www.erdosproblems.com/466):
  there is `δ > 0` such that for every `M` and every sufficiently large `X`, some closed disc of
  radius `X` contains at least `M` points whose pairwise distances are all at least `δ` from the
  nearest integer; here `δ = 1/4`, via the points `(16^n, 4^n)`.

Sources:
* T. F. Bloom, Erdős Problems, Problem #466, https://www.erdosproblems.com/466.
* A. Sárközy, On distances near integers. I, II, Studia Sci. Math. Hungar. (1976),
  37–50, 105–111.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #466, https://www.erdosproblems.com/466 (status
PROVED). UnsolvedMath record UM-30006885 (`EP-466`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`‖x‖ = |x - round x|`. `N(X, δ) → ∞` is unfolded: for every `M` and every large `X`, some closed
disc of radius `X` contains an admissible configuration of at least `M` points. Compared with the
formal-conjectures statement `ErdosProblems/466.lean` (equivalent; no code imported).
-/

open MathlibExt.NumberTheory.NearIntegerDistancePointsShared

/-- Erdős Problem 466: there is `δ > 0` with `N(X, δ) → ∞` as `X → ∞`. For every `M` and every large
`X`, some closed disc of radius `X` contains an admissible configuration of at least `M` points. -/
def nearIntegerDistancePointsUnbounded : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), IsNearIntegerAvoiding X δ P ∧ M ≤ P.card

private lemma distance_bounds (a b d r : ℝ) (ha : 1 ≤ a) (hb : 4 * a ≤ b)
    (hd : d = b ^ 2 - a ^ 2) (hr : 0 ≤ r)
    (hsq : r ^ 2 = d ^ 2 + (b - a) ^ 2) :
    d + 1 / 4 ≤ r ∧ r < d + 1 / 2 := by
  have hba : 0 ≤ b - a - 1 := by linarith
  have hb3a : 0 ≤ b - 3 * a - 1 := by linarith
  have hd0 : 0 ≤ d := by nlinarith
  have hlow : (d + 1 / 4) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_nonneg hba hb3a]
  have hupp : r ^ 2 < (d + 1 / 2) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ b - a)]
  constructor <;> nlinarith

private def point (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((4 : ℝ) ^ n) ^ 2, (4 : ℝ) ^ n]

private lemma point_dist_sq (i j : ℕ) :
    dist (point i) (point j) ^ 2 =
      (((4 : ℝ) ^ j) ^ 2 - ((4 : ℝ) ^ i) ^ 2) ^ 2 + ((4 : ℝ) ^ j - (4 : ℝ) ^ i) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, point, Real.dist_eq, sq_abs]
  ring

private lemma point_injective : Function.Injective point := by
  intro i j h
  have hpow : (4 : ℝ) ^ i = (4 : ℝ) ^ j := by
    simpa [point] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 4)).injective hpow

private lemma point_separated (i j : ℕ) (hij : i < j) :
    (1 : ℝ) / 4 ≤ MetaMathlibExt.distToNearestInt (dist (point i) (point j)) := by
  have ha : 1 ≤ (4 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hb : 4 * (4 : ℝ) ^ i ≤ (4 : ℝ) ^ j := by
    simpa [pow_succ, mul_comm] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_le_of_lt hij)
  let d : ℤ := ((4 : ℤ) ^ j) ^ 2 - ((4 : ℤ) ^ i) ^ 2
  have hd : (d : ℝ) = ((4 : ℝ) ^ j) ^ 2 - ((4 : ℝ) ^ i) ^ 2 := by
    simp [d]
  obtain ⟨hlow, hupp⟩ := distance_bounds ((4 : ℝ) ^ i) ((4 : ℝ) ^ j) d
    (dist (point i) (point j)) ha hb hd (dist_nonneg) (by rw [hd]; exact point_dist_sq i j)
  have hround : round (dist (point i) (point j)) = d :=
    round_eq_iff.mpr ⟨by linarith, hupp⟩
  unfold MetaMathlibExt.distToNearestInt
  rw [hround, abs_of_nonneg (by linarith)]
  linarith

/--
**Large point sets with all distances far from integers.**
Erdős Problem 466 in the form `nearIntegerDistancePointsUnbounded`: there is $\delta > 0$ such that
for every natural number $M$ and every sufficiently large $X$, some finite set of at least $M$
points of the plane lies in a closed disc of radius $X$ and has all pairwise distances at distance
at least $\delta$ from the nearest integer. Problem source: T. F. Bloom, Erdős Problems,
Problem #466, https://www.erdosproblems.com/466.

Recorded as proved in T. F. Bloom, Erdős Problems, Problem #466 (page last edited 16 September
2025; read 9 December 2026 from a copy crawled 28 November 2026), which credits Graham with the
answer and Sárközy with an improvement; see [Erdős Problem 466 (many points with distances far from
integers)](near-integer-distance-points-unbounded.md).

Source: T. F. Bloom, Erdős Problems, Problem #466, https://www.erdosproblems.com/466.
-/
public theorem nearIntegerDistancePointsUnbounded_holds : nearIntegerDistancePointsUnbounded := by
  classical
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro M
  let P := (Finset.range M).image point
  refine ⟨∑ p ∈ P, dist p (0 : EuclideanSpace ℝ (Fin 2)), ?_⟩
  intro X hX
  refine ⟨P, ⟨⟨0, ?_⟩, ?_⟩, ?_⟩
  · intro p hp
    exact (Finset.single_le_sum (fun q _ => dist_nonneg (x := q) (y := 0)) hp).trans hX
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have hij : i ≠ j := fun h => hpq (congrArg point h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact point_separated i j h
    · rw [dist_comm]
      exact point_separated j i h
  · simp [P, Finset.card_image_of_injective _ point_injective]

end MathlibExt.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466Wanted
