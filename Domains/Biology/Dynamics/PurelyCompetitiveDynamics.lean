/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.FixedPointStability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.GameTheory.ProperScoring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Purely competitive dynamics of three-strategy games

Veller and Rajpaul's purely competitive dynamics for a game with three types and payoff matrix
`U = (u_ij)`, where `u_ij > 0` for all `i, j` and `u_ij ≠ u_ji` for `i ≠ j`, without mutations.
Each period every individual of an infinite population is paired at random with another, and a
pair of types `i ≠ j` produces two offspring of type `i` with probability
`ũ_ij = u_ij / (u_ij + u_ji)` and two of type `j` otherwise. The population
state `p`, a point of the simplex `Δ³ = {p | p_i ≥ 0 for all i, ∑_i p_i = 1}`, then moves to
`T p`, where `(T p)_i = 2 p_i (Ũ p)_i = 2 p_i ∑_j ũ_ij p_j`.

## Main definitions

* `Domains.Biology.Dynamics.PurelyCompetitive.normalizedPayoff`: `ũ_ij = u_ij / (u_ij + u_ji)`.
* `Domains.Biology.Dynamics.PurelyCompetitive.competitiveMap`: the map `T`.
* `Domains.Biology.Dynamics.PurelyCompetitive.IsDominant`: type `i` is dominant when
  `ũ_ij > 1/2` for every `j ≠ i`.

## Main results

* `Domains.Biology.Dynamics.PurelyCompetitive.fixedPoints_dominance_instability`: in the purely
  competitive dynamics of a three-type game with `u_ij > 0` for all `i, j` and `u_ij ≠ u_ji` for
  `i ≠ j`, the pure states are fixed points; a pure state `e_i` is evolutionarily stable (locally
  attracting relative to `Δ³`) if and only if type `i` is dominant, and then the pure states are
  the only fixed points in `Δ³` and the orbit of `p ∈ Δ³` converges to `e_i` if and only if
  `p_i > 0`; with no dominant type there is exactly one fixed point in `Δ³` other than the pure
  states, and it is interior; every interior fixed point has states of `Δ³` arbitrarily close to
  it whose orbits do not converge to it.

## Implementation notes

States are points of the Euclidean space `ℝ³` (`EuclideanSpace ℝ (Fin 3)`), so that distances
are Euclidean, as in Veller and Rajpaul, and types are numbered `0, 1, 2`. Evolutionary stability
of a fixed point is `MathlibExt.Dynamics.FixedPointStability.IsLocallyAttractingOn` relative to
`Δ³`, which is Veller and Rajpaul's Definition 2.

A state with `p_i = 0` keeps `p_i = 0` along its orbit (`iterate_eq_zero`), so its orbit does not
converge to `e_i`. This is why the main theorem's clause on a dominant type `i` gives the states
whose orbits converge to `e_i`, `p_i > 0`, rather than all states other than the other two fixed
points, as Veller and Rajpaul's Definition 3 of a globally attracting fixed point would have it.

The proof of instability does not linearize the map, as Veller and Rajpaul do. For an interior
fixed point `p`, the function `V(q) = ∑_i p_i log q_i` does not increase along orbits whose
shares are positive (`lyapunov_competitiveMap_le`, from `log x ≤ x - 1` and
`∑_i p_i (Ũ q)_i = 1/2` when `∑_i q_i = 1`), and `V(q) < V(p)` for every other state `q` with
positive shares (Gibbs' inequality, in the form of the strict properness of the logarithmic
score, `MathlibExt.GameTheory.ProperScoring.logScore_lt_of_fullSupport`). So no orbit from a
state of `Δ³` with positive shares other than `p` converges to `p`
(`not_tendsto_of_isFixedPt_of_pos`), and `p` is not evolutionarily stable
(`not_isLocallyAttractingOn_of_isFixedPt_of_pos`).

## References

* C. Veller and V. Rajpaul, "Purely competitive evolutionary dynamics for games", *Phys. Rev. E*
  86(4) (2012) 041907, numbering of arXiv:1208.2583v2 (the version read): Section II.A (the
  model), Section III (the normalization `U → Ũ`), Section III.A (equation (1)) and
  Section III.B (Definitions 1–3, Theorems 1–4 and equation (2)).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Function Finset
open scoped Topology
open MathlibExt.Dynamics.FixedPointStability
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

namespace Domains.Biology.Dynamics.PurelyCompetitive

/-- **Normalized payoff matrix of a purely competitive game.** For a real `3 × 3` payoff matrix
`U = (u_ij)`, the normalized matrix `Ũ = (ũ_ij)` has entries `ũ_ij = u_ij / (u_ij + u_ji)`, with
`x / 0` read as `0`.

Veller and Rajpaul define this normalization for a payoff matrix whose elements are strictly
positive and whose opposite elements `u_ij`, `u_ji` (`i ≠ j`) differ.

Source: C. Veller and V. Rajpaul, *Phys. Rev. E* 86(4) (2012) 041907, numbering of
arXiv:1208.2583v2 (the version read): Section II.A and Section III (the normalization `U → Ũ`). -/
def normalizedPayoff (U : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  U i j / (U i j + U j i)

/-- **The purely competitive map.** For a real `3 × 3` payoff matrix `U` with normalized matrix
`Ũ` (`normalizedPayoff`), the map sends `p ∈ ℝ³` to the vector with coordinates
`2 p_i (Ũ p)_i = 2 p_i ∑_j ũ_ij p_j`. It is defined on the Euclidean space `ℝ³`, whose distance
is the Euclidean one.

Veller and Rajpaul's update of the population state `p_t` of an infinite population without
mutations is `p_{i,t+1} = p_{i,t}² + 2 ∑_{j ≠ i} p_{i,t} p_{j,t} ũ_ij`, their equation (1).

Source: C. Veller and V. Rajpaul, *Phys. Rev. E* 86(4) (2012) 041907, numbering of
arXiv:1208.2583v2 (the version read): Section III.A, equation (1). -/
def competitiveMap (U : Matrix (Fin 3) (Fin 3) ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => 2 * p i * ∑ j, normalizedPayoff U i j * p j

/-- **Dominant type of a purely competitive game.** For a real `3 × 3` payoff matrix `U` with
normalized matrix `Ũ` (`normalizedPayoff`), type `i` is dominant when `ũ_ij > 1/2` for every
`j ≠ i`.

In Veller and Rajpaul's abstract, a type is dominant when it obtains higher payoffs in games with
both other types.

Source: C. Veller and V. Rajpaul, *Phys. Rev. E* 86(4) (2012) 041907, numbering of
arXiv:1208.2583v2 (the version read): the abstract and Section III.B. -/
def IsDominant (U : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : Prop :=
  ∀ j, j ≠ i → 1 / 2 < normalizedPayoff U i j

-- The simplex `Δ³` of population states in `ℝ³`: nonnegative shares summing to `1`.
def simplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

variable {U : Matrix (Fin 3) (Fin 3) ℝ}

/-! ### The normalized payoffs -/

theorem normalizedPayoff_apply (U : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    normalizedPayoff U i j = U i j / (U i j + U j i) := rfl

theorem normalizedPayoff_pos (hU : ∀ i j, 0 < U i j) (i j : Fin 3) :
    0 < normalizedPayoff U i j := by
  rw [normalizedPayoff_apply]
  exact div_pos (hU i j) (add_pos (hU i j) (hU j i))

theorem normalizedPayoff_add_swap (hU : ∀ i j, 0 < U i j) (i j : Fin 3) :
    normalizedPayoff U i j + normalizedPayoff U j i = 1 := by
  rw [normalizedPayoff_apply, normalizedPayoff_apply, add_comm (U j i) (U i j), ← add_div,
    div_self (add_pos (hU i j) (hU j i)).ne']

theorem normalizedPayoff_self (hU : ∀ i j, 0 < U i j) (i : Fin 3) :
    normalizedPayoff U i i = 1 / 2 := by
  linarith [normalizedPayoff_add_swap hU i i]

theorem half_lt_normalizedPayoff_iff (hU : ∀ i j, 0 < U i j) (i j : Fin 3) :
    1 / 2 < normalizedPayoff U i j ↔ U j i < U i j := by
  rw [normalizedPayoff_apply, lt_div_iff₀ (add_pos (hU i j) (hU j i))]
  constructor <;> intro h <;> linarith

theorem normalizedPayoff_ne_half (hU : ∀ i j, 0 < U i j) (hne : ∀ i j, i ≠ j → U i j ≠ U j i)
    {i j : Fin 3} (hij : i ≠ j) : normalizedPayoff U i j ≠ 1 / 2 := by
  intro h
  rw [normalizedPayoff_apply, div_eq_iff (add_pos (hU i j) (hU j i)).ne'] at h
  exact hne i j hij (by linarith)

/-! ### The map on the simplex -/

theorem competitiveMap_apply (U : Matrix (Fin 3) (Fin 3) ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : competitiveMap U p i = 2 * p i * ∑ j, normalizedPayoff U i j * p j := rfl

private theorem exists_pos_of_mem_simplex {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ simplex) :
    ∃ j, 0 < p j := by
  by_contra! h
  have h0 : ∑ j, p j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hp.1 j)
  linarith [hp.2]

theorem sum_normalizedPayoff_mul_pos (hU : ∀ i j, 0 < U i j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ simplex) (i : Fin 3) : 0 < ∑ j, normalizedPayoff U i j * p j := by
  obtain ⟨j, hj⟩ := exists_pos_of_mem_simplex hp
  calc 0 < normalizedPayoff U i j * p j := mul_pos (normalizedPayoff_pos hU i j) hj
    _ ≤ ∑ j, normalizedPayoff U i j * p j :=
      Finset.single_le_sum (f := fun j => normalizedPayoff U i j * p j)
        (fun k _ => mul_nonneg (normalizedPayoff_pos hU i k).le (hp.1 k)) (Finset.mem_univ j)

theorem sum_competitiveMap (hU : ∀ i j, 0 < U i j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∑ i, p i = 1) : ∑ i, competitiveMap U p i = 1 := by
  simp only [competitiveMap_apply, Fin.sum_univ_three] at hp ⊢
  have h00 := normalizedPayoff_self hU 0
  have h11 := normalizedPayoff_self hU 1
  have h22 := normalizedPayoff_self hU 2
  have h01 := normalizedPayoff_add_swap hU 0 1
  have h02 := normalizedPayoff_add_swap hU 0 2
  have h12 := normalizedPayoff_add_swap hU 1 2
  linear_combination 2 * p 0 ^ 2 * h00 + 2 * p 1 ^ 2 * h11 + 2 * p 2 ^ 2 * h22 +
    2 * p 0 * p 1 * h01 + 2 * p 0 * p 2 * h02 + 2 * p 1 * p 2 * h12 +
    (p 0 + p 1 + p 2 + 1) * hp

theorem competitiveMap_mem_simplex (hU : ∀ i j, 0 < U i j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ simplex) : competitiveMap U p ∈ simplex := by
  refine ⟨fun i => ?_, sum_competitiveMap hU hp.2⟩
  rw [competitiveMap_apply]
  exact mul_nonneg (mul_nonneg zero_le_two (hp.1 i)) (sum_normalizedPayoff_mul_pos hU hp i).le

theorem competitiveMap_pos_iff (hU : ∀ i j, 0 < U i j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ simplex) (i : Fin 3) : 0 < competitiveMap U p i ↔ 0 < p i := by
  rw [competitiveMap_apply]
  have h := sum_normalizedPayoff_mul_pos hU hp i
  constructor
  · intro h'
    by_contra! hle
    have : p i = 0 := le_antisymm hle (hp.1 i)
    rw [this] at h'
    simp at h'
  · intro h'
    positivity

theorem competitiveMap_eq_zero (U : Matrix (Fin 3) (Fin 3) ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    {i : Fin 3} (hpi : p i = 0) : competitiveMap U p i = 0 := by
  rw [competitiveMap_apply, hpi]
  ring

theorem iterate_mem_simplex (hU : ∀ i j, 0 < U i j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ simplex) (n : ℕ) : (competitiveMap U)^[n] p ∈ simplex := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [iterate_succ_apply']
    exact competitiveMap_mem_simplex hU ih

theorem iterate_pos (hU : ∀ i j, 0 < U i j) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ simplex)
    {i : Fin 3} (hpi : 0 < p i) (n : ℕ) : 0 < (competitiveMap U)^[n] p i := by
  induction n with
  | zero => exact hpi
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (competitiveMap_pos_iff hU (iterate_mem_simplex hU hp n) i).2 ih

theorem iterate_eq_zero (U : Matrix (Fin 3) (Fin 3) ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    {i : Fin 3} (hpi : p i = 0) (n : ℕ) : (competitiveMap U)^[n] p i = 0 := by
  induction n with
  | zero => exact hpi
  | succ n ih =>
    rw [iterate_succ_apply']
    exact competitiveMap_eq_zero U ih

-- For `∑_i p_i = 1`, the change of the share of type `i` in one period is
-- `p_i ∑_j (2 ũ_ij - 1) p_j`.
theorem competitiveMap_sub {p : EuclideanSpace ℝ (Fin 3)} (hp : ∑ i, p i = 1) (i : Fin 3) :
    competitiveMap U p i - p i = p i * ∑ j, (2 * normalizedPayoff U i j - 1) * p j := by
  rw [competitiveMap_apply]
  have h : ∑ j, (2 * normalizedPayoff U i j - 1) * p j =
      2 * ∑ j, normalizedPayoff U i j * p j - ∑ j, p j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, hp]
  ring

/-! ### Fixed points -/

theorem isFixedPt_single (hU : ∀ i j, 0 < U i j) (i : Fin 3) :
    IsFixedPt (competitiveMap U) (EuclideanSpace.single i 1) := by
  ext k
  rw [competitiveMap_apply]
  simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ]
  by_cases hk : k = i
  · subst hk
    rw [normalizedPayoff_self hU]
    simp
  · simp [hk]

theorem sum_normalizedPayoff_mul_eq_half {p : EuclideanSpace ℝ (Fin 3)}
    (hfix : IsFixedPt (competitiveMap U) p) {i : Fin 3} (hpi : 0 < p i) :
    ∑ j, normalizedPayoff U i j * p j = 1 / 2 := by
  have h := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q i) hfix
  simp only [competitiveMap_apply] at h
  field_simp at h
  nlinarith [h]

/-! ### States of the simplex -/

private theorem tendsto_iff_forall_apply {f : ℕ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} :
    Tendsto f atTop (𝓝 x) ↔ ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (x i)) := by
  rw [(PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

private theorem add_le_one_of_mem_simplex {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ simplex)
    {i j : Fin 3} (hij : i ≠ j) : p i + p j ≤ 1 := by
  rw [← hp.2, ← Finset.sum_pair hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun k _ _ => hp.1 k

private theorem le_one_of_mem_simplex {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ simplex)
    (i : Fin 3) : p i ≤ 1 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
  linarith [add_le_one_of_mem_simplex hp hj, hp.1 j]

private theorem eq_single_of_eq_one {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ simplex) {i : Fin 3}
    (hpi : p i = 1) : p = EuclideanSpace.single i 1 := by
  ext k
  rw [PiLp.single_apply]
  split_ifs with hk
  · rw [hk, hpi]
  · have := add_le_one_of_mem_simplex hp (Ne.symm hk)
    linarith [hp.1 k]

private theorem single_apply_ne {i k : Fin 3} (hk : k ≠ i) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) k = 0 := by
  simp [hk]

/-! ### Fixed points on the boundary -/

private theorem eq_zero_or_eq_zero_of_edge {a b u : ℝ} (hab : a + b = 1) (hu : u ≠ 1 / 2)
    (h : a = 2 * a * (1 / 2 * a + u * b)) : a = 0 ∨ b = 0 := by
  have hprod : a * b * (1 - 2 * u) = 0 := by linear_combination a * hab + h
  rcases mul_eq_zero.1 hprod with h1 | h1
  · exact mul_eq_zero.1 h1
  · exact absurd (by linarith : u = 1 / 2) hu

-- For positive payoffs with `u_ij ≠ u_ji` for `i ≠ j`, a fixed point of the simplex with a zero
-- share is a pure state.
theorem exists_eq_single_of_isFixedPt_of_eq_zero (hU : ∀ i j, 0 < U i j)
    (hne : ∀ i j, i ≠ j → U i j ≠ U j i) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ simplex)
    (hfix : IsFixedPt (competitiveMap U) p) {k : Fin 3} (hk : p k = 0) :
    ∃ j, p = EuclideanSpace.single j 1 := by
  have hfixi : ∀ i, p i = 2 * p i * ∑ j, normalizedPayoff U i j * p j := fun i => by
    have h := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q i) hfix
    simpa only [competitiveMap_apply] using h.symm
  have hs := hp.2
  simp only [Fin.sum_univ_three] at hs hfixi
  have h00 := normalizedPayoff_self hU 0
  have h11 := normalizedPayoff_self hU 1
  have h22 := normalizedPayoff_self hU 2
  fin_cases k
  · simp only [Fin.zero_eta] at hk
    have h1 := hfixi 1
    rw [hk, h11] at h1
    rcases eq_zero_or_eq_zero_of_edge (by linarith : p 1 + p 2 = 1)
      (normalizedPayoff_ne_half hU hne (by decide : (1 : Fin 3) ≠ 2))
      (by linear_combination h1) with h | h
    · exact ⟨2, eq_single_of_eq_one hp (by linarith)⟩
    · exact ⟨1, eq_single_of_eq_one hp (by linarith)⟩
  · simp only [Fin.mk_one] at hk
    have h0 := hfixi 0
    rw [hk, h00] at h0
    rcases eq_zero_or_eq_zero_of_edge (by linarith : p 0 + p 2 = 1)
      (normalizedPayoff_ne_half hU hne (by decide : (0 : Fin 3) ≠ 2))
      (by linear_combination h0) with h | h
    · exact ⟨2, eq_single_of_eq_one hp (by linarith)⟩
    · exact ⟨0, eq_single_of_eq_one hp (by linarith)⟩
  · simp only [Fin.reduceFinMk] at hk
    have h0 := hfixi 0
    rw [hk, h00] at h0
    rcases eq_zero_or_eq_zero_of_edge (by linarith : p 0 + p 1 = 1)
      (normalizedPayoff_ne_half hU hne (by decide : (0 : Fin 3) ≠ 1))
      (by linear_combination h0) with h | h
    · exact ⟨1, eq_single_of_eq_one hp (by linarith)⟩
    · exact ⟨0, eq_single_of_eq_one hp (by linarith)⟩

/-! ### A dominant type -/

theorem exists_pos_le_of_isDominant (hU : ∀ i j, 0 < U i j) {i : Fin 3} (hd : IsDominant U i) :
    ∃ c, 0 < c ∧ c < 1 ∧ ∀ j, j ≠ i → c ≤ 2 * normalizedPayoff U i j - 1 := by
  set g : Fin 3 → ℝ := fun j => if j = i then 1 else 2 * normalizedPayoff U i j - 1 with hg
  have hgpos : ∀ j, 0 < g j := fun j => by
    by_cases hj : j = i
    · simp [hg, hj]
    · have := hd j hj
      simp only [hg, hj, ite_false]
      linarith
  have hle : ∀ j, min (g 0) (min (g 1) (g 2)) ≤ g j := fun j => by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (g 0) (min (g 1) (g 2)), lt_min (hgpos 0) (lt_min (hgpos 1) (hgpos 2)), ?_,
    fun j hj => by simpa [hg, hj] using hle j⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
  have h1 := hle j
  simp only [hg, hj, ite_false] at h1
  linarith [normalizedPayoff_add_swap hU i j, normalizedPayoff_pos hU j i]

theorem mul_le_competitiveMap_sub (hU : ∀ i j, 0 < U i j) {i : Fin 3} {c : ℝ}
    (hc : ∀ j, j ≠ i → c ≤ 2 * normalizedPayoff U i j - 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ simplex) : c * p i * (1 - p i) ≤ competitiveMap U p i - p i := by
  rw [competitiveMap_sub hp.2]
  have key : c * (1 - p i) ≤ ∑ j, (2 * normalizedPayoff U i j - 1) * p j := by
    have hg : c * (1 - p i) = ∑ j, (c * p j - if j = i then c * p i else 0) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      ring
    rw [hg]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      rw [normalizedPayoff_self hU]
      simp
    · simp only [hj, ite_false, sub_zero]
      exact mul_le_mul_of_nonneg_right (hc j hj) (hp.1 j)
  calc c * p i * (1 - p i) = p i * (c * (1 - p i)) := by ring
    _ ≤ p i * ∑ j, (2 * normalizedPayoff U i j - 1) * p j :=
      mul_le_mul_of_nonneg_left key (hp.1 i)

theorem tendsto_single_of_isDominant (hU : ∀ i j, 0 < U i j) {i : Fin 3} (hd : IsDominant U i)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ simplex) (hpi : 0 < p i) :
    Tendsto (fun n => (competitiveMap U)^[n] p) atTop (𝓝 (EuclideanSpace.single i 1)) := by
  obtain ⟨c, hc0, hc1, hc⟩ := exists_pos_le_of_isDominant hU hd
  set a : ℕ → ℝ := fun n => (competitiveMap U)^[n] p i with ha
  have hmem := iterate_mem_simplex hU hp
  have hle1 : ∀ n, a n ≤ 1 := fun n => le_one_of_mem_simplex (hmem n) i
  have hstep : ∀ n, c * a n * (1 - a n) ≤ a (n + 1) - a n := fun n => by
    simp only [ha, iterate_succ_apply']
    exact mul_le_competitiveMap_sub hU hc (hmem n)
  have hmono : ∀ n, a 0 ≤ a n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have h1 := hstep n
      have h2 : 0 ≤ c * a n * (1 - a n) :=
        mul_nonneg (mul_nonneg hc0.le ((hmem n).1 i)) (by linarith [hle1 n])
      linarith
  have ha0 : 0 < a 0 := hpi
  have hr0 : 0 ≤ 1 - c * a 0 := by nlinarith [hle1 0]
  have hr1 : 1 - c * a 0 < 1 := by nlinarith
  have hgeo : ∀ n, 1 - a n ≤ (1 - c * a 0) ^ n * (1 - a 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hstep n
      have h2 : c * a 0 * (1 - a n) ≤ c * a n * (1 - a n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono n) hc0.le)
          (by linarith [hle1 n])
      calc 1 - a (n + 1) ≤ (1 - c * a 0) * (1 - a n) := by nlinarith
        _ ≤ (1 - c * a 0) * ((1 - c * a 0) ^ n * (1 - a 0)) :=
          mul_le_mul_of_nonneg_left ih hr0
        _ = (1 - c * a 0) ^ (n + 1) * (1 - a 0) := by ring
  have hgap : Tendsto (fun n => 1 - a n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n => (1 - c * a 0) ^ n * (1 - a 0)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (1 - a 0)
    exact squeeze_zero (fun n => by linarith [hle1 n]) hgeo hpow
  rw [tendsto_iff_forall_apply]
  intro j
  by_cases hj : j = i
  · subst hj
    have h := hgap.const_sub 1
    simp only [sub_sub_cancel, sub_zero] at h
    simpa [PiLp.single_apply] using h
  · rw [single_apply_ne hj]
    refine squeeze_zero (fun n => (hmem n).1 j) (fun n => ?_) hgap
    have := add_le_one_of_mem_simplex (hmem n) hj
    simp only [ha]
    linarith

theorem not_tendsto_single_of_eq_zero {p : EuclideanSpace ℝ (Fin 3)} {i : Fin 3}
    (hpi : p i = 0) :
    ¬ Tendsto (fun n => (competitiveMap U)^[n] p) atTop (𝓝 (EuclideanSpace.single i 1)) := by
  intro h
  have hi := tendsto_iff_forall_apply.1 h i
  simp only [iterate_eq_zero U hpi, PiLp.single_apply, ite_true] at hi
  exact zero_ne_one (tendsto_const_nhds_iff.1 hi)

theorem isLocallyAttractingOn_of_isDominant (hU : ∀ i j, 0 < U i j) {i : Fin 3}
    (hd : IsDominant U i) :
    IsLocallyAttractingOn (competitiveMap U) simplex (EuclideanSpace.single i 1) := by
  refine ⟨1, one_pos, fun y hy hdist => tendsto_single_of_isDominant hU hd hy ?_⟩
  have h := PiLp.dist_apply_le y (EuclideanSpace.single i (1 : ℝ)) i
  simp only [PiLp.single_apply, ite_true, Real.dist_eq] at h
  have h' : |y i - 1| < 1 := lt_of_le_of_lt h hdist
  rw [abs_lt] at h'
  linarith

theorem not_isLocallyAttractingOn_of_lt_half (hU : ∀ i j, 0 < U i j) {i j : Fin 3}
    (hij : j ≠ i) (hlt : normalizedPayoff U i j < 1 / 2) :
    ¬ IsLocallyAttractingOn (competitiveMap U) simplex (EuclideanSpace.single i 1) := by
  rintro ⟨δ, hδ, h⟩
  set s : ℝ := min (1 / 2) (δ / 2) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by linarith)
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ δ / 2 := min_le_right _ _
  set y : EuclideanSpace ℝ (Fin 3) :=
    (1 - s) • EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1 with hy
  have hyk : ∀ k, y k = (if k = i then 1 - s else 0) + (if k = j then s else 0) := fun k => by
    simp [hy, PiLp.single_apply]
  have hyS : y ∈ simplex := by
    refine ⟨fun k => ?_, ?_⟩
    · rw [hyk]
      split_ifs <;> linarith
    · simp only [hyk, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  have hydist : dist y (EuclideanSpace.single i 1) < δ := by
    rw [EuclideanSpace.dist_eq]
    have hsq : ∑ k, dist (y k) ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) k)
        ^ 2 = 2 * s ^ 2 := by
      simp only [hyk, PiLp.single_apply, Real.dist_eq, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring
    rw [hsq, Real.sqrt_lt' hδ]
    nlinarith
  have hzero : ∀ k, k ≠ i → k ≠ j → ∀ n, (competitiveMap U)^[n] y k = 0 :=
    fun k hki hkj n => iterate_eq_zero U (by rw [hyk]; simp [hki, hkj]) n
  have hdec : ∀ n, (competitiveMap U)^[n] y i ≤ 1 - s := by
    intro n
    induction n with
    | zero => simp [hyk, Ne.symm hij]
    | succ n ih =>
      have hmem := iterate_mem_simplex hU hyS n
      have hnonpos : ∑ k, (2 * normalizedPayoff U i k - 1) * (competitiveMap U)^[n] y k ≤ 0 := by
        apply Finset.sum_nonpos
        intro k _
        by_cases hki : k = i
        · subst hki
          rw [normalizedPayoff_self hU]
          norm_num
        · by_cases hkj : k = j
          · subst hkj
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hmem.1 _)
          · rw [hzero k hki hkj n, mul_zero]
      have hsub := competitiveMap_sub (U := U) hmem.2 i
      have hle : competitiveMap U ((competitiveMap U)^[n] y) i -
          (competitiveMap U)^[n] y i ≤ 0 := by
        rw [hsub]
        exact mul_nonpos_of_nonneg_of_nonpos (hmem.1 i) hnonpos
      rw [iterate_succ_apply']
      linarith
  have hi := tendsto_iff_forall_apply.1 (h y hyS hydist) i
  simp only [PiLp.single_apply, ite_true] at hi
  have := le_of_tendsto' hi hdec
  linarith

theorem isLocallyAttractingOn_iff_isDominant (hU : ∀ i j, 0 < U i j)
    (hne : ∀ i j, i ≠ j → U i j ≠ U j i) (i : Fin 3) :
    IsLocallyAttractingOn (competitiveMap U) simplex (EuclideanSpace.single i 1) ↔
      IsDominant U i := by
  refine ⟨fun h j hj => ?_, isLocallyAttractingOn_of_isDominant hU⟩
  by_contra hle
  have hlt : normalizedPayoff U i j < 1 / 2 :=
    lt_of_le_of_ne (not_lt.mp hle) (normalizedPayoff_ne_half hU hne (Ne.symm hj))
  exact not_isLocallyAttractingOn_of_lt_half hU hj hlt h

theorem isFixedPt_iff_of_isDominant (hU : ∀ i j, 0 < U i j)
    (hne : ∀ i j, i ≠ j → U i j ≠ U j i) {i : Fin 3} (hd : IsDominant U i)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ simplex) :
    IsFixedPt (competitiveMap U) p ↔ ∃ j, p = EuclideanSpace.single j 1 := by
  refine ⟨fun hfix => ?_, fun ⟨j, hj⟩ => hj ▸ isFixedPt_single hU j⟩
  rcases (hp.1 i).lt_or_eq with hpi | hpi
  · obtain ⟨c, hc0, -, hc⟩ := exists_pos_le_of_isDominant hU hd
    have h := mul_le_competitiveMap_sub hU hc hp
    rw [hfix.eq, sub_self] at h
    have hle1 := le_one_of_mem_simplex hp i
    have hpi1 : p i = 1 := by
      by_contra hne1
      have : 0 < c * p i * (1 - p i) :=
        mul_pos (mul_pos hc0 hpi) (by
          rcases hle1.lt_or_eq with h' | h'
          · linarith
          · exact absurd h' hne1)
      linarith
    exact ⟨i, eq_single_of_eq_one hp hpi1⟩
  · exact exists_eq_single_of_isFixedPt_of_eq_zero hU hne hp hfix hpi.symm

/-! ### No dominant type -/

-- For positive payoffs with `u_ij ≠ u_ji` for `i ≠ j`, if no type is dominant the contests are
-- cyclic, in one of the two orientations.
theorem cyclic_of_forall_not_isDominant (hU : ∀ i j, 0 < U i j)
    (hne : ∀ i j, i ≠ j → U i j ≠ U j i) (h : ∀ i, ¬ IsDominant U i) :
    (1 / 2 < normalizedPayoff U 0 1 ∧ 1 / 2 < normalizedPayoff U 1 2 ∧
        normalizedPayoff U 0 2 < 1 / 2) ∨
      (normalizedPayoff U 0 1 < 1 / 2 ∧ normalizedPayoff U 1 2 < 1 / 2 ∧
        1 / 2 < normalizedPayoff U 0 2) := by
  have h01 := normalizedPayoff_add_swap hU 0 1
  have h02 := normalizedPayoff_add_swap hU 0 2
  have h12 := normalizedPayoff_add_swap hU 1 2
  have n01 := normalizedPayoff_ne_half hU hne (by decide : (0 : Fin 3) ≠ 1)
  have n02 := normalizedPayoff_ne_half hU hne (by decide : (0 : Fin 3) ≠ 2)
  have n12 := normalizedPayoff_ne_half hU hne (by decide : (1 : Fin 3) ≠ 2)
  have d0 : ¬ (1 / 2 < normalizedPayoff U 0 1 ∧ 1 / 2 < normalizedPayoff U 0 2) :=
    fun ⟨a, b⟩ => h 0 fun j hj => by fin_cases j <;> simp_all
  have d1 : ¬ (normalizedPayoff U 0 1 < 1 / 2 ∧ 1 / 2 < normalizedPayoff U 1 2) := by
    rintro ⟨a, b⟩
    exact h 1 fun j hj => by
      fin_cases j
      · simp only [Fin.zero_eta]
        linarith
      · exact absurd rfl hj
      · exact b
  have d2 : ¬ (normalizedPayoff U 0 2 < 1 / 2 ∧ normalizedPayoff U 1 2 < 1 / 2) := by
    rintro ⟨a, b⟩
    exact h 2 fun j hj => by
      fin_cases j
      · simp only [Fin.zero_eta]
        linarith
      · simp only [Fin.mk_one]
        linarith
      · exact absurd rfl hj
  rcases n01.lt_or_gt with a | a
  · right
    rcases n12.lt_or_gt with c | c
    · rcases n02.lt_or_gt with b | b
      · exact absurd ⟨b, c⟩ d2
      · exact ⟨a, c, b⟩
    · exact absurd ⟨a, c⟩ d1
  · left
    rcases n02.lt_or_gt with b | b
    · rcases n12.lt_or_gt with c | c
      · exact absurd ⟨b, c⟩ d2
      · exact ⟨a, c, b⟩
    · exact absurd ⟨a, b⟩ d0

-- The candidate interior fixed point, Veller and Rajpaul's equation (2), with `D` its common
-- denominator `1 - 2 (ũ₀₁ - ũ₀₂ + ũ₁₂)` (types numbered `0, 1, 2`).
def cyclicDenom (U : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  1 - 2 * (normalizedPayoff U 0 1 - normalizedPayoff U 0 2 + normalizedPayoff U 1 2)

def cyclicFixedPoint (U : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(1 - 2 * normalizedPayoff U 1 2) / cyclicDenom U,
    (2 * normalizedPayoff U 0 2 - 1) / cyclicDenom U,
    (1 - 2 * normalizedPayoff U 0 1) / cyclicDenom U]

theorem cyclicFixedPoint_apply_zero (U : Matrix (Fin 3) (Fin 3) ℝ) :
    cyclicFixedPoint U 0 = (1 - 2 * normalizedPayoff U 1 2) / cyclicDenom U := rfl

theorem cyclicFixedPoint_apply_one (U : Matrix (Fin 3) (Fin 3) ℝ) :
    cyclicFixedPoint U 1 = (2 * normalizedPayoff U 0 2 - 1) / cyclicDenom U := rfl

theorem cyclicFixedPoint_apply_two (U : Matrix (Fin 3) (Fin 3) ℝ) :
    cyclicFixedPoint U 2 = (1 - 2 * normalizedPayoff U 0 1) / cyclicDenom U := rfl

theorem cyclicFixedPoint_pos_and_denom (h :
    (1 / 2 < normalizedPayoff U 0 1 ∧ 1 / 2 < normalizedPayoff U 1 2 ∧
        normalizedPayoff U 0 2 < 1 / 2) ∨
      (normalizedPayoff U 0 1 < 1 / 2 ∧ normalizedPayoff U 1 2 < 1 / 2 ∧
        1 / 2 < normalizedPayoff U 0 2)) :
    cyclicDenom U ≠ 0 ∧ ∀ i, 0 < cyclicFixedPoint U i := by
  rcases h with ⟨a, c, b⟩ | ⟨a, c, b⟩
  · have hD : cyclicDenom U < 0 := by simp only [cyclicDenom]; linarith
    refine ⟨hD.ne, fun i => ?_⟩
    fin_cases i
    · exact (cyclicFixedPoint_apply_zero U).symm ▸ div_pos_of_neg_of_neg (by linarith) hD
    · exact (cyclicFixedPoint_apply_one U).symm ▸ div_pos_of_neg_of_neg (by linarith) hD
    · exact (cyclicFixedPoint_apply_two U).symm ▸ div_pos_of_neg_of_neg (by linarith) hD
  · have hD : 0 < cyclicDenom U := by simp only [cyclicDenom]; linarith
    refine ⟨hD.ne', fun i => ?_⟩
    fin_cases i
    · exact (cyclicFixedPoint_apply_zero U).symm ▸ div_pos (by linarith) hD
    · exact (cyclicFixedPoint_apply_one U).symm ▸ div_pos (by linarith) hD
    · exact (cyclicFixedPoint_apply_two U).symm ▸ div_pos (by linarith) hD

-- For positive payoffs with nonzero denominator `D`, a state `q` with `∑_i q_i = 1` and
-- `(Ũ q)_i = 1/2` for every `i` is the candidate point.
theorem eq_cyclicFixedPoint_of_forall_eq_half (hU : ∀ i j, 0 < U i j)
    (hD : cyclicDenom U ≠ 0) {q : EuclideanSpace ℝ (Fin 3)} (hs : ∑ i, q i = 1)
    (hq : ∀ i, ∑ j, normalizedPayoff U i j * q j = 1 / 2) : q = cyclicFixedPoint U := by
  have E0 := hq 0
  have E1 := hq 1
  have E2 := hq 2
  simp only [Fin.sum_univ_three] at E0 E1 E2 hs
  have h10 : normalizedPayoff U 1 0 = 1 - normalizedPayoff U 0 1 := by
    linarith [normalizedPayoff_add_swap hU 0 1]
  have h20 : normalizedPayoff U 2 0 = 1 - normalizedPayoff U 0 2 := by
    linarith [normalizedPayoff_add_swap hU 0 2]
  have h21 : normalizedPayoff U 2 1 = 1 - normalizedPayoff U 1 2 := by
    linarith [normalizedPayoff_add_swap hU 1 2]
  rw [normalizedPayoff_self hU] at E0 E1 E2
  rw [h10] at E1
  rw [h20, h21] at E2
  have hD' : 1 - 2 * (normalizedPayoff U 0 1 - normalizedPayoff U 0 2 +
      normalizedPayoff U 1 2) ≠ 0 := hD
  ext k
  fin_cases k
  · change q 0 = cyclicFixedPoint U 0
    rw [cyclicFixedPoint_apply_zero, cyclicDenom, eq_div_iff hD']
    linear_combination 2 * E1 - 2 * E2 + (1 - 2 * normalizedPayoff U 1 2) * hs
  · change q 1 = cyclicFixedPoint U 1
    rw [cyclicFixedPoint_apply_one, cyclicDenom, eq_div_iff hD']
    linear_combination 2 * E2 - 2 * E0 + (2 * normalizedPayoff U 0 2 - 1) * hs
  · change q 2 = cyclicFixedPoint U 2
    rw [cyclicFixedPoint_apply_two, cyclicDenom, eq_div_iff hD']
    linear_combination 2 * E0 - 2 * E1 + (1 - 2 * normalizedPayoff U 0 1) * hs

theorem cyclicFixedPoint_spec (hU : ∀ i j, 0 < U i j) (hD : cyclicDenom U ≠ 0) :
    ∑ i, cyclicFixedPoint U i = 1 ∧
      ∀ i, ∑ j, normalizedPayoff U i j * cyclicFixedPoint U j = 1 / 2 := by
  have h10 : normalizedPayoff U 1 0 = 1 - normalizedPayoff U 0 1 := by
    linarith [normalizedPayoff_add_swap hU 0 1]
  have h20 : normalizedPayoff U 2 0 = 1 - normalizedPayoff U 0 2 := by
    linarith [normalizedPayoff_add_swap hU 0 2]
  have h21 : normalizedPayoff U 2 1 = 1 - normalizedPayoff U 1 2 := by
    linarith [normalizedPayoff_add_swap hU 1 2]
  have hD' : 1 - 2 * (normalizedPayoff U 0 1 - normalizedPayoff U 0 2 +
      normalizedPayoff U 1 2) ≠ 0 := hD
  refine ⟨?_, fun i => ?_⟩
  · rw [Fin.sum_univ_three, cyclicFixedPoint_apply_zero, cyclicFixedPoint_apply_one,
      cyclicFixedPoint_apply_two, cyclicDenom]
    field_simp
    ring
  · rw [Fin.sum_univ_three, cyclicFixedPoint_apply_zero, cyclicFixedPoint_apply_one,
      cyclicFixedPoint_apply_two, cyclicDenom]
    fin_cases i
    · simp only [Fin.zero_eta, normalizedPayoff_self hU]
      field_simp
      ring
    · simp only [Fin.mk_one, normalizedPayoff_self hU, h10]
      field_simp
      ring
    · simp only [Fin.reduceFinMk, normalizedPayoff_self hU, h20, h21]
      field_simp
      ring

theorem isFixedPt_of_forall_eq_half {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ∀ i, ∑ j, normalizedPayoff U i j * q j = 1 / 2) :
    IsFixedPt (competitiveMap U) q := by
  ext i
  rw [competitiveMap_apply, hq i]
  ring

private theorem ne_single_of_forall_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : ∀ i, 0 < q i)
    (i : Fin 3) :
    q ≠ EuclideanSpace.single i 1 := by
  intro h
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
  have := hq j
  rw [h, single_apply_ne hj] at this
  exact lt_irrefl 0 this

/-! ### Instability of an interior fixed point -/

-- For positive payoffs, if `∑_i p_i = 1` and `(Ũ p)_j = 1/2` for every `j`, as at an interior
-- fixed point, then `∑_i p_i (Ũ q)_i = 1/2` for every `q` with `∑_j q_j = 1`.
theorem sum_mul_sum_normalizedPayoff_mul (hU : ∀ i j, 0 < U i j)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hfix : ∀ j, ∑ i, normalizedPayoff U j i * p i = 1 / 2) :
    ∑ i, p i * ∑ j, normalizedPayoff U i j * q j = 1 / 2 := by
  have h1 : ∑ i, p i * ∑ j, normalizedPayoff U i j * q j =
      ∑ j, q j * ∑ i, (1 - normalizedPayoff U j i) * p i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have := normalizedPayoff_add_swap hU i j
    rw [show normalizedPayoff U i j = 1 - normalizedPayoff U j i by linarith]
    ring
  have h2 : ∀ j, ∑ i, (1 - normalizedPayoff U j i) * p i = 1 / 2 := fun j => by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, hp, hfix j]
    norm_num
  rw [h1]
  simp_rw [h2]
  rw [← Finset.sum_mul, hq]
  norm_num

-- For positive payoffs and a state `p` of the simplex with `(Ũ p)_j = 1/2` for every `j`, the
-- function `V(q) = ∑_i p_i log q_i` does not increase in one period from a state `q` of the
-- simplex with positive shares.
theorem lyapunov_competitiveMap_le (hU : ∀ i j, 0 < U i j) {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ simplex) (hfix : ∀ j, ∑ i, normalizedPayoff U j i * p i = 1 / 2)
    (hq : q ∈ simplex) (hqpos : ∀ i, 0 < q i) :
    ∑ i, p i * Real.log (competitiveMap U q i) ≤ ∑ i, p i * Real.log (q i) := by
  have hpos : ∀ i, 0 < ∑ j, normalizedPayoff U i j * q j :=
    fun i => sum_normalizedPayoff_mul_pos hU hq i
  have hlog : ∀ i, Real.log (competitiveMap U q i) =
      Real.log (q i) + Real.log (2 * ∑ j, normalizedPayoff U i j * q j) := fun i => by
    rw [competitiveMap_apply, mul_comm 2 (q i), mul_assoc,
      Real.log_mul (hqpos i).ne' (mul_pos two_pos (hpos i)).ne']
  have hkey : ∑ i, p i * Real.log (2 * ∑ j, normalizedPayoff U i j * q j) ≤ 0 := by
    calc ∑ i, p i * Real.log (2 * ∑ j, normalizedPayoff U i j * q j)
        ≤ ∑ i, p i * (2 * ∑ j, normalizedPayoff U i j * q j - 1) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (mul_pos two_pos (hpos i))) (hp.1 i)
      _ = 2 * ∑ i, p i * ∑ j, normalizedPayoff U i j * q j - ∑ i, p i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
          rw [sum_mul_sum_normalizedPayoff_mul hU hp.2 hq.2 hfix, hp.2]
          norm_num
  simp_rw [hlog, mul_add]
  rw [Finset.sum_add_distrib]
  linarith

-- For positive payoffs and a fixed point `p` of the simplex with positive shares, the orbit of
-- every other state of the simplex with positive shares does not converge to `p`.
theorem not_tendsto_of_isFixedPt_of_pos (hU : ∀ i j, 0 < U i j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ simplex) (hppos : ∀ i, 0 < p i) (hfix : IsFixedPt (competitiveMap U) p)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ simplex) (hqpos : ∀ i, 0 < q i) (hne : q ≠ p) :
    ¬ Tendsto (fun n => (competitiveMap U)^[n] q) atTop (𝓝 p) := by
  intro htend
  have hhalf : ∀ j, ∑ i, normalizedPayoff U j i * p i = 1 / 2 :=
    fun j => sum_normalizedPayoff_mul_eq_half hfix (hppos j)
  set V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∑ i, p i * Real.log (x i) with hV
  have hmem := iterate_mem_simplex hU hq
  have hposn : ∀ n i, 0 < (competitiveMap U)^[n] q i := fun n i => iterate_pos hU hq (hqpos i) n
  have hdec : ∀ n, V ((competitiveMap U)^[n] q) ≤ V q := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := lyapunov_competitiveMap_le hU hp hhalf (hmem n) (hposn n)
      simp only [hV] at ih this ⊢
      rw [iterate_succ_apply']
      linarith
  have hlim : Tendsto (fun n => V ((competitiveMap U)^[n] q)) atTop (𝓝 (V p)) := by
    simp only [hV]
    refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
    exact ((Real.continuousAt_log (hppos i).ne').tendsto).comp
      (tendsto_iff_forall_apply.1 htend i)
  have h1 : V p ≤ V q := le_of_tendsto' hlim hdec
  have h2 : V q < V p :=
    MathlibExt.GameTheory.ProperScoring.logScore_lt_of_fullSupport (Fin 3) (fun i => p i)
      (fun i => q i) ((isSimplex_iff _).2 ⟨fun i => (hppos i).le, hp.2⟩)
      ((isSimplex_iff _).2 ⟨fun i => (hqpos i).le, hq.2⟩)
      (fun h => hne (PiLp.ext fun i => congrFun h i)) hqpos
  linarith

theorem exists_near_not_tendsto (hU : ∀ i j, 0 < U i j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ simplex) (hppos : ∀ i, 0 < p i) (hfix : IsFixedPt (competitiveMap U) p) {ε : ℝ}
    (hε : 0 < ε) : ∃ q ∈ simplex, dist q p < ε ∧
      ¬ Tendsto (fun n => (competitiveMap U)^[n] q) atTop (𝓝 p) := by
  set t : ℝ := min (p 1 / 2) (ε / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith [hppos 1]) (by linarith)
  have ht1 : t ≤ p 1 / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 2 := min_le_right _ _
  set q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p 0 + t, p 1 - t, p 2] with hq
  have hq0 : q 0 = p 0 + t := rfl
  have hq1 : q 1 = p 1 - t := rfl
  have hq2 : q 2 = p 2 := rfl
  have hqpos : ∀ i, 0 < q i := fun i => by
    fin_cases i
    · simp only [Fin.zero_eta, hq0]; linarith [hppos 0]
    · simp only [Fin.mk_one, hq1]; linarith [hppos 1]
    · simp only [Fin.reduceFinMk, hq2]; exact hppos 2
  have hqS : q ∈ simplex := by
    refine ⟨fun i => (hqpos i).le, ?_⟩
    have := hp.2
    simp only [Fin.sum_univ_three, hq0, hq1, hq2] at this ⊢
    linarith
  have hqne : q ≠ p := fun h => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    simp only [hq0] at this
    linarith
  refine ⟨q, hqS, ?_, not_tendsto_of_isFixedPt_of_pos hU hp hppos hfix hqS hqpos hqne⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hε]
  simp only [Fin.sum_univ_three, Real.dist_eq, hq0, hq1, hq2]
  have h0 : p 0 + t - p 0 = t := by ring
  have h1 : p 1 - t - p 1 = -t := by ring
  rw [h0, h1, sub_self]
  simp only [abs_neg, abs_zero, sq_abs]
  nlinarith

-- For positive payoffs, a fixed point `p` of the simplex with positive shares is not locally
-- attracting relative to the simplex, that is, not evolutionarily stable.
theorem not_isLocallyAttractingOn_of_isFixedPt_of_pos (hU : ∀ i j, 0 < U i j)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ simplex) (hppos : ∀ i, 0 < p i)
    (hfix : IsFixedPt (competitiveMap U) p) :
    ¬ IsLocallyAttractingOn (competitiveMap U) simplex p := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨q, hq, hd, hnt⟩ := exists_near_not_tendsto hU hp hppos hfix hδ
  exact hnt (h q hq hd)

/-! ### The theorem -/

/-- **Fixed points, dominance and instability of the purely competitive map.** Let `U = (u_ij)` be
a real `3 × 3` payoff matrix with `u_ij > 0` for all `i, j` and `u_ij ≠ u_ji` for `i ≠ j`, let
`ũ_ij = u_ij / (u_ij + u_ji)` (`normalizedPayoff`), and let `T` be the purely competitive map
`p ↦ (2 p_i (Ũ p)_i)_i` on the Euclidean space `ℝ³` (`competitiveMap`). Write
`Δ³ = {p | p_i ≥ 0 for all i, ∑_i p_i = 1}` for the simplex of population states, `e_i` for the
pure state with `p_i = 1` and the other two shares `0`, and call type `i` dominant when
`ũ_ij > 1/2` for every `j ≠ i` (`IsDominant`). Call a fixed point `p` evolutionarily stable when
there is `δ > 0` such that `T^n q → p` as `n → ∞` for every `q ∈ Δ³` at Euclidean distance less
than `δ` from `p` (`IsLocallyAttractingOn T Δ³ p`). Then:

1. every pure state is a fixed point of `T`;
2. for every type `i`: type `i` is dominant if and only if `u_ij > u_ji` for every `j ≠ i`;
   `e_i` is evolutionarily stable if and only if type `i` is dominant; and if type `i` is
   dominant, the fixed points of `T` in `Δ³` are exactly the three pure states, and for `p ∈ Δ³`
   the orbit `T^n p` converges to `e_i` if and only if `p_i > 0`;
3. if no type is dominant, `T` has exactly one fixed point in `Δ³` other than the pure states,
   and every such fixed point lies in the interior of `Δ³`: `p_i > 0` for every `i`;
4. every fixed point `p ∈ Δ³` with `p_i > 0` for every `i` is unstable: for every `ε > 0` some
   `q ∈ Δ³` at Euclidean distance less than `ε` from `p` has an orbit `T^n q` that does not
   converge to `p`.

Veller and Rajpaul's Theorem 3 assumes `ũ_12 > 1/2`, `ũ_13 < 1/2` and `ũ_23 > 1/2` (their
types 1, 2, 3 are 0, 1, 2 here), and they note that a permutation of the indices gives the other
case with no dominant type. Correction: their Theorem 2 states that a dominant `e_i` is globally
attracting, which by their Definition 3 means that the orbit of every state other than the other
fixed points converges to `e_i`. This fails for the states with `p_i = 0` other than the two
pure states with `p_i = 0`, whose share `p_i` stays `0` along the orbit; the last part of
clause 2 gives the states whose orbits converge to `e_i`.

Source: C. Veller and V. Rajpaul, *Phys. Rev. E* 86(4) (2012) 041907, numbering of
arXiv:1208.2583v2 (the version read): Section III.B, Definitions 1–3 and Theorems 1–4. -/
theorem fixedPoints_dominance_instability (hU : ∀ i j, 0 < U i j)
    (hne : ∀ i j, i ≠ j → U i j ≠ U j i) :
    (∀ i, IsFixedPt (competitiveMap U) (EuclideanSpace.single i 1)) ∧
    (∀ i, (IsDominant U i ↔ ∀ j, j ≠ i → U j i < U i j) ∧
      (IsLocallyAttractingOn (competitiveMap U) simplex (EuclideanSpace.single i 1) ↔
        IsDominant U i) ∧
      (IsDominant U i →
        (∀ p ∈ simplex, IsFixedPt (competitiveMap U) p ↔ ∃ j, p = EuclideanSpace.single j 1) ∧
        ∀ p ∈ simplex, Tendsto (fun n => (competitiveMap U)^[n] p) atTop
          (𝓝 (EuclideanSpace.single i 1)) ↔ 0 < p i)) ∧
    ((∀ i, ¬ IsDominant U i) →
      (∃! p, p ∈ simplex ∧ (∀ i, p ≠ EuclideanSpace.single i 1) ∧
        IsFixedPt (competitiveMap U) p) ∧
      ∀ p ∈ simplex, (∀ i, p ≠ EuclideanSpace.single i 1) → IsFixedPt (competitiveMap U) p →
        ∀ i, 0 < p i) ∧
    ∀ p ∈ simplex, (∀ i, 0 < p i) → IsFixedPt (competitiveMap U) p →
      ∀ ε > 0, ∃ q ∈ simplex, dist q p < ε ∧
        ¬ Tendsto (fun n => (competitiveMap U)^[n] q) atTop (𝓝 p) := by
  -- under `hU` and `hne`, the non-pure fixed points of the simplex are interior
  have hint : ∀ p ∈ simplex, (∀ i, p ≠ EuclideanSpace.single i 1) →
      IsFixedPt (competitiveMap U) p → ∀ i, 0 < p i := by
    intro p hp hnp hfix i
    rcases (hp.1 i).lt_or_eq with h | h
    · exact h
    · obtain ⟨j, hj⟩ := exists_eq_single_of_isFixedPt_of_eq_zero hU hne hp hfix h.symm
      exact absurd hj (hnp j)
  refine ⟨isFixedPt_single hU, fun i => ⟨?_, isLocallyAttractingOn_iff_isDominant hU hne i,
    fun hd => ⟨fun p hp => isFixedPt_iff_of_isDominant hU hne hd hp, fun p hp => ?_⟩⟩,
    fun hnd => ⟨?_, hint⟩, fun p hp hppos hfix ε hε => exists_near_not_tendsto hU hp hppos hfix hε⟩
  · exact forall₂_congr fun j _ => half_lt_normalizedPayoff_iff hU i j
  · refine ⟨fun h => ?_, fun h => tendsto_single_of_isDominant hU hd hp h⟩
    by_contra hle
    exact not_tendsto_single_of_eq_zero (le_antisymm (not_lt.mp hle) (hp.1 i)) h
  · obtain ⟨hD, hpos⟩ := cyclicFixedPoint_pos_and_denom (cyclic_of_forall_not_isDominant hU hne hnd)
    obtain ⟨hsum, hhalf⟩ := cyclicFixedPoint_spec hU hD
    refine ⟨cyclicFixedPoint U, ⟨⟨fun i => (hpos i).le, hsum⟩, ne_single_of_forall_pos hpos,
      isFixedPt_of_forall_eq_half hhalf⟩, ?_⟩
    rintro q ⟨hq, hnq, hfix⟩
    have hqpos := hint q hq hnq hfix
    exact eq_cyclicFixedPoint_of_forall_eq_half hU hD hq.2
      fun i => sum_normalizedPayoff_mul_eq_half hfix (hqpos i)

end Domains.Biology.Dynamics.PurelyCompetitive
