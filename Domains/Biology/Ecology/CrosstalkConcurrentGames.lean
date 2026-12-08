/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Stationary cooperation under crosstalk in concurrent repeated games

`N` players play concurrent repeated games: in each round the pair `{i, j}` meets with
probability `w i j = w j i ≥ 0`, where `w i i = 0` and `∑_{i<j} w i j = 1`. Player `i` uses a
reactive strategy `(p i, q i) ∈ [0, 1]²` and keeps a state, `C` or `D`, towards each co-player,
which becomes `C` after a round with probability `p i` if that co-player cooperated and `q i` if
it defected. With crosstalk rate `γ ∈ [0, 1]`, a player acts with probability `γ` on the state it
updated in its own previous round, rather than on its state towards the current co-player.

The source's Eq. (1) computes the probability that player `i` is in state `C` towards player `j`
at time `t + 1` as `crosstalkStep w γ p q y z i j`, from the probabilities `y i j` of these
events at time `t` and the probabilities `z i` that player `i` is in state `C` towards its
previous co-player at time `t`. In a steady state the source takes `z i` to be
`averageState w y i`, the average of the `y i k` with weights `w i k / ∑ l, w i l`.

For real weights with `w i j = w j i ≥ 0` and `w i i = 0`, the theorem
`crosstalk_stationary_cooperation` states that the steady states are exactly the solutions of the
inhomogeneous linear system of the source's Eq. (2), one equation for each ordered pair `i ≠ j`
with `w i j > 0` (`SolvesCrosstalkSystem`), that the entries `y i j` with `w i j = 0` never
change under the recursion and never enter that system, and that the system has `N (N - 1)`
equations exactly when `w i j > 0` for all `i ≠ j`.

## Main definitions

* `averageState w y i`: the average of player `i`'s states `y i k` with weights `w i k`, as
  Mathlib's center of mass `Finset.univ.centerMass (w i) (y i)` (`0` when `∑ l, w i l = 0`).
* `crosstalkStep w γ p q y z`: one step of the crosstalk recursion, the source's Eq. (1).
* `SolvesCrosstalkSystem w γ p q y`: the states `y` solve the linear system of the source's
  Eq. (2), for the ordered pairs `i ≠ j` with `w i j > 0`.

## Main results

* `crosstalk_stationary_cooperation`: for real weights with `w i j = w j i ≥ 0` and `w i i = 0`,
  a state is a steady state of the recursion exactly when it solves the linear system; the
  recursion leaves `y i j` unchanged when `w i j = 0`; changing such entries changes neither
  property; and the system has `N (N - 1)` equations exactly when `w i j > 0` for all `i ≠ j`.

## Implementation notes

The recursion takes the previous co-player states `z` as an argument: in the source's Eq. (1),
the probability that player `j` is in state `C` towards its previous co-player at time `t` is a
separate quantity of the process, which the source expresses by the average state only in the
steady state. A state is a function on all ordered pairs, the diagonal included; when
`w i i = 0`, the recursion leaves `y i i` unchanged and the system never involves it.

All parameters are real, and the main theorem assumes only `w i j = w j i ≥ 0` and `w i i = 0`:
neither `∑_{i<j} w i j = 1`, nor `∑ l, w i l > 0`, nor `p i, q i, γ ∈ [0, 1]`. For such weights,
whenever an average state `averageState w y j` enters an equation of the system, `w i j > 0` for
some `i`, so `∑ l, w j l ≥ w j i > 0` and the average is a genuine weighted average.

Supporting public results: `averageState_eq_sum` (the source's form of the average state),
`crosstalkStep_eq_self_iff` (the fixed-point equation of one entry), `crosstalkStep_of_eq_zero`,
`averageState_congr` (from Mathlib's `Finset.centerMass_congr_fun`) and
`solvesCrosstalkSystem_congr`.

## References

* J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, "Crosstalk in concurrent
  repeated games impedes direct reciprocity and requires stronger levels of forgiveness",
  Nature Communications 9 (2018), 555, Methods, "Analytical derivation of steady-state payoffs",
  Eqs. (1) and (2). https://doi.org/10.1038/s41467-017-02721-8
-/

@[expose] public section

namespace Domains.Biology.Ecology.CrosstalkConcurrentGames

open Finset

variable {N : ℕ}

/-- **Average state of a player in the crosstalk model.** For real weights `w i j` and real states
`y i j` of `N` players, the average state of player `i` is Mathlib's center of mass
`Finset.univ.centerMass (w i) (y i) = (∑ l, w i l)⁻¹ * ∑ k, w i k * y i k` of its states with
weights `w i k`, with the convention `0⁻¹ = 0`, so that it is `0` when `∑ l, w i l = 0`. It is
the source's `∑ k, (w i k / w̄ i) y i k`, where `w̄ i = ∑ l, w i l` (`averageState_eq_sum`).

When `w i j` is the probability that players `i` and `j` meet in a round, `w̄ i > 0`, and
`y i k` is the stationary probability that player `i` is in state `C` towards player `k`, this is
the source's expression for the stationary probability that player `i` is in state `C` towards
its previous co-player.

Source: J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, Nature Communications
9 (2018), 555, Methods, "Analytical derivation of steady-state payoffs" (the steady-state
`y_i`). -/
noncomputable def averageState (w y : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  univ.centerMass (w i) (y i)

/-- **Crosstalk recursion for the states of concurrent repeated games.** For real weights `w i j`,
a real crosstalk rate `γ`, real numbers `p i` and `q i` (the parameters of player `i`'s reactive
strategy), real states `y i j` and real previous co-player states `z i` of `N` players, the next
state of player `i` towards player `j` is
`(1 - w i j) y i j + w i j c i j`, where
`c i j = (1 - γ) (y j i p i + (1 - y j i) q i) + γ (z j p i + (1 - z j) q i)`.

The source's Eq. (1) computes, by this formula, the probability that player `i` is in state `C`
towards player `j` at time `t + 1`, when `w i j` is the probability that players `i` and `j`
meet in a round, `(p i, q i) ∈ [0, 1]²` and `γ ∈ [0, 1]`, `y i j` is that probability at time
`t`, and `z i` is the probability that player `i` is in state `C` towards its previous co-player
at time `t`.

Source: J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, Nature Communications
9 (2018), 555, Methods, Eq. (1). -/
def crosstalkStep (w : Fin N → Fin N → ℝ) (γ : ℝ) (p q : Fin N → ℝ) (y : Fin N → Fin N → ℝ)
    (z : Fin N → ℝ) (i j : Fin N) : ℝ :=
  (1 - w i j) * y i j + (1 - γ) * w i j * (y j i * p i + (1 - y j i) * q i) +
    γ * w i j * (z j * p i + (1 - z j) * q i)

/-- **Linear system of the crosstalk model.** For real weights `w i j`, a real crosstalk rate `γ`
and real numbers `p i` and `q i` (the parameters of player `i`'s reactive strategy) of `N`
players, real states `y i j` solve the linear system of the crosstalk model when
`y i j - (1 - γ) (p i - q i) y j i - γ (p i - q i) ȳ j = q i`
for every ordered pair `i ≠ j` with `w i j > 0`, where `ȳ j = averageState w y j`. There is one
equation for each such pair, and none for `i = j` or for a pair with `w i j ≤ 0`.

Source: J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, Nature Communications
9 (2018), 555, Methods, Eq. (2), which the source writes for all `N (N - 1)` ordered pairs
`i ≠ j`; the restriction to the pairs with `w i j > 0`, for which the source's division by
`w i j` is valid, is made here. -/
def SolvesCrosstalkSystem (w : Fin N → Fin N → ℝ) (γ : ℝ) (p q : Fin N → ℝ)
    (y : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 < w i j →
    y i j - (1 - γ) * (p i - q i) * y j i - γ * (p i - q i) * averageState w y j = q i

/- The average state is the source's sum `∑ k, (w i k / w̄ i) y i k`, where `w̄ i = ∑ l, w i l`. -/
theorem averageState_eq_sum (w y : Fin N → Fin N → ℝ) (i : Fin N) :
    averageState w y i = ∑ k, w i k / (∑ l, w i l) * y i k := by
  rw [averageState, centerMass, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  ring

variable {w : Fin N → Fin N → ℝ}

section Entries

variable {γ : ℝ} {p q : Fin N → ℝ}

/- One entry of the recursion is fixed exactly when `w i j = 0` or the equation of the pair
`(i, j)` holds with the previous co-player state `z j` in place of the average state. -/
theorem crosstalkStep_eq_self_iff (y : Fin N → Fin N → ℝ) (z : Fin N → ℝ) (i j : Fin N) :
    crosstalkStep w γ p q y z i j = y i j ↔
      w i j = 0 ∨ y i j - (1 - γ) * (p i - q i) * y j i - γ * (p i - q i) * z j = q i := by
  have h : crosstalkStep w γ p q y z i j - y i j =
      w i j * (q i - (y i j - (1 - γ) * (p i - q i) * y j i - γ * (p i - q i) * z j)) := by
    unfold crosstalkStep
    ring
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero]
  exact or_congr_right eq_comm

/- If `w i j = 0`, the recursion leaves the entry `y i j` unchanged. -/
theorem crosstalkStep_of_eq_zero {i j : Fin N} (hij : w i j = 0) (y : Fin N → Fin N → ℝ)
    (z : Fin N → ℝ) : crosstalkStep w γ p q y z i j = y i j :=
  (crosstalkStep_eq_self_iff y z i j).2 (Or.inl hij)

/- The average state of player `i` depends only on the states `y i k` with `w i k ≠ 0`, by
Mathlib's `Finset.centerMass_congr_fun`. -/
theorem averageState_congr {y y' : Fin N → Fin N → ℝ} {i : Fin N}
    (h : ∀ k, w i k ≠ 0 → y i k = y' i k) : averageState w y i = averageState w y' i :=
  centerMass_congr_fun fun k _ hk => h k hk

/- For symmetric weights, the linear system depends only on the states `y i j` with
`w i j ≠ 0`. -/
theorem solvesCrosstalkSystem_congr (hsymm : ∀ i j, w i j = w j i) {y y' : Fin N → Fin N → ℝ}
    (h : ∀ i j, w i j ≠ 0 → y i j = y' i j) :
    SolvesCrosstalkSystem w γ p q y ↔ SolvesCrosstalkSystem w γ p q y' := by
  have key : ∀ {y y' : Fin N → Fin N → ℝ}, (∀ i j, w i j ≠ 0 → y i j = y' i j) →
      SolvesCrosstalkSystem w γ p q y → SolvesCrosstalkSystem w γ p q y' := by
    intro y y' h hy i j hne hpos
    have hij : w i j ≠ 0 := hpos.ne'
    have hji : w j i ≠ 0 := by rwa [← hsymm i j]
    rw [← h i j hij, ← h j i hji, ← averageState_congr (h j)]
    exact hy i j hne hpos
  exact ⟨key h, key fun i j hij => (h i j hij).symm⟩

end Entries

/-- **Steady states of the crosstalk recursion are the solutions of a linear system.** Let `N`
players have real weights `w i j` with `w i j = w j i ≥ 0` and `w i i = 0`, and let `γ`, `p i`,
`q i` be reals. Call a real state `y` a steady state when it is a fixed point of the crosstalk
recursion `crosstalkStep` with each previous co-player state `z i` equal to the average state
`ȳ i = averageState w y i`, that is, `crosstalkStep w γ p q y ȳ = y`. Then:

1. `y` is a steady state if and only if it solves the linear system `SolvesCrosstalkSystem`,
   `y i j - (1 - γ) (p i - q i) y j i - γ (p i - q i) ȳ j = q i` for every ordered pair `i ≠ j`
   with `w i j > 0`;
2. if `w i j = 0`, the recursion leaves `y i j` unchanged, whatever the states `y` and the
   previous co-player states `z`;
3. two states that agree at every pair with `w i j ≠ 0` are both steady states or neither: every
   value of an entry `y i j` with `w i j = 0` is stationary;
4. two such states both solve the linear system or neither: such `y i j` never enter it;
5. the number of ordered pairs `i ≠ j` with `w i j > 0`, which is the number of equations of the
   system, is `N (N - 1)` exactly when `w i j > 0` for all `i ≠ j`.

No other assumption is made: neither `∑_{i<j} w i j = 1`, nor `∑ l, w i l > 0`, nor
`p i, q i, γ ∈ [0, 1]`.

Source: J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, Nature Communications
9 (2018), 555, Methods, Eqs. (1) and (2): item 1 is the source's passage from Eq. (1) to Eq. (2),
for the pairs with `w i j > 0`; items 2 to 5 are derived here. -/
theorem crosstalk_stationary_cooperation (γ : ℝ) (p q : Fin N → ℝ) (hnonneg : ∀ i j, 0 ≤ w i j)
    (hsymm : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0) :
    (∀ y : Fin N → Fin N → ℝ,
      crosstalkStep w γ p q y (averageState w y) = y ↔ SolvesCrosstalkSystem w γ p q y) ∧
    (∀ i j, w i j = 0 → ∀ (y : Fin N → Fin N → ℝ) (z : Fin N → ℝ),
      crosstalkStep w γ p q y z i j = y i j) ∧
    (∀ y y' : Fin N → Fin N → ℝ, (∀ i j, w i j ≠ 0 → y i j = y' i j) →
      (crosstalkStep w γ p q y (averageState w y) = y ↔
        crosstalkStep w γ p q y' (averageState w y') = y')) ∧
    (∀ y y' : Fin N → Fin N → ℝ, (∀ i j, w i j ≠ 0 → y i j = y' i j) →
      (SolvesCrosstalkSystem w γ p q y ↔ SolvesCrosstalkSystem w γ p q y')) ∧
    (#{ij ∈ (univ : Finset (Fin N)).offDiag | 0 < w ij.1 ij.2} = N * (N - 1) ↔
      ∀ i j, i ≠ j → 0 < w i j) := by
  have steady : ∀ y : Fin N → Fin N → ℝ,
      crosstalkStep w γ p q y (averageState w y) = y ↔ SolvesCrosstalkSystem w γ p q y := by
    intro y
    constructor
    · intro h i j _ hpos
      rcases (crosstalkStep_eq_self_iff y _ i j).1 (congrFun (congrFun h i) j) with h0 | h1
      · exact absurd h0 hpos.ne'
      · exact h1
    · intro h
      funext i j
      rcases (hnonneg i j).eq_or_lt with h0 | hpos
      · exact crosstalkStep_of_eq_zero h0.symm y _
      · refine (crosstalkStep_eq_self_iff y _ i j).2 (Or.inr (h i j ?_ hpos))
        rintro rfl
        exact hpos.ne' (hdiag i)
  have system : ∀ y y' : Fin N → Fin N → ℝ, (∀ i j, w i j ≠ 0 → y i j = y' i j) →
      (SolvesCrosstalkSystem w γ p q y ↔ SolvesCrosstalkSystem w γ p q y') :=
    fun _ _ h => solvesCrosstalkSystem_congr hsymm h
  refine ⟨steady, fun i j hij y z => crosstalkStep_of_eq_zero hij y z,
    fun y y' h => by rw [steady, steady, system y y' h], system, ?_⟩
  have hcard : #(univ : Finset (Fin N)).offDiag = N * (N - 1) := by
    rw [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
  rw [← hcard, card_filter_eq_iff]
  simp only [mem_offDiag, mem_univ, true_and, Prod.forall]

end Domains.Biology.Ecology.CrosstalkConcurrentGames
