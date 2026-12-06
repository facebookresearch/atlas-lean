/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Basic

/-! # Stationary cooperation probabilities under crosstalk -/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.CrosstalkStationaryCooperationWanted

/-- `wbar w i = ∑ j, w i j`: the probability that the next round involves player `i`. -/
noncomputable def wbar (N : ℕ) (w : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, w i j

/-- Average cooperation state of player `i` towards its previous co-player,
`∑ k, (w i k / wbar w i) * y i k`. Terms with `w i k = 0` vanish. -/
noncomputable def prevCoop (N : ℕ) (w : Fin N → Fin N → ℝ)
    (y : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ k, (w i k / wbar N w i) * y i k

/-- **Stationary cooperation probabilities under crosstalk.** `N` players meet in pairs:
per round, pair `i ≠ j` plays with probability `w i j = w j i ≥ 0`, with `w i i = 0`
and `∑ i, ∑ j, (if i < j then w i j else 0) = 1`. Each player `i` uses a reactive
strategy `(p i, q i) ∈ [0, 1]²`, moving to state `C` towards a co-player with
probability `p i` after that co-player cooperated and `q i` after it defected.
Crosstalk of rate `γ ∈ [0, 1]` means each player acts with probability `1 - γ` on
the state towards the current co-player and with probability `γ` on the state
updated in its own previous round. If `y t i j` is the probability that `i` is in
state `C` towards `j` at time `t` and `yprev t j` that `j` is in state `C` towards
its previous co-player, the source's Eq. (1) recursion holds for every `i ≠ j`:
`y (t+1) i j = (1 - w i j) * y t i j + (1 - γ) * w i j * (y t j i * p i +
(1 - y t j i) * q i) + γ * w i j * (yprev t j * p i + (1 - yprev t j) * q i)`.
In a steady state (`y (t+1) = y t` and `yprev t i` the `w`-average of `y t i`),
and with every player taking part in some interaction (`0 < wbar w i` for all
`i`), the stationary cooperation probabilities solve, for every ordered pair
`i ≠ j` with `0 < w i j` (one equation per such pair; pairs with `w i j = 0`
never change and contribute no equation), the inhomogeneous linear system of the
source's Eq. (2):
`y t i j - (1 - γ) * (p i - q i) * y t j i -
γ * (p i - q i) * prevCoop w (y t) j = q i`.
Moreover there are `N * (N - 1)` equations (the set `{(i, j) | i ≠ j ∧ 0 < w i j}`
has cardinality `N * (N - 1)`) if and only if every off-diagonal meeting weight
is positive.
The requirements `0 < w i j` for each equation and `0 < wbar w i` for each
player are added by this page: the source's Eq. (2) divides its Eq. (1) by
`w i j` and its `y i` divides by `wbar w i`. The hypothesis `2 ≤ N` (pairs must
exist) is supplied.

Source: J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee, M. A. Nowak,
"Crosstalk in concurrent repeated games impedes direct reciprocity and requires
stronger levels of forgiveness", Nature Communications 9 (2018) 555, Methods,
"Analytical derivation of steady-state payoffs", Eqs. (1) and (2),
https://doi.org/10.1038/s41467-017-02721-8 (PMC5803203). -/
public theorem_wanted stationary_cooperation_under_crosstalk
    (N : ℕ) (hN : 2 ≤ N)
    (w : Fin N → Fin N → ℝ)
    (w_symm : ∀ i j, w i j = w j i)
    (w_nonneg : ∀ i j, 0 ≤ w i j)
    (w_diag : ∀ i, w i i = 0)
    (w_norm : (∑ i : Fin N, ∑ j : Fin N, (if i < j then w i j else 0)) = 1)
    (w_pos : ∀ i, 0 < wbar N w i)
    (p q : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (y : ℕ → Fin N → Fin N → ℝ) (yprev : ℕ → Fin N → ℝ)
    (hrec : ∀ t i j, i ≠ j →
      y (t + 1) i j = (1 - w i j) * y t i j +
        (1 - γ) * w i j * (y t j i * p i + (1 - y t j i) * q i) +
        γ * w i j * (yprev t j * p i + (1 - yprev t j) * q i))
    (t : ℕ)
    (hstat : ∀ i j, i ≠ j → y (t + 1) i j = y t i j)
    (hprev : ∀ i, yprev t i = prevCoop N w (y t) i) :
    (∀ i j, i ≠ j → 0 < w i j →
      y t i j - (1 - γ) * (p i - q i) * y t j i -
        γ * (p i - q i) * prevCoop N w (y t) j = q i) ∧
    (Set.ncard {(i, j) : Fin N × Fin N | i ≠ j ∧ 0 < w i j} = N * (N - 1) ↔
      ∀ i j, i ≠ j → 0 < w i j)

end WantedExt.Biology.CrosstalkStationaryCooperationWanted
