/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pairwise SIRS model on a homogeneous network

On a network in which every node has degree `n`, nodes are susceptible (`S`), infected (`I`)
or recovered (`R`); infection passes along each `S`–`I` edge at rate `β`, infected nodes recover
at rate `γ` and recovered nodes lose immunity at rate `ε`. Write `[X]` for the fraction of nodes
in state `X` and `[XY]` for the number of edges from a node in state `X` to one in state `Y`,
divided by the number of nodes (an edge between two nodes in the same state is counted twice).
Closing the edge equations with the pair approximation
`[XYZ] ≈ ((n - 1) / n) [XY][YZ] / [Y]` and eliminating `[R]`, `[SR]`, `[IR]` and `[RR]` through
`[S] + [I] + [R] = 1` and the degree constraints

  `[SS] + [SI] + [SR] = n[S]`, `[SI] + [II] + [IR] = n[I]`, `[SR] + [IR] + [RR] = n[R]`

leaves a system of five ODEs for `([S], [I], [SS], [SI], [II])`.

## Main definitions

* `field n β γ ε`: the right-hand side of the five ODEs.
* `omega n`: the region of Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi's Lemma 2.
* `stateSpace n`: that region with the constraint `[RR] ≥ 0` added.
* `dfe n`: the disease-free state `(1, 0, n, 0, 0)`.
* `ngmF n β`, `ngmV β γ ε`: the transmission and transition matrices of the source's
  next-generation matrix, on the infected variables `([SI], [II]/2, [IR])`.
* `toCoords n`, `ofCoords n`: the change of coordinates to infected variables
  `([SI], [II]/2, [IR])` and uninfected ones `([S], [SS])`, and its inverse.

## Main results

* `field_dfe`: the disease-free state is an equilibrium.
* `dfe_mem_stateSpace`, `stateSpace_subset_omega`.
* `ofCoords_toCoords`, `toCoords_ofCoords`: the two coordinate maps are inverse to each other
  (for `n ≠ 0`).

## References

* H. Jardón-Kojakhmetov, C. Kuehn, A. Pugliese and M. Sensi, *A geometric analysis of the SIRS
  epidemiological model on a homogeneous network*, J. Math. Biol. 83 (2021), Article 37,
  Eqs. (5)–(8), (13) and the proof of Proposition 1, https://doi.org/10.1007/s00285-021-01664-5.
* I. Z. Kiss, J. C. Miller and P. L. Simon, *Mathematics of Epidemics on Networks*, Springer
  (2017), §4.2.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.PairwiseSIRS

/-- **Pairwise SIRS equations** on a network in which every node has degree `n`, with infection
rate `β`, recovery rate `γ` and waning rate `ε` (Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi 2021,
Eqs. (8a)–(8e)). The state `x` lists `([S], [I], [SS], [SI], [II])` (indices `0` to `4`) and the
right-hand side is

* `[S]' = -β[SI] + ε(1 - [S] - [I])`,
* `[I]' = β[SI] - γ[I]`,
* `[SS]' = 2ε(n[S] - [SS] - [SI]) - 2β((n - 1)/n)[SS][SI]/[S]`,
* `[SI]' = -(γ + β)[SI] + ε(n[I] - [SI] - [II]) + β((n - 1)/n)([SS][SI] - [SI]²)/[S]`,
* `[II]' = 2β[SI] - 2γ[II] + 2β((n - 1)/n)[SI]²/[S]`.

Each quotient by `[S]` is `0` when `[S] = 0` (as is `(n - 1)/n` when `n = 0`). In the source's
region `Ω` (Lemma 2), `[S] = 0` forces `[SS] = [SI] = 0`, and `0` is the limit of the quotients
there. -/
noncomputable def field (n : ℕ) (β γ ε : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-β * x 3 + ε * (1 - x 0 - x 1),
    β * x 3 - γ * x 1,
    2 * ε * (n * x 0 - x 2 - x 3) - 2 * β * ((n - 1) / n) * (x 2 * x 3 / x 0),
    -(γ + β) * x 3 + ε * (n * x 1 - x 3 - x 4) +
      β * ((n - 1) / n) * ((x 2 * x 3 - x 3 ^ 2) / x 0),
    2 * β * x 3 - 2 * γ * x 4 + 2 * β * ((n - 1) / n) * (x 3 ^ 2 / x 0)]

/-- **The region of Lemma 2** of Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, Eq. (13)): the
states `x = ([S], [I], [SS], [SI], [II])` with nonnegative entries, `[S] + [I] ≤ 1`,
`[SS] + [SI] ≤ n[S]` and `[SI] + [II] ≤ n[I]`. The last two say `[SR] ≥ 0` and `[IR] ≥ 0`. -/
def omega (n : ℕ) : Set (Fin 5 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ 1 ∧ x 2 + x 3 ≤ n * x 0 ∧ x 3 + x 4 ≤ n * x 1}

/-- **The state space of the pairwise SIRS equations**: the states of the region `Ω` of
Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, Lemma 2; nonnegative entries, `[S] + [I] ≤ 1`,
`[SS] + [SI] ≤ n[S]` and `[SI] + [II] ≤ n[I]`) with `[RR] ≥ 0`, where
`[RR] = n[R] - [SR] - [IR]` with `[R] = 1 - [S] - [I]`, `[SR] = n[S] - [SS] - [SI]` and
`[IR] = n[I] - [SI] - [II]`; that is,
`(n[S] - [SS] - [SI]) + (n[I] - [SI] - [II]) ≤ n(1 - [S] - [I])`. -/
def stateSpace (n : ℕ) : Set (Fin 5 → ℝ) :=
  {x | x ∈ omega n ∧ (n * x 0 - x 2 - x 3) + (n * x 1 - x 3 - x 4) ≤ n * (1 - x 0 - x 1)}

/-- **The disease-free state** `([S], [I], [SS], [SI], [II]) = (1, 0, n, 0, 0)`. -/
def dfe (n : ℕ) : Fin 5 → ℝ :=
  ![1, 0, n, 0, 0]

/-- **The transmission matrix** of the next-generation matrix of the pairwise SIRS equations, on
the infected variables `([SI], [II]/2, [IR])`: the entry in the first row and column is
`β(n - 1)` and every other entry is `0` (Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi 2021, proof of
Proposition 1, matrix `M`). -/
def ngmF (n : ℕ) (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![β * (n - 1), 0, 0; 0, 0, 0; 0, 0, 0]

/-- **The transition matrix** of the next-generation matrix of the pairwise SIRS equations, on
the infected variables `([SI], [II]/2, [IR])` (Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi 2021,
proof of Proposition 1, matrix `V`):

  `[[γ + β, 0, -ε], [-β, 2γ, 0], [0, -2γ, γ + ε]]`. -/
def ngmV (β γ ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![γ + β, 0, -ε; -β, 2 * γ, 0; 0, -2 * γ, γ + ε]

/-- **Infected and uninfected coordinates** of a state `x = ([S], [I], [SS], [SI], [II])`: the
infected coordinates (`Sum.inl 0`, `Sum.inl 1`, `Sum.inl 2`) are `[SI]`, `[II]/2` and
`[IR] = n[I] - [SI] - [II]`, and the uninfected ones (`Sum.inr 0`, `Sum.inr 1`) are `[S]` and
`[SS]`. -/
noncomputable def toCoords (n : ℕ) (x : Fin 5 → ℝ) : Fin 3 ⊕ Fin 2 → ℝ :=
  Sum.elim ![x 3, x 4 / 2, n * x 1 - x 3 - x 4] ![x 0, x 2]

/-- **The state with given infected and uninfected coordinates**: from `[SI]`, `[II]/2`, `[IR]`
(`Sum.inl 0`, `Sum.inl 1`, `Sum.inl 2`) and `[S]`, `[SS]` (`Sum.inr 0`, `Sum.inr 1`), the state
`([S], ([SI] + [II] + [IR])/n, [SS], [SI], [II])`, with `[I] = 0` when `n = 0`. For `n ≠ 0`
it inverts the passage to infected and uninfected coordinates. -/
noncomputable def ofCoords (n : ℕ) (y : Fin 3 ⊕ Fin 2 → ℝ) : Fin 5 → ℝ :=
  ![y (Sum.inr 0), (y (Sum.inl 0) + 2 * y (Sum.inl 1) + y (Sum.inl 2)) / n, y (Sum.inr 1),
    y (Sum.inl 0), 2 * y (Sum.inl 1)]

/-- The disease-free state `(1, 0, n, 0, 0)` is an equilibrium of the pairwise SIRS equations,
for all parameters. -/
theorem field_dfe (n : ℕ) (β γ ε : ℝ) : field n β γ ε (dfe n) = 0 := by
  ext i
  fin_cases i <;> simp [field, dfe]

/-- The disease-free state `(1, 0, n, 0, 0)` lies in the state space. -/
theorem dfe_mem_stateSpace (n : ℕ) : dfe n ∈ stateSpace n := by
  refine ⟨⟨fun i => ?_, ?_, ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp [dfe]
  · simp [dfe]
  · simp [dfe]
  · simp [dfe]
  · simp [dfe]

/-- The state space lies in the region of Lemma 2. -/
theorem stateSpace_subset_omega (n : ℕ) : stateSpace n ⊆ omega n := fun _ hx => hx.1

/-- For `n ≠ 0`, `ofCoords n` recovers a state from its infected and uninfected coordinates. -/
theorem ofCoords_toCoords {n : ℕ} (hn : n ≠ 0) (x : Fin 5 → ℝ) :
    ofCoords n (toCoords n x) = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext i
  fin_cases i <;> simp [ofCoords, toCoords]
  · field_simp
    ring
  · ring

/-- For `n ≠ 0`, `toCoords n` recovers the infected and uninfected coordinates of the state
`ofCoords n y`. -/
theorem toCoords_ofCoords {n : ℕ} (hn : n ≠ 0) (y : Fin 3 ⊕ Fin 2 → ℝ) :
    toCoords n (ofCoords n y) = y := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext i
  rcases i with i | i <;> fin_cases i <;> simp [ofCoords, toCoords]
  field_simp
  ring

end Domains.Biology.Epidemiology.PairwiseSIRS
