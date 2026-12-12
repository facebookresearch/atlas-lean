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
public import MathlibExt.Analysis.ODE.LaSalle
public import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.Deriv.Slope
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

open Set Filter Topology MathlibExt.Analysis.ODE
open scoped NNReal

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

/-! ### Lipschitz continuity on the region of Lemma 2 -/

/-- The quotient `a b / s` is Lipschitz on `{0 ≤ a ≤ c s, 0 ≤ b ≤ c s}`: for two such triples,
`|a b / s - a' b' / s'| ≤ c |a - a'| + c |b - b'| + c² |s - s'|` (with `a b / s = 0` when
`s = 0`). -/
private theorem abs_mul_div_sub_mul_div_le {c a b s a' b' s' : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (has : a ≤ c * s) (hbs : b ≤ c * s)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (has' : a' ≤ c * s') (hbs' : b' ≤ c * s') :
    |a * b / s - a' * b' / s'| ≤ c * |a - a'| + c * |b - b'| + c ^ 2 * |s - s'| := by
  have hR : 0 ≤ c * |a - a'| + c * |b - b'| + c ^ 2 * |s - s'| := by positivity
  rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt s' 0 with hs' | hs'
  · have h1 : a = 0 := le_antisymm (has.trans (mul_nonpos_of_nonneg_of_nonpos hc hs)) ha
    have h2 : a' = 0 := le_antisymm (has'.trans (mul_nonpos_of_nonneg_of_nonpos hc hs')) ha'
    simpa [h1, h2] using hR
  · have h1 : a = 0 := le_antisymm (has.trans (mul_nonpos_of_nonneg_of_nonpos hc hs)) ha
    have hb's : b' / s' ≤ c := (div_le_iff₀ hs').2 hbs'
    have hq : 0 ≤ a' * b' / s' := by positivity
    have : a' * b' / s' ≤ c * a' := by
      rw [mul_div_assoc]
      nlinarith [div_nonneg hb' hs'.le]
    rw [h1, zero_mul, zero_div, zero_sub, abs_neg, abs_of_nonneg hq, zero_sub, abs_neg,
      abs_of_nonneg ha']
    nlinarith [abs_nonneg (b - b'), abs_nonneg (s - s')]
  · have h2 : a' = 0 := le_antisymm (has'.trans (mul_nonpos_of_nonneg_of_nonpos hc hs')) ha'
    have hbs₀ : b / s ≤ c := (div_le_iff₀ hs).2 hbs
    have hq : 0 ≤ a * b / s := by positivity
    have : a * b / s ≤ c * a := by
      rw [mul_div_assoc]
      nlinarith [div_nonneg hb hs.le]
    rw [h2, zero_mul, zero_div, sub_zero, abs_of_nonneg hq, sub_zero, abs_of_nonneg ha]
    nlinarith [abs_nonneg (b - b'), abs_nonneg (s - s')]
  · set u := b / s with hu
    set v := a' / s' with hv
    have hu0 : 0 ≤ u := div_nonneg hb hs.le
    have hu1 : u ≤ c := (div_le_iff₀ hs).2 hbs
    have hv0 : 0 ≤ v := div_nonneg ha' hs'.le
    have hv1 : v ≤ c := (div_le_iff₀ hs').2 has'
    have key : a * b / s - a' * b' / s' = u * (a - a') + v * (b - b') + v * u * (s' - s) := by
      rw [hu, hv]
      field_simp
      ring
    rw [key]
    calc |u * (a - a') + v * (b - b') + v * u * (s' - s)|
        ≤ |u * (a - a')| + |v * (b - b')| + |v * u * (s' - s)| := abs_add_three _ _ _
      _ = u * |a - a'| + v * |b - b'| + v * u * |s - s'| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg hv0,
            abs_sub_comm s' s]
      _ ≤ c * |a - a'| + c * |b - b'| + c ^ 2 * |s - s'| := by
          have h1 := mul_le_mul_of_nonneg_right hu1 (abs_nonneg (a - a'))
          have h2 := mul_le_mul_of_nonneg_right hv1 (abs_nonneg (b - b'))
          have h3 : v * u ≤ c ^ 2 := by nlinarith
          have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (s - s'))
          linarith

/-- `0 ≤ (n - 1)/n ≤ 1` for a natural number `n` (with `(n - 1)/n = 0` when `n = 0`). -/
private theorem pairFactor_mem (n : ℕ) : 0 ≤ ((n : ℝ) - 1) / n ∧ ((n : ℝ) - 1) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- A coordinate difference is at most the sup distance. -/
private theorem abs_sub_le_dist (x y : Fin 5 → ℝ) (j : Fin 5) : |x j - y j| ≤ dist x y := by
  rw [← Real.dist_eq]; exact dist_le_pi_dist x y j

/-- `|c (x_j - y_j)| ≤ |c| d(x, y)`. -/
private theorem abs_mul_sub_le (c : ℝ) (x y : Fin 5 → ℝ) (j : Fin 5) :
    |c * (x j - y j)| ≤ |c| * dist x y := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub_le_dist x y j) (abs_nonneg c)

/-- On the region of Lemma 2, `[SS][SI]/[S]` is Lipschitz with constant `2n + n²`. -/
private theorem abs_quot_sub_le {n : ℕ} {x y : Fin 5 → ℝ} (hx : x ∈ omega n)
    (hy : y ∈ omega n) : |x 2 * x 3 / x 0 - y 2 * y 3 / y 0| ≤ (2 * n + n ^ 2) * dist x y := by
  obtain ⟨hx0, -, hx2, -⟩ := hx
  obtain ⟨hy0, -, hy2, -⟩ := hy
  have h := abs_mul_div_sub_mul_div_le (s := x 0) (s' := y 0) (Nat.cast_nonneg n) (hx0 2)
    (hx0 3) (by linarith [hx0 3]) (by linarith [hx0 2]) (hy0 2) (hy0 3) (by linarith [hy0 3])
    (by linarith [hy0 2])
  have h0 := abs_sub_le_dist x y 0
  have h2 := abs_sub_le_dist x y 2
  have h3 := abs_sub_le_dist x y 3
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- On the region of Lemma 2, `[SI]²/[S]` is Lipschitz with constant `2n + n²`. -/
private theorem abs_quot_sq_sub_le {n : ℕ} {x y : Fin 5 → ℝ} (hx : x ∈ omega n)
    (hy : y ∈ omega n) : |x 3 * x 3 / x 0 - y 3 * y 3 / y 0| ≤ (2 * n + n ^ 2) * dist x y := by
  obtain ⟨hx0, -, hx2, -⟩ := hx
  obtain ⟨hy0, -, hy2, -⟩ := hy
  have h := abs_mul_div_sub_mul_div_le (s := x 0) (s' := y 0) (Nat.cast_nonneg n) (hx0 3)
    (hx0 3) (by linarith [hx0 2]) (by linarith [hx0 2]) (hy0 3) (hy0 3) (by linarith [hy0 2])
    (by linarith [hy0 2])
  have h0 := abs_sub_le_dist x y 0
  have h3 := abs_sub_le_dist x y 3
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The Lipschitz constant used for the vector field: `4 (|β| + |γ| + |ε| + 1) (n + 2)²`. -/
private noncomputable def lipConst (n : ℕ) (β γ ε : ℝ) : ℝ :=
  4 * (|β| + |γ| + |ε| + 1) * ((n : ℝ) + 2) ^ 2

private theorem lipConst_facts (n : ℕ) (β γ ε : ℝ) :
    0 ≤ lipConst n β γ ε ∧
    |β| + |γ| + 2 * |ε| ≤ lipConst n β γ ε ∧
    2 * |ε| * (n + 2) + 2 * |β| * (2 * n + n ^ 2) ≤ lipConst n β γ ε ∧
    (|γ| + |β|) + |ε| * (n + 2) + 2 * |β| * (2 * n + n ^ 2) ≤ lipConst n β γ ε ∧
    2 * |β| + 2 * |γ| + 2 * |β| * (2 * n + n ^ 2) ≤ lipConst n β γ ε := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hβ0 := abs_nonneg β
  have hγ0 := abs_nonneg γ
  have hε0 := abs_nonneg ε
  set P : ℝ := |β| + |γ| + |ε| + 1 with hP
  have hβP : |β| ≤ P := by linarith [abs_nonneg γ, abs_nonneg ε]
  have hεP : |ε| ≤ P := by linarith [abs_nonneg β, abs_nonneg γ]
  have hP1 : 1 ≤ P := by linarith [abs_nonneg β, abs_nonneg γ, abs_nonneg ε]
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have hN2 : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have hN3 : 2 * (n : ℝ) + n ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have hPN : P ≤ P * ((n : ℝ) + 2) ^ 2 := le_mul_of_one_le_right (by linarith) hN1
  have hεN : |ε| * ((n : ℝ) + 2) ≤ P * ((n : ℝ) + 2) ^ 2 :=
    mul_le_mul hεP hN2 (by positivity) (by linarith)
  have hβN : |β| * (2 * n + n ^ 2) ≤ P * ((n : ℝ) + 2) ^ 2 :=
    mul_le_mul hβP hN3 (by positivity) (by linarith)
  have hBig : (|β| + |γ| + |ε|) * ((n : ℝ) + 2) ≤ P * ((n : ℝ) + 2) ^ 2 :=
    mul_le_mul (by linarith) hN2 (by positivity) (by linarith)
  have hLow : |β| + |γ| ≤ (|β| + |γ|) * ((n : ℝ) + 2) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hC : lipConst n β γ ε = 4 * (P * ((n : ℝ) + 2) ^ 2) := by
    rw [lipConst, hP]; ring
  rw [hC]
  refine ⟨by positivity, by linarith, by linarith, by linarith, by linarith⟩

private theorem abs_field_sub_le_zero {n : ℕ} {β γ ε : ℝ} (x y : Fin 5 → ℝ) :
    |field n β γ ε x 0 - field n β γ ε y 0| ≤ lipConst n β γ ε * dist x y := by
  have e : field n β γ ε x 0 - field n β γ ε y 0 =
      (-β) * (x 3 - y 3) - ε * (x 0 - y 0) - ε * (x 1 - y 1) := by
    simp only [field]; simp; ring
  rw [e]
  have h1 := abs_mul_sub_le (-β) x y 3
  have h2 := abs_mul_sub_le ε x y 0
  have h3 := abs_mul_sub_le ε x y 1
  rw [abs_neg] at h1
  have hs1 := abs_sub ((-β) * (x 3 - y 3) - ε * (x 0 - y 0)) (ε * (x 1 - y 1))
  have hs2 := abs_sub ((-β) * (x 3 - y 3)) (ε * (x 0 - y 0))
  have hC := (lipConst_facts n β γ ε).2.1
  have := mul_le_mul_of_nonneg_right hC (dist_nonneg (x := x) (y := y))
  have := mul_nonneg (abs_nonneg γ) (dist_nonneg (x := x) (y := y))
  nlinarith

private theorem abs_field_sub_le_one {n : ℕ} {β γ ε : ℝ} (x y : Fin 5 → ℝ) :
    |field n β γ ε x 1 - field n β γ ε y 1| ≤ lipConst n β γ ε * dist x y := by
  have e : field n β γ ε x 1 - field n β γ ε y 1 = β * (x 3 - y 3) - γ * (x 1 - y 1) := by
    simp only [field]; simp; ring
  rw [e]
  have h1 := abs_mul_sub_le β x y 3
  have h2 := abs_mul_sub_le γ x y 1
  have hs := abs_sub (β * (x 3 - y 3)) (γ * (x 1 - y 1))
  have hC := (lipConst_facts n β γ ε).2.1
  have := mul_le_mul_of_nonneg_right hC (dist_nonneg (x := x) (y := y))
  have := mul_nonneg (abs_nonneg ε) (dist_nonneg (x := x) (y := y))
  nlinarith

private theorem abs_field_sub_le_two {n : ℕ} {β γ ε : ℝ} {x y : Fin 5 → ℝ} (hx : x ∈ omega n)
    (hy : y ∈ omega n) :
    |field n β γ ε x 2 - field n β γ ε y 2| ≤ lipConst n β γ ε * dist x y := by
  obtain ⟨hκ0, hκ1⟩ := pairFactor_mem n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set κ : ℝ := ((n : ℝ) - 1) / n
  set d := dist x y
  have e : field n β γ ε x 2 - field n β γ ε y 2 =
      (2 * ε * n) * (x 0 - y 0) - (2 * ε) * (x 2 - y 2) - (2 * ε) * (x 3 - y 3) -
        2 * ((β * κ) * (x 2 * x 3 / x 0 - y 2 * y 3 / y 0)) := by
    simp only [field]; simp; ring
  rw [e]
  have h1 := abs_mul_sub_le (2 * ε * n) x y 0
  have h2 := abs_mul_sub_le (2 * ε) x y 2
  have h3 := abs_mul_sub_le (2 * ε) x y 3
  have hβκ : |β * κ| ≤ |β| := by
    rw [abs_mul, abs_of_nonneg hκ0]; exact mul_le_of_le_one_right (abs_nonneg β) hκ1
  have h4 : |(β * κ) * (x 2 * x 3 / x 0 - y 2 * y 3 / y 0)| ≤ |β| * ((2 * n + n ^ 2) * d) := by
    rw [abs_mul]; exact mul_le_mul hβκ (abs_quot_sub_le hx hy) (abs_nonneg _) (abs_nonneg _)
  have e1 : |2 * ε * n| = 2 * |ε| * n := by rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hn0]
  have e2 : |2 * ε| = 2 * |ε| := by rw [abs_mul, abs_two]
  rw [e1] at h1
  rw [e2] at h2 h3
  have hs1 := abs_sub ((2 * ε * n) * (x 0 - y 0) - (2 * ε) * (x 2 - y 2) - (2 * ε) * (x 3 - y 3))
    (2 * ((β * κ) * (x 2 * x 3 / x 0 - y 2 * y 3 / y 0)))
  have hs2 := abs_sub ((2 * ε * n) * (x 0 - y 0) - (2 * ε) * (x 2 - y 2)) ((2 * ε) * (x 3 - y 3))
  have hs3 := abs_sub ((2 * ε * n) * (x 0 - y 0)) ((2 * ε) * (x 2 - y 2))
  have h5 : |2 * ((β * κ) * (x 2 * x 3 / x 0 - y 2 * y 3 / y 0))| =
      2 * |(β * κ) * (x 2 * x 3 / x 0 - y 2 * y 3 / y 0)| := by rw [abs_mul, abs_two]
  have hC := (lipConst_facts n β γ ε).2.2.1
  have := mul_le_mul_of_nonneg_right hC (dist_nonneg (x := x) (y := y))
  have hd : 0 ≤ d := dist_nonneg
  nlinarith

private theorem abs_field_sub_le_three {n : ℕ} {β γ ε : ℝ} {x y : Fin 5 → ℝ} (hx : x ∈ omega n)
    (hy : y ∈ omega n) :
    |field n β γ ε x 3 - field n β γ ε y 3| ≤ lipConst n β γ ε * dist x y := by
  obtain ⟨hκ0, hκ1⟩ := pairFactor_mem n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set κ : ℝ := ((n : ℝ) - 1) / n
  set d := dist x y
  have hsq : ∀ z : Fin 5 → ℝ, z 3 ^ 2 / z 0 = z 3 * z 3 / z 0 := fun z => by rw [sq]
  have e : field n β γ ε x 3 - field n β γ ε y 3 =
      (-(γ + β)) * (x 3 - y 3) + (ε * n) * (x 1 - y 1) - ε * (x 3 - y 3) - ε * (x 4 - y 4) +
        ((β * κ) * (x 2 * x 3 / x 0 - y 2 * y 3 / y 0) -
          (β * κ) * (x 3 * x 3 / x 0 - y 3 * y 3 / y 0)) := by
    simp only [field]; simp only [Matrix.cons_val, sub_div, hsq]; ring
  rw [e]
  have h1 := abs_mul_sub_le (-(γ + β)) x y 3
  have h2 := abs_mul_sub_le (ε * n) x y 1
  have h3 := abs_mul_sub_le ε x y 3
  have h4 := abs_mul_sub_le ε x y 4
  have hβκ : |β * κ| ≤ |β| := by
    rw [abs_mul, abs_of_nonneg hκ0]; exact mul_le_of_le_one_right (abs_nonneg β) hκ1
  have h5 : |(β * κ) * (x 2 * x 3 / x 0 - y 2 * y 3 / y 0)| ≤ |β| * ((2 * n + n ^ 2) * d) := by
    rw [abs_mul]; exact mul_le_mul hβκ (abs_quot_sub_le hx hy) (abs_nonneg _) (abs_nonneg _)
  have h6 : |(β * κ) * (x 3 * x 3 / x 0 - y 3 * y 3 / y 0)| ≤ |β| * ((2 * n + n ^ 2) * d) := by
    rw [abs_mul]; exact mul_le_mul hβκ (abs_quot_sq_sub_le hx hy) (abs_nonneg _) (abs_nonneg _)
  rw [abs_neg] at h1
  have e2 : |ε * n| = |ε| * n := by rw [abs_mul, abs_of_nonneg hn0]
  rw [e2] at h2
  have hγβ : |γ + β| ≤ |γ| + |β| := abs_add_le γ β
  have hd : 0 ≤ d := dist_nonneg
  have hγβd : |γ + β| * d ≤ (|γ| + |β|) * d := mul_le_mul_of_nonneg_right hγβ hd
  have hQ := abs_sub ((β * κ) * (x 2 * x 3 / x 0 - y 2 * y 3 / y 0))
    ((β * κ) * (x 3 * x 3 / x 0 - y 3 * y 3 / y 0))
  have hA := abs_add_le ((-(γ + β)) * (x 3 - y 3) + (ε * n) * (x 1 - y 1) - ε * (x 3 - y 3) -
    ε * (x 4 - y 4)) ((β * κ) * (x 2 * x 3 / x 0 - y 2 * y 3 / y 0) -
      (β * κ) * (x 3 * x 3 / x 0 - y 3 * y 3 / y 0))
  have hB := abs_sub ((-(γ + β)) * (x 3 - y 3) + (ε * n) * (x 1 - y 1) - ε * (x 3 - y 3))
    (ε * (x 4 - y 4))
  have hB2 := abs_sub ((-(γ + β)) * (x 3 - y 3) + (ε * n) * (x 1 - y 1)) (ε * (x 3 - y 3))
  have hB3 := abs_add_le ((-(γ + β)) * (x 3 - y 3)) ((ε * n) * (x 1 - y 1))
  have hC := (lipConst_facts n β γ ε).2.2.2.1
  have := mul_le_mul_of_nonneg_right hC hd
  nlinarith

private theorem abs_field_sub_le_four {n : ℕ} {β γ ε : ℝ} {x y : Fin 5 → ℝ} (hx : x ∈ omega n)
    (hy : y ∈ omega n) :
    |field n β γ ε x 4 - field n β γ ε y 4| ≤ lipConst n β γ ε * dist x y := by
  obtain ⟨hκ0, hκ1⟩ := pairFactor_mem n
  set κ : ℝ := ((n : ℝ) - 1) / n
  set d := dist x y
  have hsq : ∀ z : Fin 5 → ℝ, z 3 ^ 2 / z 0 = z 3 * z 3 / z 0 := fun z => by rw [sq]
  have e : field n β γ ε x 4 - field n β γ ε y 4 =
      (2 * β) * (x 3 - y 3) - (2 * γ) * (x 4 - y 4) +
        2 * ((β * κ) * (x 3 * x 3 / x 0 - y 3 * y 3 / y 0)) := by
    simp only [field]; simp only [Matrix.cons_val, hsq]; ring
  rw [e]
  have h1 := abs_mul_sub_le (2 * β) x y 3
  have h2 := abs_mul_sub_le (2 * γ) x y 4
  have hβκ : |β * κ| ≤ |β| := by
    rw [abs_mul, abs_of_nonneg hκ0]; exact mul_le_of_le_one_right (abs_nonneg β) hκ1
  have h3 : |(β * κ) * (x 3 * x 3 / x 0 - y 3 * y 3 / y 0)| ≤ |β| * ((2 * n + n ^ 2) * d) := by
    rw [abs_mul]; exact mul_le_mul hβκ (abs_quot_sq_sub_le hx hy) (abs_nonneg _) (abs_nonneg _)
  have e1 : |2 * β| = 2 * |β| := by rw [abs_mul, abs_two]
  have e2 : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_two]
  rw [e1] at h1
  rw [e2] at h2
  have h5 : |2 * ((β * κ) * (x 3 * x 3 / x 0 - y 3 * y 3 / y 0))| =
      2 * |(β * κ) * (x 3 * x 3 / x 0 - y 3 * y 3 / y 0)| := by rw [abs_mul, abs_two]
  have hA := abs_add_le ((2 * β) * (x 3 - y 3) - (2 * γ) * (x 4 - y 4))
    (2 * ((β * κ) * (x 3 * x 3 / x 0 - y 3 * y 3 / y 0)))
  have hB := abs_sub ((2 * β) * (x 3 - y 3)) ((2 * γ) * (x 4 - y 4))
  have hd : 0 ≤ d := dist_nonneg
  have hC := (lipConst_facts n β γ ε).2.2.2.2
  have := mul_le_mul_of_nonneg_right hC hd
  nlinarith

/-- The pairwise SIRS vector field is Lipschitz on the region `Ω` of Lemma 2 of
Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021), for all parameters, with the sup norm on
`ℝ⁵`. -/
theorem lipschitzOnWith_field (n : ℕ) (β γ ε : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (field n β γ ε) (omega n) := by
  refine ⟨⟨lipConst n β γ ε, (lipConst_facts n β γ ε).1⟩,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  change dist (field n β γ ε x) (field n β γ ε y) ≤ lipConst n β γ ε * dist x y
  rw [dist_pi_le_iff (mul_nonneg (lipConst_facts n β γ ε).1 dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact abs_field_sub_le_zero x y
  · exact abs_field_sub_le_one x y
  · exact abs_field_sub_le_two hx hy
  · exact abs_field_sub_le_three hx hy
  · exact abs_field_sub_le_four hx hy

end Domains.Biology.Epidemiology.PairwiseSIRS
