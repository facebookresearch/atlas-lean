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
public import Domains.Biology.Epidemiology.NextGenerationMatrix
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.Deriv.Comp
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

The quotients by `[S]` are `0` at `[S] = 0` (Lean's `x / 0 = 0`). In the source's region `Δ` of
Lemma 2 (`omega n` here), `[S] = 0` forces `[SS] = [SI] = 0`, and `0` is then the limit of the
quotients, since `[SS]/[S]` and `[SI]/[S]` are at most `n` there.

The source states that `Δ` is forward invariant for every waning rate `ε ≥ 0`. That holds for
`ε = 0` (`isForwardInvariant_omega_zero`) but not for `ε > 0` (`not_isForwardInvariant_omega`):
at the state `(1/2, 1/2, n/2, 0, 0)` of `Δ`, `n[S] - [SS] - [SI] = 0` and the equations give it
the derivative `-εn/2`, so no solution from that state stays in `Δ` (`not_forall_mem_omega`).
On the face `[SR] = 0`,
`[SR]' = γ[SI] + ε[RR]`, and `[RR] = n[R] - [SR] - [IR]` can be negative in `Δ`. Adding the
constraint `[RR] ≥ 0`, so that all six edge counts `[SS]`, `[SI]`, `[II]`, `[SR]`, `[IR]` and
`[RR]` are nonnegative, gives the state space `stateSpace n`, which is forward invariant for
every `ε ≥ 0` (`isForwardInvariant_stateSpace`). `wellPosed` collects the well-posedness of the
equations on these sets.

## Main definitions

* `field n β γ ε`: the right-hand side of the five ODEs.
* `omega n`: the region `Δ` of Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi's Lemma 2.
* `stateSpace n`: that region with the constraint `[RR] ≥ 0` added.
* `dfe n`: the disease-free state `(1, 0, n, 0, 0)`.
* `ngmF n β`, `ngmV β γ ε`: the transmission and transition matrices of the source's
  next-generation matrix, on the infected variables `([SI], [II]/2, [IR])`.
* `toCoords n`, `ofCoords n`: the change of coordinates to infected variables
  `([SI], [II]/2, [IR])` and uninfected ones `([S], [SS])`, and its inverse.

## Main results

* `field_dfe`: the disease-free state is an equilibrium.
* `dfe_mem_stateSpace`, `stateSpace_subset_omega`, `convex_omega`, `convex_stateSpace`.
* `ofCoords_toCoords`, `toCoords_ofCoords`: the two coordinate maps are inverse to each other
  (for `n ≠ 0`).
* `lipschitzOnWith_field`: the vector field is Lipschitz on `Δ`.
* `isForwardInvariant_stateSpace`, `isForwardInvariant_omega_zero`: forward invariance of the
  state space for `ε ≥ 0`, and of `Δ` for `ε = 0` (Nagumo's theorem for polyhedra).
* `not_forall_mem_omega`, `not_isForwardInvariant_omega`: `Δ` is not forward invariant for
  `ε > 0`.
* `wellPosed`: convexity, forward invariance, Lipschitz continuity of the field and the Grönwall
  bound between solutions, on the state space for `ε ≥ 0` and on `Δ` for `ε = 0`.
* `ngmF_nonneg`, `ngmV_isNonsingularMMatrix`, `R0_ngm`: the transmission matrix is
  nonnegative, the transition matrix is a nonsingular M-matrix for `ε ≥ 0`, and the spectral
  radius of the next-generation matrix is the edge reproduction number
  `β(n - 1)(γ + ε)/(γ(γ + β + ε))`.
* `thresholds`: the threshold equivalences of the source's Remark 1, the zero-waning threshold
  (spectral radius, limit and spectral form) and the edge reproduction number for `ε > 0`.

## References

* H. Jardón-Kojakhmetov, C. Kuehn, A. Pugliese and M. Sensi, *A geometric analysis of the SIRS
  epidemiological model on a homogeneous network*, J. Math. Biol. 83 (2021), Article 37,
  Eqs. (5)–(9), Remark 1, Proposition 1 with its proof and Eq. (12), Lemma 2 with Eq. (13), and
  Proposition 4, https://doi.org/10.1007/s00285-021-01664-5.
* I. Z. Kiss, J. C. Miller and P. L. Simon, *Mathematics of Epidemics on Networks*, Springer
  (2017), §4.2.
-/

@[expose] public section

open Set Filter Topology MathlibExt.Analysis.ODE MathlibExt.Biology.Epidemiology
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

Each quotient by `[S]` is `0` when `[S] = 0`, and `(n - 1)/n` is `0` when `n = 0`. -/
noncomputable def field (n : ℕ) (β γ ε : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-β * x 3 + ε * (1 - x 0 - x 1),
    β * x 3 - γ * x 1,
    2 * ε * (n * x 0 - x 2 - x 3) - 2 * β * ((n - 1) / n) * (x 2 * x 3 / x 0),
    -(γ + β) * x 3 + ε * (n * x 1 - x 3 - x 4) +
      β * ((n - 1) / n) * ((x 2 * x 3 - x 3 ^ 2) / x 0),
    2 * β * x 3 - 2 * γ * x 4 + 2 * β * ((n - 1) / n) * (x 3 ^ 2 / x 0)]

/-- **The region `Δ` of Lemma 2** of Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, Eq. (13)):
the states `x = ([S], [I], [SS], [SI], [II])` with nonnegative entries, `[S] + [I] ≤ 1`,
`[SS] + [SI] ≤ n[S]` and `[SI] + [II] ≤ n[I]`. -/
def omega (n : ℕ) : Set (Fin 5 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ 1 ∧ x 2 + x 3 ≤ n * x 0 ∧ x 3 + x 4 ≤ n * x 1}

/-- **The state space of the pairwise SIRS equations**: the states of the region `Δ` of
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

/-- **The transmission matrix** of the pairwise SIRS equations on the infected variables
`([SI], [II]/2, [IR])`: the `3 × 3` matrix whose entry in the first row and column is `β(n - 1)`
and whose other entries are `0`, for all `n` and `β`. It is the matrix `M` of
Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, proof of Proposition 1), whose rates there
satisfy `β ≥ 0` and `n > 2`. -/
def ngmF (n : ℕ) (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![β * (n - 1), 0, 0; 0, 0, 0; 0, 0, 0]

/-- **The transition matrix** of the pairwise SIRS equations on the infected variables
`([SI], [II]/2, [IR])`: the matrix

  `[[γ + β, 0, -ε], [-β, 2γ, 0], [0, -2γ, γ + ε]]`

for all `β`, `γ` and `ε`. It is the matrix `V` of Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021,
proof of Proposition 1), whose rates there satisfy `β ≥ 0`, `γ > 0` and `ε > 0`. -/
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
`([S], ([SI] + [II] + [IR])/n, [SS], [SI], [II])`, with `[I] = 0` when `n = 0`. -/
noncomputable def ofCoords (n : ℕ) (y : Fin 3 ⊕ Fin 2 → ℝ) : Fin 5 → ℝ :=
  ![y (Sum.inr 0), (y (Sum.inl 0) + 2 * y (Sum.inl 1) + y (Sum.inl 2)) / n, y (Sum.inr 1),
    y (Sum.inl 0), 2 * y (Sum.inl 1)]

/-- The disease-free state `(1, 0, n, 0, 0)` is an equilibrium of the pairwise SIRS equations,
for all parameters.

Source: Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, Proposition 4 and its proof). -/
theorem field_dfe (n : ℕ) (β γ ε : ℝ) : field n β γ ε (dfe n) = 0 := by
  ext i
  fin_cases i <;> simp [field, dfe]

/-- The disease-free state `(1, 0, n, 0, 0)` lies in the state space.

Source: derived here. -/
theorem dfe_mem_stateSpace (n : ℕ) : dfe n ∈ stateSpace n := by
  refine ⟨⟨fun i => ?_, ?_, ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp [dfe]
  · simp [dfe]
  · simp [dfe]
  · simp [dfe]
  · simp [dfe]

/-- The state space lies in the region `Δ` of Lemma 2 of
Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021).

Source: derived here. -/
theorem stateSpace_subset_omega (n : ℕ) : stateSpace n ⊆ omega n := fun _ hx => hx.1

/-- For `n ≠ 0`, `ofCoords n` recovers a state from its infected and uninfected coordinates.

Source: derived here. -/
theorem ofCoords_toCoords {n : ℕ} (hn : n ≠ 0) (x : Fin 5 → ℝ) :
    ofCoords n (toCoords n x) = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext i
  fin_cases i <;> simp [ofCoords, toCoords]
  · field_simp
    ring
  · ring

/-- For `n ≠ 0`, `toCoords n` recovers the infected and uninfected coordinates of the state
`ofCoords n y`.

Source: derived here. -/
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

/-- The pairwise SIRS vector field is Lipschitz on the region `Δ` of Lemma 2 of
Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021), for all parameters, with the sup norm on
`ℝ⁵`.

Source: Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, proof of Lemma 2: "the right-hand side is
indeed Lipschitz"). -/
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


/-! ### The two regions as polyhedra, and forward invariance -/

/-- The linear functional `x ↦ ∑ i, a i * x i` on `ℝ⁵`. -/
private noncomputable def lin (a : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i

private theorem lin_apply (a x : Fin 5 → ℝ) :
    lin a x = a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4 := by
  simp [lin, Fin.sum_univ_five]

/-- The eight inequalities `ℓ_k x ≤ c_k` that cut out the region of Lemma 2. -/
private noncomputable def omegaForms (n : ℕ) : Fin 8 → (Fin 5 → ℝ) →L[ℝ] ℝ :=
  ![lin ![-1, 0, 0, 0, 0], lin ![0, -1, 0, 0, 0], lin ![0, 0, -1, 0, 0], lin ![0, 0, 0, -1, 0],
    lin ![0, 0, 0, 0, -1], lin ![1, 1, 0, 0, 0], lin ![-n, 0, 1, 1, 0], lin ![0, -n, 0, 1, 1]]

private def omegaBounds : Fin 8 → ℝ := ![0, 0, 0, 0, 0, 1, 0, 0]

/-- The nine inequalities that cut out the state space: those of the region of Lemma 2 and
`2n[S] + 2n[I] - [SS] - 2[SI] - [II] ≤ n`, that is `[RR] ≥ 0`. -/
private noncomputable def stateForms (n : ℕ) : Fin 9 → (Fin 5 → ℝ) →L[ℝ] ℝ :=
  Fin.snoc (omegaForms n) (lin ![2 * n, 2 * n, -1, -2, -1])

private noncomputable def stateBounds (n : ℕ) : Fin 9 → ℝ := Fin.snoc omegaBounds (n : ℝ)

private theorem omega_eq_polyhedron (n : ℕ) :
    omega n = polyhedron (omegaForms n) omegaBounds := by
  ext x
  simp only [omega, polyhedron, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ k
    have := h0 0; have := h0 1; have := h0 2; have := h0 3; have := h0 4
    fin_cases k <;> simp [omegaForms, omegaBounds, lin_apply] <;> linarith
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [omegaForms, omegaBounds, lin_apply] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨fun i => ?_, by linarith, by linarith, by linarith⟩
    fin_cases i <;> simp <;> linarith

private theorem stateSpace_eq_polyhedron (n : ℕ) :
    stateSpace n = polyhedron (stateForms n) (stateBounds n) := by
  ext x
  have hO := Set.ext_iff.1 (omega_eq_polyhedron n) x
  simp only [polyhedron, mem_ofPred_eq] at hO
  simp only [stateSpace, polyhedron, mem_ofPred_eq, Fin.forall_fin_succ', stateForms,
    stateBounds, Fin.snoc_castSucc, Fin.snoc_last, hO, lin_apply]
  simp only [Matrix.cons_val]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The region `Δ` of Lemma 2 of Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021), the states with
nonnegative entries, `[S] + [I] ≤ 1`, `[SS] + [SI] ≤ n[S]` and `[SI] + [II] ≤ n[I]`, is
convex.

Source: Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, Lemma 2: "the convex set Δ"). -/
theorem convex_omega (n : ℕ) : Convex ℝ (omega n) := by
  rw [omega_eq_polyhedron]; exact convex_polyhedron _ _

/-- The state space, the states with nonnegative entries, `[S] + [I] ≤ 1`, `[SS] + [SI] ≤ n[S]`,
`[SI] + [II] ≤ n[I]` and `[RR] ≥ 0`, is convex.

Source: derived here. -/
theorem convex_stateSpace (n : ℕ) : Convex ℝ (stateSpace n) := by
  rw [stateSpace_eq_polyhedron]; exact convex_polyhedron _ _

/-- The region of Lemma 2 is bounded: every entry lies in `[0, n + 1]`. -/
private theorem isBounded_omega (n : ℕ) : Bornology.IsBounded (omega n) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 5 → ℝ)) (r := n + 1)).subset fun x hx => ?_
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : x 0 ≤ 1 := by linarith [h0 1]
  have hx1 : x 1 ≤ 1 := by linarith [h0 0]
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 i)]
  fin_cases i
  · simp; linarith
  · simp; linarith
  · simp; nlinarith [h0 3, h0 0]
  · simp; nlinarith [h0 2, h0 0]
  · simp; nlinarith [h0 3, h0 1]

/-- Forward invariance of a bounded polyhedron for a field that is Lipschitz on it and points
into it on its active faces. -/
private theorem isForwardInvariant_polyhedron {ι : Type*} [Finite ι]
    {ℓ : ι → (Fin 5 → ℝ) →L[ℝ] ℝ} {c : ι → ℝ} {f : (Fin 5 → ℝ) → Fin 5 → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (polyhedron ℓ c)) (hP : Bornology.IsBounded (polyhedron ℓ c))
    (hbd : ∀ x ∈ polyhedron ℓ c, ∀ k, ℓ k x = c k → ℓ k (f x) ≤ 0) :
    IsForwardInvariant f (polyhedron ℓ c) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_pi
  intro x₀ hx₀
  obtain ⟨x, hx0, hx⟩ := exists_forward_solution_polyhedron hg.locallyLipschitz hP
    (fun y hy k hk => by rw [← hfg hy]; exact hbd y hy k hk) 0 hx₀
  refine ⟨x, fun t ht => ?_, hx0, fun t ht => (hx t ht).1⟩
  have h := (hx t ht).2.hasDerivWithinAt (s := Ici 0)
  rw [← hfg (hx t ht).1] at h
  exact h

/-- On the face `[SS] + [SI] = n[S]` of the region of Lemma 2 (`n > 0`),
`((n - 1)/n)([SS][SI]/[S] + [SI]²/[S]) = (n - 1)[SI]`. -/
private theorem pairFactor_quot_eq {n : ℕ} (hn : 0 < n) {x : Fin 5 → ℝ} (hx : x ∈ omega n)
    (hface : x 2 + x 3 = n * x 0) :
    ((n : ℝ) - 1) / n * (x 2 * x 3 / x 0) + ((n : ℝ) - 1) / n * (x 3 ^ 2 / x 0) =
      ((n : ℝ) - 1) * x 3 := by
  obtain ⟨h0, -, -, -⟩ := hx
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rcases eq_or_ne (x 0) 0 with hx0 | hx0
  · have h3 : x 3 = 0 := by
      have := h0 2; have := h0 3; rw [hx0, mul_zero] at hface; linarith
    simp [hx0, h3]
  · rw [← mul_add, ← add_div, show x 2 * x 3 + x 3 ^ 2 = x 3 * (x 2 + x 3) by ring, hface]
    field_simp

/-- In the region of Lemma 2 (`n > 0`),
`((n - 1)/n)([SS][SI]/[S] + [SI]²/[S]) ≤ (n - 1)[SI]`. -/
private theorem pairFactor_quot_le {n : ℕ} (hn : 0 < n) {x : Fin 5 → ℝ} (hx : x ∈ omega n) :
    ((n : ℝ) - 1) / n * (x 2 * x 3 / x 0) + ((n : ℝ) - 1) / n * (x 3 ^ 2 / x 0) ≤
      ((n : ℝ) - 1) * x 3 := by
  obtain ⟨h0, -, h2, -⟩ := hx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases (h0 0).eq_or_lt with hx0 | hx0
  · have h3 : x 3 = 0 := by
      have := h0 2; have := h0 3; rw [← hx0, mul_zero] at h2; linarith
    simp [← hx0, h3]
  · rw [← mul_add, ← add_div, show x 2 * x 3 + x 3 ^ 2 = x 3 * (x 2 + x 3) by ring]
    have hq : x 3 * (x 2 + x 3) / x 0 ≤ x 3 * n := by
      rw [div_le_iff₀ hx0]; nlinarith [h0 3]
    calc ((n : ℝ) - 1) / n * (x 3 * (x 2 + x 3) / x 0) ≤ ((n : ℝ) - 1) / n * (x 3 * n) :=
          mul_le_mul_of_nonneg_left hq (div_nonneg (by linarith) (by linarith))
      _ = ((n : ℝ) - 1) * x 3 := by field_simp

/-- The vector field points into the region of Lemma 2 on each of its active faces, provided
`ε [RR] ≥ 0` (with `β, γ, ε ≥ 0`, `n > 0`). -/
private theorem omega_faces {n : ℕ} (hn : 0 < n) {β γ ε : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hε : 0 ≤ ε) {x : Fin 5 → ℝ} (hx : x ∈ omega n)
    (hRR : 0 ≤ ε * (n * (1 - x 0 - x 1) - (n * x 0 - x 2 - x 3) - (n * x 1 - x 3 - x 4))) :
    ∀ k, omegaForms n k x = omegaBounds k → omegaForms n k (field n β γ ε x) ≤ 0 := by
  obtain ⟨hκ0, -⟩ := pairFactor_mem n
  have hx' := hx
  obtain ⟨h0, h1, h2, h3⟩ := hx'
  have hx0 := h0 0; have hx1 := h0 1; have hx2 := h0 2; have hx3 := h0 3; have hx4 := h0 4
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  intro k hk
  fin_cases k <;>
    simp only [Fin.reduceFinMk, Fin.isValue, omegaForms, omegaBounds, Matrix.cons_val, lin_apply,
      field] at hk ⊢
  · -- `[S] = 0`
    have hS : x 0 = 0 := by linarith
    have hSI : x 3 = 0 := by rw [hS, mul_zero] at h2; linarith
    rw [hSI]
    nlinarith [mul_nonneg hε (show 0 ≤ 1 - x 0 - x 1 by linarith)]
  · -- `[I] = 0`
    nlinarith [mul_nonneg hβ hx3]
  · -- `[SS] = 0`
    have hSS : x 2 = 0 := by linarith
    rw [hSS]
    simp only [zero_mul, zero_div, mul_zero, sub_zero]
    nlinarith [mul_nonneg hε (show 0 ≤ n * x 0 - x 3 by linarith)]
  · -- `[SI] = 0`
    have hSI : x 3 = 0 := by linarith
    rw [hSI]
    simp only [mul_zero, zero_pow two_ne_zero, sub_zero, zero_div, add_zero, zero_add, neg_mul]
    nlinarith [mul_nonneg hε (show 0 ≤ n * x 1 - x 4 by linarith)]
  · -- `[II] = 0`
    have hq : 0 ≤ ((n : ℝ) - 1) / n * (x 3 ^ 2 / x 0) := by positivity
    nlinarith [mul_nonneg hβ hx3, mul_nonneg hβ hq]
  · -- `[S] + [I] = 1`
    have hz : ε * (1 - x 0 - x 1) = 0 := by rw [show 1 - x 0 - x 1 = 0 by linarith, mul_zero]
    nlinarith [mul_nonneg hγ hx1]
  · -- `[SS] + [SI] = n[S]`
    have hface : x 2 + x 3 = n * x 0 := by linarith
    have hq := pairFactor_quot_eq hn hx hface
    have hSR : ε * (n * x 0 - x 2 - x 3) = 0 := by
      rw [show (n : ℝ) * x 0 - x 2 - x 3 = 0 by linarith, mul_zero]
    have hsub : (x 2 * x 3 - x 3 ^ 2) / x 0 = x 2 * x 3 / x 0 - x 3 ^ 2 / x 0 := sub_div _ _ _
    rw [hsub]
    have hβq : β * (((n : ℝ) - 1) / n * (x 2 * x 3 / x 0)) +
        β * (((n : ℝ) - 1) / n * (x 3 ^ 2 / x 0)) = β * (((n : ℝ) - 1) * x 3) := by
      rw [← mul_add, hq]
    nlinarith [mul_nonneg hγ hx3]
  · -- `[SI] + [II] = n[I]`
    have hIR : ε * (n * x 1 - x 3 - x 4) = 0 := by
      rw [show (n : ℝ) * x 1 - x 3 - x 4 = 0 by linarith, mul_zero]
    have hIRγ : γ * (n * x 1 - x 3 - x 4) = 0 := by
      rw [show (n : ℝ) * x 1 - x 3 - x 4 = 0 by linarith, mul_zero]
    have hsub : (x 2 * x 3 - x 3 ^ 2) / x 0 = x 2 * x 3 / x 0 - x 3 ^ 2 / x 0 := sub_div _ _ _
    rw [hsub]
    have hβq : β * (((n : ℝ) - 1) / n * (x 2 * x 3 / x 0)) +
        β * (((n : ℝ) - 1) / n * (x 3 ^ 2 / x 0)) ≤ β * (((n : ℝ) - 1) * x 3) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (pairFactor_quot_le hn hx) hβ
    nlinarith [mul_nonneg hγ hx4]

/-- **Forward invariance of the state space.** For `n > 0` and `β, γ, ε ≥ 0`, through every
state of the state space (nonnegative entries, `[S] + [I] ≤ 1`, `[SS] + [SI] ≤ n[S]`,
`[SI] + [II] ≤ n[I]` and `[RR] ≥ 0`) there is a solution of the pairwise SIRS equations on
`[0, ∞)` that stays in it.

Source: derived here (Nagumo's theorem for polyhedra); Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi
(2021, Lemma 2) state forward invariance on `Δ`, without the constraint `[RR] ≥ 0`. -/
theorem isForwardInvariant_stateSpace {n : ℕ} (hn : 0 < n) {β γ ε : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) : IsForwardInvariant (field n β γ ε) (stateSpace n) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_field n β γ ε
  have hsub := stateSpace_subset_omega n
  rw [stateSpace_eq_polyhedron] at hsub ⊢
  refine isForwardInvariant_polyhedron (hL.mono hsub) ((isBounded_omega n).subset hsub) ?_
  intro x hx k hk
  have hxS : x ∈ stateSpace n := by rw [stateSpace_eq_polyhedron]; exact hx
  obtain ⟨hxO, hRR⟩ := hxS
  have hRR' : 0 ≤ n * (1 - x 0 - x 1) - (n * x 0 - x 2 - x 3) - (n * x 1 - x 3 - x 4) := by
    linarith
  induction k using Fin.lastCases with
  | last =>
    simp only [stateForms, stateBounds, Fin.snoc_last, lin_apply, field] at hk ⊢
    simp only [Matrix.cons_val] at hk ⊢
    obtain ⟨h0, -, -, h3⟩ := hxO
    have hz : ε * (n * (1 - x 0 - x 1) - (n * x 0 - x 2 - x 3) - (n * x 1 - x 3 - x 4)) = 0 := by
      rw [show (n : ℝ) * (1 - x 0 - x 1) - (n * x 0 - x 2 - x 3) - (n * x 1 - x 3 - x 4) = 0 by
        linarith, mul_zero]
    have hIR : 0 ≤ γ * (n * x 1 - x 3 - x 4) := mul_nonneg hγ (by linarith)
    have hsub : (x 2 * x 3 - x 3 ^ 2) / x 0 = x 2 * x 3 / x 0 - x 3 ^ 2 / x 0 := sub_div _ _ _
    rw [hsub]
    nlinarith
  | cast j =>
    simp only [stateForms, stateBounds, Fin.snoc_castSucc] at hk ⊢
    exact omega_faces hn hβ hγ hε hxO (mul_nonneg hε hRR') j hk

/-- **Forward invariance of the region of Lemma 2 without waning.** For `n > 0`, `β, γ ≥ 0`
and `ε = 0`, through every state of the region `Δ` of Lemma 2 of
Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021) (nonnegative entries, `[S] + [I] ≤ 1`,
`[SS] + [SI] ≤ n[S]` and `[SI] + [II] ≤ n[I]`) there is a solution of the pairwise SIRS
equations on `[0, ∞)` that stays in `Δ`.

Source: Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, Lemma 2) for `ε = 0`; the proof here
uses Nagumo's theorem for polyhedra. -/
theorem isForwardInvariant_omega_zero {n : ℕ} (hn : 0 < n) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) : IsForwardInvariant (field n β γ 0) (omega n) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_field n β γ 0
  rw [omega_eq_polyhedron] at hL ⊢
  refine isForwardInvariant_polyhedron hL (omega_eq_polyhedron n ▸ isBounded_omega n) ?_
  intro x hx k hk
  have hxO : x ∈ omega n := by rw [omega_eq_polyhedron]; exact hx
  exact omega_faces hn hβ hγ le_rfl hxO (by simp) k hk

/-- **No solution from the witness stays in the region of Lemma 2.** For `n > 0`, any `β`, `γ` and
`ε > 0`, no solution `φ` of the pairwise SIRS equations on `[0, ∞)` (one-sided derivative at
`0`) with `φ(0) = (1/2, 1/2, n/2, 0, 0)` stays for all `t ≥ 0` in the region `Δ` of Lemma 2 of
Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021) (nonnegative entries, `[S] + [I] ≤ 1`,
`[SS] + [SI] ≤ n[S]` and `[SI] + [II] ≤ n[I]`), although `φ(0)` lies in `Δ`.

Source: derived here. -/
theorem not_forall_mem_omega {n : ℕ} (hn : 0 < n) (β γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → Fin 5 → ℝ} (hφ : IsIntegralCurveOn φ (fun _ => field n β γ ε) (Ici 0))
    (hφ0 : φ 0 = ![1 / 2, 1 / 2, (n : ℝ) / 2, 0, 0]) :
    φ 0 ∈ omega n ∧ ¬ ∀ t, 0 ≤ t → φ t ∈ omega n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set p : Fin 5 → ℝ := ![1 / 2, 1 / 2, (n : ℝ) / 2, 0, 0] with hp
  have hpO : p ∈ omega n := by
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp only [p, Fin.reduceFinMk, Matrix.cons_val] <;> positivity
    · norm_num [p]
    · simp [p]; linarith
    · simp [p]
  refine ⟨hφ0 ▸ hpO, fun hφK => ?_⟩
  set ℓ := lin ![(n : ℝ), 0, -1, -1, 0] with hℓ
  have hd : HasDerivWithinAt (fun t => ℓ (φ t)) (ℓ (field n β γ ε p)) (Ici 0) 0 := by
    have h0 := hφ 0 (mem_Ici.2 le_rfl)
    rw [hφ0] at h0
    exact HasFDerivAt.comp_hasDerivWithinAt 0 ℓ.hasFDerivAt h0
  have hval : ℓ (field n β γ ε p) = -(ε * n / 2) := by
    simp [ℓ, lin_apply, field, p]; ring
  have hg0 : ℓ (φ 0) = 0 := by
    rw [hφ0]; simp [ℓ, lin_apply, p]; ring
  have hgnn : ∀ t, 0 ≤ t → 0 ≤ ℓ (φ t) := fun t ht => by
    obtain ⟨-, -, h2, -⟩ := hφK t ht
    simp only [ℓ, lin_apply]; simp only [Matrix.cons_val]; linarith
  have hIoi := hd.Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0), hval] at hIoi
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun t => ℓ (φ t)) 0 t < 0 :=
    hIoi (Iio_mem_nhds (by linarith [mul_pos hε hn0]))
  obtain ⟨t, ht, ht0⟩ := (hneg.and self_mem_nhdsWithin).exists
  rw [slope_def_field, hg0, sub_zero, sub_zero] at ht
  have ht0' : (0 : ℝ) < t := ht0
  have := hgnn t ht0'.le
  have : ℓ (φ t) / t ≥ 0 := div_nonneg this ht0'.le
  linarith

/-- **The region of Lemma 2 is not forward invariant when immunity wanes.** For `n > 0`, any
`β`, `γ` and `ε > 0`, the region `Δ` of Lemma 2 of Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021)
(nonnegative entries, `[S] + [I] ≤ 1`, `[SS] + [SI] ≤ n[S]` and `[SI] + [II] ≤ n[I]`) is not
forward invariant for the pairwise SIRS equations: some state of `Δ` starts no solution on
`[0, ∞)` that stays in `Δ`.

Source: derived here. -/
theorem not_isForwardInvariant_omega {n : ℕ} (hn : 0 < n) (β γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsForwardInvariant (field n β γ ε) (omega n) := by
  intro h
  have hpO : (![1 / 2, 1 / 2, (n : ℝ) / 2, 0, 0] : Fin 5 → ℝ) ∈ omega n := by
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val] <;> positivity
    · norm_num
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      simp; linarith
    · simp
  obtain ⟨φ, hφ, hφ0, hφK⟩ := h _ hpO
  exact (not_forall_mem_omega hn β γ hε hφ hφ0).2 hφK

/-- **Well-posedness of the pairwise SIRS equations** (Jardón-Kojakhmetov, Kuehn, Pugliese and
Sensi 2021, Lemma 2, with a corrected region for `ε > 0`). Let `n > 2`, `β ≥ 0` and `γ > 0`.
Write `Δ` for the states `([S], [I], [SS], [SI], [II])` with nonnegative entries,
`[S] + [I] ≤ 1`, `[SS] + [SI] ≤ n[S]` and `[SI] + [II] ≤ n[I]`, and `Δ'` for those states of
`Δ` with `[RR] ≥ 0`, that is `(n[S] - [SS] - [SI]) + (n[I] - [SI] - [II]) ≤ n(1 - [S] - [I])`.
A solution in a set `K` is a path `x` with `x(t) ∈ K` and `x'(t) = f_ε(x(t))` for all `t ≥ 0`
(one-sided at `t = 0`), where `f_ε` is the right-hand side of the pairwise SIRS equations with
waning rate `ε` (each quotient by `[S]` being `0` when `[S] = 0`); distances are in the sup
norm. Then `Δ` and `Δ'` are convex. For every `ε ≥ 0`, every state of `Δ'` starts a solution in
`Δ'`, and there is `L ≥ 0` such that `f_ε` is `L`-Lipschitz on `Δ'` and any two solutions `x`,
`y` in `Δ'` satisfy `‖x(t) - y(t)‖ ≤ ‖x(0) - y(0)‖ e^{Lt}` for all `t ≥ 0`. For `ε = 0` the same
holds with `Δ` in place of `Δ'`.

Source: for `ε = 0`, Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, Lemma 2 and its proof,
where the right-hand side is shown Lipschitz on `Δ`). For `ε > 0` the source states forward
invariance on `Δ`, which fails then; the region `Δ'` and the bound
`‖x(t) - y(t)‖ ≤ ‖x(0) - y(0)‖ e^{Lt}` are derived here. -/
theorem wellPosed {n : ℕ} (hn : 2 < n) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    Convex ℝ (omega n) ∧ Convex ℝ (stateSpace n) ∧
      (∀ ε : ℝ, 0 ≤ ε → IsForwardInvariant (field n β γ ε) (stateSpace n) ∧
        ∃ L : ℝ≥0, LipschitzOnWith L (field n β γ ε) (stateSpace n) ∧
          ∀ x y : ℝ → Fin 5 → ℝ, IsIntegralCurveOn x (fun _ => field n β γ ε) (Ici 0) →
            (∀ t, 0 ≤ t → x t ∈ stateSpace n) →
            IsIntegralCurveOn y (fun _ => field n β γ ε) (Ici 0) →
            (∀ t, 0 ≤ t → y t ∈ stateSpace n) →
            ∀ t, 0 ≤ t → dist (x t) (y t) ≤ dist (x 0) (y 0) * Real.exp (L * t)) ∧
      (IsForwardInvariant (field n β γ 0) (omega n) ∧
        ∃ L : ℝ≥0, LipschitzOnWith L (field n β γ 0) (omega n) ∧
          ∀ x y : ℝ → Fin 5 → ℝ, IsIntegralCurveOn x (fun _ => field n β γ 0) (Ici 0) →
            (∀ t, 0 ≤ t → x t ∈ omega n) →
            IsIntegralCurveOn y (fun _ => field n β γ 0) (Ici 0) →
            (∀ t, 0 ≤ t → y t ∈ omega n) →
            ∀ t, 0 ≤ t → dist (x t) (y t) ≤ dist (x 0) (y 0) * Real.exp (L * t)) := by
  have hn0 : 0 < n := by omega
  refine ⟨convex_omega n, convex_stateSpace n, fun ε hε => ⟨isForwardInvariant_stateSpace hn0 hβ
    hγ.le hε, ?_⟩, isForwardInvariant_omega_zero hn0 hβ hγ.le, ?_⟩
  · obtain ⟨L, hL⟩ := lipschitzOnWith_field n β γ ε
    have hL' := hL.mono (stateSpace_subset_omega n)
    exact ⟨L, hL', fun x y hx hxK hy hyK t ht => by
      simpa using dist_shift_le hL' hx hxK hy hyK le_rfl ht⟩
  · obtain ⟨L, hL⟩ := lipschitzOnWith_field n β γ 0
    exact ⟨L, hL, fun x y hx hxK hy hyK t ht => by
      simpa using dist_shift_le hL hx hxK hy hyK le_rfl ht⟩

/-! ### The next-generation matrix and the thresholds -/

/-- The transmission matrix is entrywise nonnegative for `n > 0` and `β ≥ 0`.

Source: Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, proof of Proposition 1). -/
theorem ngmF_nonneg {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β) (i j : Fin 3) :
    0 ≤ ngmF n β i j := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 ≤ β * ((n : ℝ) - 1) := mul_nonneg hβ (by linarith)
  fin_cases i <;> fin_cases j <;> simp [ngmF, h]

/-- The transition matrix `[[γ + β, 0, -ε], [-β, 2γ, 0], [0, -2γ, γ + ε]]` is a nonsingular
M-matrix for `β ≥ 0`, `γ > 0` and `ε ≥ 0`: its off-diagonal entries are `≤ 0` and every complex
eigenvalue of `-V` has negative real part.

Source: Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, proof of Proposition 1, for `ε > 0`,
where `V⁻¹ ≥ 0` is stated); the M-matrix property is derived here. -/
theorem ngmV_isNonsingularMMatrix {β γ ε : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    (ngmV β γ ε).IsNonsingularMMatrix := by
  refine ⟨fun i j hij => ?_, fun z hz => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ngmV] at hij ⊢ <;> linarith
  · rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
    have hdet : (z + ((γ + β : ℝ) : ℂ)) * (z + ((2 * γ : ℝ) : ℂ)) * (z + ((γ + ε : ℝ) : ℂ)) -
        ((2 * β * γ * ε : ℝ) : ℂ) = ((algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ)) z -
          (-ngmV β γ ε).map (algebraMap ℝ ℂ)).det := by
      rw [Matrix.det_fin_three]
      simp [ngmV, Matrix.algebraMap_matrix_apply]
      ring
    have key : (z + ((γ + β : ℝ) : ℂ)) * (z + ((2 * γ : ℝ) : ℂ)) * (z + ((γ + ε : ℝ) : ℂ)) =
        ((2 * β * γ * ε : ℝ) : ℂ) := by
      rw [← sub_eq_zero, hdet, hz]
    by_contra hre
    push Not at hre
    have hb : ∀ r : ℝ, 0 ≤ r → r ≤ ‖z + (r : ℂ)‖ := fun r hr => by
      have := Complex.re_le_norm (z + (r : ℂ))
      simp only [Complex.add_re, Complex.ofReal_re] at this
      linarith
    have h1 := hb (γ + β) (by linarith)
    have h2 := hb (2 * γ) (by linarith)
    have h3 := hb (γ + ε) (by linarith)
    have hn := congrArg norm key
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
    have hprod : (γ + β) * (2 * γ) * (γ + ε) ≤
        ‖z + ((γ + β : ℝ) : ℂ)‖ * ‖z + ((2 * γ : ℝ) : ℂ)‖ * ‖z + ((γ + ε : ℝ) : ℂ)‖ := by
      apply mul_le_mul (mul_le_mul h1 h2 (by linarith) (norm_nonneg _)) h3 (by linarith)
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [mul_pos hγ hγ, mul_nonneg hβ hγ.le, mul_nonneg (mul_nonneg hβ hγ.le) hε,
      mul_nonneg hγ.le hε, mul_pos (mul_pos hγ hγ) hγ]

/-- The inverse of the transition matrix, for `γ ≠ 0` and `γ + β + ε ≠ 0`. -/
private theorem ngmV_inv {β γ ε : ℝ} (hγ : γ ≠ 0) (hΔ : γ + β + ε ≠ 0) :
    (ngmV β γ ε)⁻¹ = (2 * γ ^ 2 * (γ + β + ε))⁻¹ •
      !![2 * γ * (γ + ε), 2 * γ * ε, 2 * γ * ε;
        β * (γ + ε), (γ + β) * (γ + ε), β * ε;
        2 * β * γ, 2 * γ * (γ + β), 2 * γ * (γ + β)] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [ngmV, Matrix.mul_smul, Matrix.mul_fin_three, Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hγ, hΔ] <;> field_simp <;> ring

/-- **The edge reproduction number as a spectral radius.** For `n > 0`, `β ≥ 0`, `γ > 0` and
`ε ≥ 0`, the spectral radius of the next-generation matrix `F V⁻¹` of the transmission matrix
`F` and the transition matrix `V` is `β(n - 1)(γ + ε) / (γ(γ + β + ε))`.

Source: Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021, Proposition 1 with Eq. (12), for
`ε > 0`); the case `ε = 0` is derived here. -/
theorem R0_ngm {n : ℕ} (hn : 0 < n) {β γ ε : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    NextGenerationMatrix.R0 (ngmF n β) (ngmV β γ ε) =
      β * (n - 1) * (γ + ε) / (γ * (γ + β + ε)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΔ : 0 < γ + β + ε := by linarith
  set r := β * (n - 1) * (γ + ε) / (γ * (γ + β + ε)) with hr
  set u := β * (n - 1) * (2 * γ * ε) / (2 * γ ^ 2 * (γ + β + ε)) with hu
  have hK : ngmF n β * (ngmV β γ ε)⁻¹ = !![r, u, u; 0, 0, 0; 0, 0, 0] := by
    rw [ngmV_inv hγ.ne' hΔ.ne', ngmF, Matrix.mul_smul, Matrix.mul_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hr, hu] <;> field_simp
  have hs : spectrum ℂ ((!![r, u, u; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).map
      (algebraMap ℝ ℂ)) = {(r : ℂ), 0} := by
    ext z
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_three]
    simp [Matrix.algebraMap_matrix_apply, mul_eq_zero, sub_eq_zero]
  have hr0 : 0 ≤ r := by
    rw [hr]; exact div_nonneg (mul_nonneg (mul_nonneg hβ (by linarith)) (by linarith))
      (by positivity)
  rw [NextGenerationMatrix.R0, hK, spectralRadius, quasispectrum_eq_spectrum_union_zero, hs,
    Set.union_singleton, Set.insert_eq_of_mem (by simp), iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hr0]

/-- **Thresholds and the edge reproduction number** (Jardón-Kojakhmetov, Kuehn, Pugliese and
Sensi 2021). Let `n > 2`, `β ≥ 0` and `γ > 0`, let `F` be the `3 × 3` matrix that is zero except
for the entry `β(n - 1)` in its first row and column, and
`V_ε = [[γ + β, 0, -ε], [-β, 2γ, 0], [0, -2γ, γ + ε]]`. With `R₀ = β(n - 2)/γ` and
`R₁ = β(n - 1)/(β + γ)`:

* each of `R₀ < 1` and `R₁ < 1` is equivalent to `β(n - 2) < γ`, and each of `R₀ > 1` and
  `R₁ > 1` to `β(n - 2) > γ`;
* at zero waning, the spectral radius of `F V_0⁻¹` is `R₁`; `β(n - 1)(γ + ε)/(γ(γ + β + ε))`
  tends to `R₁` as `ε → 0⁺`; and every complex eigenvalue of `F - V_0` has negative real part
  exactly when `β(n - 2) < γ`, while some eigenvalue has positive real part exactly when
  `β(n - 2) > γ`;
* for every `ε > 0`, `F` is entrywise nonnegative, `V_ε` is a nonsingular M-matrix, and the
  spectral radius of `F V_ε⁻¹` is `β(n - 1)(γ + ε)/(γ(γ + β + ε))`, the edge reproduction
  number.

Source: Jardón-Kojakhmetov–Kuehn–Pugliese–Sensi (2021), Eq. (9) with Remark 1 for the
equivalences, and Proposition 1 with Eq. (12) for `ε > 0`; the clauses at zero waning and the
limit are derived here. -/
theorem thresholds {n : ℕ} (hn : 2 < n) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ((β * (n - 2) / γ < 1 ↔ β * (n - 2) < γ) ∧ (β * (n - 1) / (β + γ) < 1 ↔ β * (n - 2) < γ) ∧
      (1 < β * (n - 2) / γ ↔ γ < β * (n - 2)) ∧
      (1 < β * (n - 1) / (β + γ) ↔ γ < β * (n - 2))) ∧
    (NextGenerationMatrix.R0 (ngmF n β) (ngmV β γ 0) = β * (n - 1) / (β + γ) ∧
      Tendsto (fun ε : ℝ => β * (n - 1) * (γ + ε) / (γ * (γ + β + ε))) (𝓝[>] 0)
        (𝓝 (β * (n - 1) / (β + γ))) ∧
      ((ngmF n β - ngmV β γ 0).IsHurwitz ↔ β * (n - 2) < γ) ∧
      ((∃ μ ∈ spectrum ℂ ((ngmF n β - ngmV β γ 0).map (algebraMap ℝ ℂ)), 0 < μ.re) ↔
        γ < β * (n - 2))) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ i j, 0 ≤ ngmF n β i j) ∧ (ngmV β γ ε).IsNonsingularMMatrix ∧
      NextGenerationMatrix.R0 (ngmF n β) (ngmV β γ ε) =
        β * (n - 1) * (γ + ε) / (γ * (γ + β + ε))) := by
  have hn0 : 0 < n := by omega
  have hβγ : 0 < β + γ := by linarith
  have hR0 : NextGenerationMatrix.R0 (ngmF n β) (ngmV β γ 0) = β * (n - 1) / (β + γ) := by
    rw [R0_ngm hn0 hβ hγ le_rfl]
    field_simp
    ring
  have h1 : β * (n - 1) / (β + γ) < 1 ↔ β * (n - 2) < γ := by
    rw [div_lt_one hβγ]; constructor <;> intro h <;> linarith
  have h2 : 1 < β * (n - 1) / (β + γ) ↔ γ < β * (n - 2) := by
    rw [one_lt_div hβγ]; constructor <;> intro h <;> linarith
  refine ⟨⟨div_lt_one hγ, h1, one_lt_div hγ, h2⟩, ⟨hR0, ?_, ?_, ?_⟩, fun ε hε =>
    ⟨ngmF_nonneg hn0 hβ, ngmV_isNonsingularMMatrix hβ hγ hε.le, R0_ngm hn0 hβ hγ hε.le⟩⟩
  · have hc : ContinuousAt (fun ε : ℝ => β * (n - 1) * (γ + ε) / (γ * (γ + β + ε))) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp only [add_zero]; positivity
    have := hc.tendsto
    have heq : β * (n - 1) * (γ + 0) / (γ * (γ + β + 0)) = β * (n - 1) / (β + γ) := by
      field_simp; ring
    rw [heq] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  · rw [NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one (ngmF_nonneg hn0 hβ)
      (ngmV_isNonsingularMMatrix hβ hγ le_rfl), hR0, h1]
  · rw [NextGenerationMatrix.exists_re_pos_iff_one_lt_R0 (ngmF_nonneg hn0 hβ)
      (ngmV_isNonsingularMMatrix hβ hγ le_rfl), hR0, h2]

end Domains.Biology.Epidemiology.PairwiseSIRS
