/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite occupancy chain with symmetric rate perturbations

On the states `0, …, N`, the upward and downward rates have respective linear parts
`a * (N - k)` and `b * k`. The same perturbation is added to each rate in the interior,
and is zero at the endpoints. Thus it changes the total jump rate, but not the drift.

The three polynomial profiles below are the finite-state prescriptions in Rempala and
Pawlikowska, *Limit Theorems for Hybridization Reactions on Oligonucleotide Microarrays*,
Definition 2.1 and Section 2 (arXiv:0802.1192). All rates here are symbolic real parameters.
-/

namespace ProbabilityTheory.FiniteOccupancy

/-- The three polynomial profiles on the interior of a finite occupancy chain. -/
public inductive NoiseProfile where
  /-- The rate perturbation is linear in the number of occupied states. -/
  | rising
  /-- The rate perturbation is linear in the number of unoccupied states. -/
  | falling
  /-- The rate perturbation is proportional to the product of the two counts. -/
  | quadratic

/-- Apply the selected profile with scale `c`, setting both endpoint values to zero. -/
@[expose] public def noise (profile : NoiseProfile) (N : ℕ) (c : ℝ) (k : Fin (N + 1)) : ℝ :=
  if k.val = 0 ∨ k.val = N then 0 else
    match profile with
    | .rising => c * N * k.val
    | .falling => c * N * ((N : ℝ) - k.val)
    | .quadratic => c * k.val * ((N : ℝ) - k.val)

/-- The upward jump rate from state `k`. -/
@[expose] public def birthRate (N : ℕ) (a : ℝ) (s : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  a * ((N : ℝ) - k.val) + s k

/-- The downward jump rate from state `k`. -/
@[expose] public def deathRate (N : ℕ) (b : ℝ) (s : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  b * k.val + s k

/-- The perturbation vanishes at either endpoint, including the case `N = 0`. -/
public theorem noise_eq_zero_of_endpoint (profile : NoiseProfile) (N : ℕ) (c : ℝ)
    (k : Fin (N + 1)) (hk : k.val = 0 ∨ k.val = N) : noise profile N c k = 0 := by
  unfold noise
  exact ite_eq_left hk

/-- All three profiles give nonnegative perturbations at nonnegative scale. -/
public theorem noise_nonneg (profile : NoiseProfile) (N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (k : Fin (N + 1)) : 0 ≤ noise profile N c k := by
  have hle : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  have hgap : 0 ≤ (N : ℝ) - k.val := sub_nonneg.mpr (by exact_mod_cast hle)
  unfold noise
  split
  · exact le_rfl
  · cases profile <;> positivity

/-- The upward rate is nonnegative for nonnegative linear coefficient and perturbation. -/
public theorem birthRate_nonneg (N : ℕ) {a : ℝ} {s : Fin (N + 1) → ℝ}
    (ha : 0 ≤ a) (hs : ∀ k, 0 ≤ s k) (k : Fin (N + 1)) : 0 ≤ birthRate N a s k := by
  have hle : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  exact add_nonneg (mul_nonneg ha (sub_nonneg.mpr (by exact_mod_cast hle))) (hs k)

/-- The downward rate is nonnegative for nonnegative linear coefficient and perturbation. -/
public theorem deathRate_nonneg (N : ℕ) {b : ℝ} {s : Fin (N + 1) → ℝ}
    (hb : 0 ≤ b) (hs : ∀ k, 0 ≤ s k) (k : Fin (N + 1)) : 0 ≤ deathRate N b s k := by
  exact add_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) (hs k)

/-- The upward jump is disabled at the top endpoint if the perturbation vanishes there. -/
public theorem birthRate_eq_zero_at_top (N : ℕ) (a : ℝ) (s : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) (hk : k.val = N) (hs : s k = 0) : birthRate N a s k = 0 := by
  simp [birthRate, hk, hs]

/-- The downward jump is disabled at zero if the perturbation vanishes there. -/
public theorem deathRate_eq_zero_at_bottom (N : ℕ) (b : ℝ) (s : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) (hk : k.val = 0) (hs : s k = 0) : deathRate N b s k = 0 := by
  simp [deathRate, hk, hs]

/-- The drift is `birthRate N a s k - deathRate N b s k = a * N - (a + b) * k.val`,
so the perturbation shared by the two rates cancels. -/
public theorem birthRate_sub_deathRate (N : ℕ) (a b : ℝ) (s : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : birthRate N a s k - deathRate N b s k =
    a * N - (a + b) * k.val := by
  unfold birthRate deathRate
  ring

private def adjacentRate (N : ℕ) (a b : ℝ) (s : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : ℝ :=
  if i.val + 1 = j.val then birthRate N a s i
  else if j.val + 1 = i.val then deathRate N b s i else 0

/-- The finite-chain generator, with a diagonal chosen to make each row sum to zero. -/
public def generator (N : ℕ) (a b : ℝ) (s : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => adjacentRate N a b s i j - if j = i then ∑ k, adjacentRate N a b s i k else 0

/-- The generator's upward entry is the birth rate. -/
public theorem generator_up (N : ℕ) (a b : ℝ) (s : Fin (N + 1) → ℝ)
    {i j : Fin (N + 1)} (h : i.val + 1 = j.val) :
    generator N a b s i j = birthRate N a s i := by
  have hn : j ≠ i := by
    intro hij
    subst j
    omega
  simp [generator, adjacentRate, h, hn]

/-- The generator's downward entry is the death rate. -/
public theorem generator_down (N : ℕ) (a b : ℝ) (s : Fin (N + 1) → ℝ)
    {i j : Fin (N + 1)} (h : j.val + 1 = i.val) :
    generator N a b s i j = deathRate N b s i := by
  have hn : j ≠ i := by
    intro hij
    subst j
    omega
  have hup : i.val + 1 ≠ j.val := by omega
  simp [generator, adjacentRate, h, hn, hup]

/-- Non-neighboring distinct states have no direct jumps. -/
public theorem generator_eq_zero_of_nonadjacent (N : ℕ) (a b : ℝ) (s : Fin (N + 1) → ℝ)
    {i j : Fin (N + 1)} (hne : i ≠ j) (hup : i.val + 1 ≠ j.val)
    (hdown : j.val + 1 ≠ i.val) : generator N a b s i j = 0 := by
  simp [generator, adjacentRate, hne.symm, hup, hdown]

/-- For `0 ≤ a`, `0 ≤ b` and pointwise nonnegative `s`, `generator N a b s` is a
rate matrix. This includes the singleton state when `N = 0`. -/
public theorem isRateMatrix_generator (N : ℕ) {a b : ℝ} {s : Fin (N + 1) → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : ∀ k, 0 ≤ s k) : IsRateMatrix (generator N a b s) where
  nonneg_of_ne := by
    intro i j hne
    simp only [generator, ite_eq_right hne.symm, sub_zero, adjacentRate]
    split
    · exact birthRate_nonneg N ha hs i
    · split
      · exact deathRate_nonneg N hb hs i
      · exact le_rfl
  sum_row := by
    intro i
    simp [generator, Finset.sum_sub_distrib]

end ProbabilityTheory.FiniteOccupancy
