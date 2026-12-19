/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tie-decay networks

A tie-decay network on `N` nodes is a time-dependent symmetric matrix `B(t) = (b i j t)` of
real tie strengths with zero diagonal, in which each tie decays exponentially between the
interactions of its two nodes and jumps by `1` at each interaction. With decay coefficient
`α > 0` and interaction times `t₁, t₂, …` of the nodes `i` and `j`,

`b i j t = b i j 0 * exp (-α t) + ∑_{k : t_k < t} exp (-α (t - t_k))`,

the Heaviside factor `H (t - t_k)` of the source being `1` on every term of the sum. Interactions
are undirected and no node interacts with itself.

With a time step `Δt`, the discretized network is the sequence of snapshots `B⁽τ⁾`, `τ = 0, 1, …`,
given by `B⁽⁰⁾ = B(0)` and `B⁽τ⁾ = exp (-α Δt) • B⁽τ⁻¹⁾ + A⁽τ⁾`, where `A⁽τ⁾` is the symmetric
`0/1` indicator matrix of the pairs that interact in `((τ - 1) Δt, τ Δt]`.

Interaction times are positive, so that `B(0)` is the initial matrix and every interaction falls
in some step `τ ≥ 1`, and a pair interacts only finitely often before any time, so that every sum
above is finite. A pair interacting several times at one instant is counted once.

Source: Q. Chen and M. A. Porter, *Epidemic thresholds of infectious diseases on tie-decay
networks*, arXiv:2009.12932 (2020), Section 2 (Model Setup), equations (2.1) and (2.3), after
Ahmad, Porter and Beguerisse-Díaz.

## Main definitions

* `TieDecayNetwork N`: the decay coefficient, the initial tie strengths and the interaction times
  of a tie-decay network on `N` nodes.
* `TieDecayNetwork.strength`: the tie-strength matrix `B(t)`.
* `TieDecayNetwork.stepIndicator`, `TieDecayNetwork.snapshot`: the interaction indicator `A⁽τ⁾`
  and the snapshot `B⁽τ⁾` of the discretized network.

## Main results

* `TieDecayNetwork.strength_isSymm`, `TieDecayNetwork.strength_self`: `B(t)` is symmetric with
  zero diagonal; `TieDecayNetwork.strength_zero`: `B(0)` is the initial matrix.
* `TieDecayNetwork.strength_add_of_forall_not_mem`: between interactions a tie decays by the
  factor `exp (-α h)` over a time `h`.
* `TieDecayNetwork.strength_add_of_inter_eq_singleton`: an interaction adds `1` to the tie, which
  then decays.
* `TieDecayNetwork.snapshot_isSymm`, `TieDecayNetwork.snapshot_self`: the snapshots are symmetric
  with zero diagonal.
-/

@[expose] public section

open Set

namespace Domains.Biology.Epidemiology

/-- A **tie-decay network** on `N` nodes: a decay coefficient `α > 0`, a symmetric matrix of
initial real tie strengths `B(0)` with zero diagonal, and for each pair of nodes `i`, `j` the set of
times at which they interact. Interactions are undirected (the set for `i, j` is the set for
`j, i`), no node interacts with itself, every interaction time is positive, and a pair interacts
only finitely often before any time. -/
structure TieDecayNetwork (N : ℕ) where
  /-- The decay coefficient `α` of the tie strengths. -/
  decay : ℝ
  decay_pos : 0 < decay
  /-- The initial tie strengths `B(0)`. -/
  initial : Matrix (Fin N) (Fin N) ℝ
  initial_isSymm : initial.IsSymm
  initial_self : ∀ i, initial i i = 0
  /-- The times at which the nodes `i` and `j` interact. -/
  times : Fin N → Fin N → Set ℝ
  times_symm : ∀ i j, times i j = times j i
  times_self : ∀ i, times i i = ∅
  times_pos : ∀ i j, ∀ s ∈ times i j, 0 < s
  times_finite : ∀ i j t, (times i j ∩ Iio t).Finite

namespace TieDecayNetwork

variable {N : ℕ} (B : TieDecayNetwork N)

/-- The **tie strengths** `B(t)` of a tie-decay network at time `t`: the entry for the nodes `i`
and `j` is `b i j 0 * exp (-α t) + ∑ exp (-α (t - s))`, the sum over the interaction times `s < t`
of `i` and `j`. -/
noncomputable def strength (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => B.initial i j * Real.exp (-B.decay * t) +
    ∑ᶠ s ∈ B.times i j ∩ Iio t, Real.exp (-B.decay * (t - s))

open Classical in
/-- The **interaction indicator** `A⁽τ⁾` of step `τ` for the time step `Δt`: its entry for the
nodes `i` and `j` is `1` if they interact at some time in `((τ - 1) Δt, τ Δt]`, and `0`
otherwise. -/
noncomputable def stepIndicator (Δt : ℝ) (τ : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if (B.times i j ∩ Ioc (((τ : ℝ) - 1) * Δt) (τ * Δt)).Nonempty then 1 else 0

/-- The **snapshots** `B⁽τ⁾` of the tie-decay network discretized with time step `Δt`:
`B⁽⁰⁾ = B(0)` and `B⁽τ⁾ = exp (-α Δt) • B⁽τ⁻¹⁾ + A⁽τ⁾`. -/
noncomputable def snapshot (Δt : ℝ) : ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => B.initial
  | τ + 1 => Real.exp (-B.decay * Δt) • snapshot Δt τ + B.stepIndicator Δt (τ + 1)

@[simp]
theorem snapshot_zero (Δt : ℝ) : B.snapshot Δt 0 = B.initial := rfl

theorem snapshot_succ (Δt : ℝ) (τ : ℕ) :
    B.snapshot Δt (τ + 1) =
      Real.exp (-B.decay * Δt) • B.snapshot Δt τ + B.stepIndicator Δt (τ + 1) := rfl

/-- The tie strengths are symmetric at every time. -/
theorem strength_isSymm (t : ℝ) : (B.strength t).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [strength, B.times_symm j i, B.initial_isSymm.apply i j]

/-- No node has a tie with itself. -/
@[simp]
theorem strength_self (t : ℝ) (i : Fin N) : B.strength t i i = 0 := by
  simp [strength, B.initial_self, B.times_self]

/-- At time `0` the tie strengths are the initial ones. -/
@[simp]
theorem strength_zero : B.strength 0 = B.initial := by
  ext i j
  have : B.times i j ∩ Iio 0 = ∅ := by
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false, not_and]
    exact fun hs hlt => lt_asymm (B.times_pos i j s hs) hlt
  simp [strength, this]

/-- **Decay between interactions.** If `h ≥ 0` and the nodes `i` and `j` do not interact in
`[t, t + h)`, then their tie strength at `t + h` is `exp (-α h)` times that at `t`. -/
theorem strength_add_of_forall_not_mem {i j : Fin N} {t h : ℝ} (hh : 0 ≤ h)
    (hno : ∀ s ∈ B.times i j, s < t ∨ t + h ≤ s) :
    B.strength (t + h) i j = Real.exp (-B.decay * h) * B.strength t i j := by
  have hset : B.times i j ∩ Iio (t + h) = B.times i j ∩ Iio t := by
    ext s
    simp only [mem_inter_iff, mem_Iio]
    exact ⟨fun ⟨hs, hlt⟩ => ⟨hs, (hno s hs).resolve_right (not_le.mpr hlt)⟩,
      fun ⟨hs, hlt⟩ => ⟨hs, by linarith⟩⟩
  have h₁ : Real.exp (-B.decay * (t + h)) = Real.exp (-B.decay * h) * Real.exp (-B.decay * t) := by
    rw [← Real.exp_add]
    ring_nf
  have h₂ : ∑ᶠ s ∈ B.times i j ∩ Iio t, Real.exp (-B.decay * (t + h - s)) =
      Real.exp (-B.decay * h) * ∑ᶠ s ∈ B.times i j ∩ Iio t, Real.exp (-B.decay * (t - s)) := by
    rw [mul_finsum_mem]
    refine finsum_mem_congr rfl fun s _ => ?_
    rw [← Real.exp_add]
    ring_nf
  simp only [strength, hset, h₁, h₂]
  ring

/-- **Jump at an interaction.** If `h > 0` and `s` is the only interaction time of the nodes `i`
and `j` in `[s, s + h)`, then their tie strength at `s + h` is `exp (-α h) (b i j s + 1)`: the
interaction at `s` adds `1` to the tie, which then decays. -/
theorem strength_add_of_inter_eq_singleton {i j : Fin N} {s h : ℝ} (hh : 0 < h)
    (hs : B.times i j ∩ Ico s (s + h) = {s}) :
    B.strength (s + h) i j = Real.exp (-B.decay * h) * (B.strength s i j + 1) := by
  have hmem : s ∈ B.times i j := by
    have : s ∈ B.times i j ∩ Ico s (s + h) := hs ▸ mem_singleton s
    exact this.1
  have hset : B.times i j ∩ Iio (s + h) = insert s (B.times i j ∩ Iio s) := by
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_insert_iff]
    constructor
    · rintro ⟨hu, hlt⟩
      by_cases hus : u < s
      · exact Or.inr ⟨hu, hus⟩
      · have : u ∈ B.times i j ∩ Ico s (s + h) := ⟨hu, not_lt.mp hus, hlt⟩
        rw [hs] at this
        exact Or.inl this
    · rintro (rfl | ⟨hu, hlt⟩)
      · exact ⟨hmem, by linarith⟩
      · exact ⟨hu, by linarith⟩
  have hnot : s ∉ B.times i j ∩ Iio s := fun h' => lt_irrefl s h'.2
  have h₁ : Real.exp (-B.decay * (s + h)) = Real.exp (-B.decay * h) * Real.exp (-B.decay * s) := by
    rw [← Real.exp_add]
    ring_nf
  have h₂ : ∑ᶠ u ∈ B.times i j ∩ Iio s, Real.exp (-B.decay * (s + h - u)) =
      Real.exp (-B.decay * h) * ∑ᶠ u ∈ B.times i j ∩ Iio s, Real.exp (-B.decay * (s - u)) := by
    rw [mul_finsum_mem]
    refine finsum_mem_congr rfl fun u _ => ?_
    rw [← Real.exp_add]
    ring_nf
  have h₃ : Real.exp (-B.decay * (s + h - s)) = Real.exp (-B.decay * h) := by
    ring_nf
  simp only [strength, hset, finsum_mem_insert _ hnot (B.times_finite i j s), h₁, h₂, h₃]
  ring

/-- Each interaction indicator is symmetric. -/
theorem stepIndicator_isSymm (Δt : ℝ) (τ : ℕ) : (B.stepIndicator Δt τ).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [stepIndicator]
    rw [B.times_symm j i]

/-- The snapshots of the discretized network are symmetric. -/
theorem snapshot_isSymm (Δt : ℝ) (τ : ℕ) : (B.snapshot Δt τ).IsSymm := by
  induction τ with
  | zero => exact B.initial_isSymm
  | succ τ ih => exact (ih.smul _).add (B.stepIndicator_isSymm Δt (τ + 1))

/-- No node has a tie with itself in any snapshot. -/
@[simp]
theorem snapshot_self (Δt : ℝ) (τ : ℕ) (i : Fin N) : B.snapshot Δt τ i i = 0 := by
  induction τ with
  | zero => exact B.initial_self i
  | succ τ ih => simp [snapshot_succ, ih, stepIndicator, B.times_self]

end TieDecayNetwork

end Domains.Biology.Epidemiology
