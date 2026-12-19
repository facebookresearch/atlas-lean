/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Distance-game security loss as an endpoint transport cost -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EndpointTransportShortfall

open Finset

/-- **Median-split security payoff.** In the absolute-distance game on the unit interval,
split the maximizing law into two finite lists of atoms, each of mass one half. Every left
atom is at or below $m$, every right atom at or above $m$; tied atoms may have their mass
split across lists. Against a pure location $y$ the expected payoff is the mean distance
to $y$. The median $m$ attains its least possible value, equal to the right block's first
moment minus the left block's first moment. No uniformity of the atoms is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.24, p. 54, poses the absolute-distance
game and its value. The finite weighted median certificate is proved here. -/
theorem median {I J : Type*} [Fintype I] [Fintype J] (x w : I → ℝ) (z v : J → ℝ) (m : ℝ)
    (wx : ∀ i, 0 ≤ w i) (vz : ∀ j, 0 ≤ v j) (lw : (∑ i, w i) = 1 / 2) (rwgt : (∑ j, v j) = 1 / 2)
    (xl : ∀ i, x i ≤ m) (zr : ∀ j, m ≤ z j) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    let f := fun y => (∑ i, w i*|y - x i|) + (∑ j, v j*|z j - y|)
    IsLeast (f '' Set.Icc (0 : ℝ) 1) ((∑ j, v j * z j) - (∑ i, w i * x i)) := by
  intro f
  have affine (y : ℝ) : (∑ i, w i * (y - x i)) + (∑ j, v j * (z j - y)) =
      (∑ j, v j * z j) - (∑ i, w i * x i) := by
    simp_rw [mul_sub, sum_sub_distrib,← sum_mul, lw, rwgt]; ring
  constructor
  · refine ⟨m, hm, ?_⟩; dsimp [f]; simp_rw [abs_of_nonneg (sub_nonneg.mpr (xl _)),
      abs_of_nonneg (sub_nonneg.mpr (zr _))]; exact affine m
  · rintro _ ⟨y, _, rfl⟩; rw [← affine y]; apply add_le_add
    · apply sum_le_sum; intro i _; exact mul_le_mul_of_nonneg_left (le_abs_self _) (wx i)
    · apply sum_le_sum; intro j _; exact mul_le_mul_of_nonneg_left (le_abs_self _) (vz j)

/-- **Exact transport identity for security shortfall.** For a finite half-mass split at a
median $m$ in $[0,1]$, transport the whole distribution to the fair lottery on zero and one,
at cost equal to the distance moved times mass. Each atom may be divided arbitrarily between
the two endpoints. The minimum cost is exactly one half minus the median security payoff.
Sending the entire left half to zero and right half to one attains it. Mass at the median can
be allocated either way if the endpoint totals are retained. In particular near-optimality
in security is equivalent, with constant one, to proximity in this transport cost.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.24, p. 54, asks for the distance-game
value of one half. The metric identity and sharp coupling certificate are proved here. -/
theorem transport {I J : Type*} [Fintype I] [Fintype J] (x w : I → ℝ) (z v : J → ℝ) (m : ℝ)
    (wx : ∀ i, 0 ≤ w i) (vz : ∀ j, 0 ≤ v j) (lw : (∑ i, w i) = 1 / 2) (rwgt : (∑ j, v j) = 1 / 2)
    (xl : ∀ i, x i ∈ Set.Icc 0 m) (zr : ∀ j, z j ∈ Set.Icc m 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    let cost := fun (r : I → ℝ) (s : J → ℝ) =>
      (∑ i, ((w i - r i) * x i + r i * (1 - x i))) + (∑ j, ((v j - s j) * z j + s j * (1 - z j)))
    let V := (∑ j, v j * z j) - (∑ i, w i * x i)
    IsLeast {c : ℝ | ∃ r s, (∀ i, r i ∈ Set.Icc 0 (w i)) ∧ (∀ j, s j ∈ Set.Icc 0 (v j)) ∧
      (∑ i, r i) + (∑ j, s j) = 1 / 2 ∧ c=cost r s} (1 / 2 - V) ∧
      IsLeast ((fun y => (∑ i, w i*|y - x i|) + (∑ j, v j*|z j - y|)) '' Set.Icc (0 : ℝ) 1) V := by
  intro cost V
  refine ⟨⟨?_, ?_⟩, median x w z v m wx vz lw rwgt (fun i => (xl i).2) (fun j => (zr j).1) hm⟩
  · refine ⟨fun _ => 0, v, fun i => ⟨le_rfl, wx i⟩, fun j => ⟨vz j, le_rfl⟩, by simp [rwgt], ?_⟩
    dsimp [cost, V]; simp only [sub_zero, zero_mul, add_zero, sub_self, zero_add, mul_sub, mul_one,
      sum_sub_distrib, rwgt]; ring
  · rintro _ ⟨r, s, hr, hs, mass, rfl⟩
    have l := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hr i).1 (sub_nonneg.mpr (xl i).2))
    have h := sum_nonneg (s := univ) (fun j _ =>
      mul_nonneg (sub_nonneg.mpr (hs j).2) (sub_nonneg.mpr (zr j).1))
    dsimp [cost, V]
    simp_rw [sub_mul, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,← sum_mul] at *
    linarith [congrArg (fun t : ℝ => t * m) mass, congrArg (fun t : ℝ => t * m) rwgt]

end MathlibExt.GameTheory.EndpointTransportShortfall
