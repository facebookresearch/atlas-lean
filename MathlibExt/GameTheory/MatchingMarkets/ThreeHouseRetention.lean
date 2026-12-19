/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Joint retention from the individual probabilities in a house exchange -/

@[expose] public section
namespace MathlibExt.GameTheory.ThreeHouseRetention

/-- **Individual assignment marginals of a three-house lottery.** Houses start with
owners zero, one and two. Enumerate the identity, the two oriented three-cycles, then
the swaps fixing zero, one and two respectively. Each row of the table is one actual
permutation. Add the probabilities of rows assigning house $j$ to owner $i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.3, p. 311, considers doubly
stochastic matrices. The assignment lottery and its marginals are defined here. -/
def marginal (P : Fin 6 → ℝ) (i j : Fin 3) : ℝ :=
  let a : Fin 6 → Fin 3 → Fin 3 :=
    ![![0, 1, 2],![1, 2, 0],![2, 0, 1],![0, 2, 1],![2, 1, 0],![1, 0, 2]]
  ∑ k, if a k i=j then P k else 0

/-- **Directional turnover can force families to keep their houses together.** Suppose
each owner keeps its house with probability $d$, takes the next cyclic house with
probability $v$, and takes the remaining house with probability $w$, where $d,v,w≥0$
and $d+v+w=1$. Every joint law with that matrix is determined by the probability $z$
of retaining all three houses. The exact interval is $[\max(0,d-v,d-w),d]$, and every
point is attainable. The probability of *no* retention is $1-3d+2z$: assigning more
mass to universal retention necessarily increases complete turnover too. With all
individual retention probabilities fixed at one third, equal directional rates allow
zero universal retention, but purely clockwise turnover forces its probability to one third.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.3, p. 311, discusses assignment
matrices. The interval and forced joint retention are derived here. -/
theorem range (d v w : ℝ) (dn : 0 ≤ d) (vn : 0 ≤ v) (wn : 0 ≤ w) (total : d + v + w = 1) :
    let fit := fun a b c (P : Fin 6 → ℝ) => (∀ k, 0 ≤ P k) ∧ (∑ k, P k)=1 ∧
      ∀ i j : Fin 3, marginal P i j=(if j=i then a else if j=i + 1 then b else c)
    let L := max 0 (max (d - v) (d - w)); let I := Set.Icc L d
    let law := fun z => (![z, v - d + z, w - d + z, d - z, d - z, d - z] : Fin 6 → ℝ)
    (∀ P, fit d v w P ↔ P 0 ∈ I ∧ P=law (P 0)) ∧
      (∀ z, (∃ P, fit d v w P ∧ P 0=z) ↔ z ∈ I) ∧ L ≤ d ∧
      (∀ P, fit d v w P → P 1 + P 2=1 - 3 * d + 2 * P 0) ∧
      (∃ P, fit (1 / 3) (1 / 3) (1 / 3) P ∧ P 0=0) ∧
      (∀ P, fit (1 / 3) (2 / 3) 0 P → P 0=1 / 3) := by
  intro fit L I law
  have extract a b c P (ok : fit a b c P) :
      P 3=a - P 0 ∧ P 4=a - P 0 ∧ P 5=a - P 0 ∧ P 1=b - a + P 0 ∧ P 2=c - a + P 0 := by
    have h0 := ok.2.2 0 0; have h1 := ok.2.2 1 1; have h2 := ok.2.2 2 2
    have f := ok.2.2 0 1; have back := ok.2.2 0 2
    norm_num [marginal, Fin.sum_univ_succ] at h0 h1 h2 f back
    exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2],
      by linarith only [f, h2], by linarith only [back, h1]⟩
  have build z (inside : z ∈ I) : fit d v w (law z) := by
    obtain ⟨lower, upper⟩ := inside
    have zz := (le_max_left ..).trans lower
    have l := (le_max_left (d - v) (d - w)).trans ((le_max_right ..).trans lower)
    have r := (le_max_right (d - v) (d - w)).trans ((le_max_right ..).trans lower)
    refine ⟨?_, ?_, ?_⟩
    · intro k; fin_cases k <;> dsimp [law] <;> linarith only [zz, l, r, upper]
    · rw [Fin.sum_univ_succ]; norm_num [law, Fin.sum_univ_succ]; linarith only [total]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [marginal, law, Fin.sum_univ_succ]
  have test P : fit d v w P ↔ P 0 ∈ I ∧ P=law (P 0) := by
    constructor
    · intro ok; obtain ⟨a, b, c, f, g⟩ := extract _ _ _ _ ok
      refine ⟨⟨max_le (ok.1 0) (max_le (by linarith only [f, ok.1 1])
        (by linarith only [g, ok.1 2])), by linarith only [a, ok.1 3]⟩, ?_⟩
      funext k; fin_cases k <;> dsimp [law] <;> assumption
    · rintro ⟨iz, e⟩; have ok := build _ iz; rwa [← e] at ok
  refine ⟨test, ?_, max_le dn (max_le (by linarith only [vn]) (by linarith only [wn])), ?_, ?_, ?_⟩
  · intro z; constructor
    · rintro ⟨P, h, rfl⟩; exact ((test _).1 h).1
    · intro iz; exact ⟨law z, build _ iz, rfl⟩
  · intro P ok; obtain ⟨_, _, _, e, f⟩ := extract _ _ _ _ ok; linarith only [total, e, f]
  · refine ⟨![0, 0, 0, 1 / 3, 1 / 3, 1 / 3],⟨?_, ?_, ?_⟩, rfl⟩
    · intro k; fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [marginal, Fin.sum_univ_succ]
  · intro P ok; obtain ⟨e, _, _, _, f⟩ := extract _ _ _ _ ok; linarith only [e, f, ok.1 2, ok.1 3]

end MathlibExt.GameTheory.ThreeHouseRetention
