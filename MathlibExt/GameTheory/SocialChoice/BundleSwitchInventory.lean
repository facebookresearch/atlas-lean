/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Recovering switching inventories for a series of bundled ballots -/

@[expose] public section
namespace MathlibExt.GameTheory.BundleSwitchInventory
open Finset

/-- **One-crossing support inventories.** As the weight on the second issue rises over
$n+1$ proposed packages, one bloc of size $A$ starts in favor and each of its members
moves to opposition once. A second bloc of size $B$ moves the other way once. There are
$k$ permanent supporters. At transition $i$, let $d_i,u_i$ count departures and arrivals.
The observed yes counts $s_i$ record only their net difference. Abstentions and changes
back within a bloc are not part of this model. The counts have no voter labels.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, uses voting profiles.
The sequence of package ballots and switch counts are defined here. -/
def Fits (n k A B : ℕ) (s d u : ℕ → ℕ) := s 0=k + A ∧ (∑ i ∈ range n, d i)=A ∧
  (∑ i ∈ range n, u i)=B ∧ ∀ i < n, s (i + 1) + d i=s i + u i

/-- **The exact hidden switch inventory.** For each transition, the minimum up-flow is
the positive part of the observed increase and the minimum down-flow is the positive part
of its decrease. A compatible pair of flows adds the same nonnegative integer $h_i$ to
both minima. If there is at least one transition, a profile exists exactly when the
initial and final counts agree with their bloc totals and the sum of the minimum up-flows
is at most $B$. In that case *every* allocation of the remaining $B$ minus that minimum
among the transition gaps works. It is unique for a given flow pair and is recovered as
the smaller of the two flows at each date. Only the first $n$ transitions are constrained.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes a voting
rule on profiles. The sharp inverse for single-crossing bundled ballots is proved here. -/
theorem recover (n k A B : ℕ) (moves : 0 < n) (s : ℕ → ℕ) :
    let pos := fun i => s (i + 1) - s i; let neg := fun i => s i - s (i + 1)
    let P := ∑ i ∈ range n, pos i
    let ok := s 0=k + A ∧ s n=k + B ∧ P ≤ B
    ((∃ d u, Fits n k A B s d u) ↔ ok) ∧
      (∀ d u, Fits n k A B s d u ↔ ok ∧ ∃ h : ℕ → ℕ, (∑ i ∈ range n, h i)=B - P ∧
        ∀ i < n, d i=neg i + h i ∧ u i=pos i + h i) ∧
      (∀ h : ℕ → ℕ, ok → (∑ i ∈ range n, h i)=B - P →
        Fits n k A B s (fun i => neg i + h i) (fun i => pos i + h i)) ∧
      ∀ i d u h : ℕ, d=neg i + h → u=pos i + h → min d u=h := by
  intro pos neg P ok
  let M := ∑ i ∈ range n, neg i
  have telescope t : s t + (∑ i ∈ range t, neg i)=s 0+∑ i ∈ range t, pos i := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, sum_range_succ]; dsimp [neg, pos] at *; omega
  have full : s n + M=s 0 + P := telescope n
  have law (d u : ℕ → ℕ) : Fits n k A B s d u ↔ ok ∧ ∃ h : ℕ → ℕ, (∑ i ∈ range n, h i)=B - P ∧
      ∀ i < n, d i=neg i + h i ∧ u i=pos i + h i := by
    constructor
    · rintro ⟨base, down, up, net⟩; let h := fun i => min (d i) (u i)
      have step i (lt : i < n) : d i=neg i + h i ∧ u i=pos i + h i := by
        have z := net i lt; dsimp [pos, neg, h]; omega
      have e := sum_congr (s₁ := range n) rfl (fun i hi => (step i (mem_range.mp hi)).1)
      have f := sum_congr (s₁ := range n) rfl (fun i hi => (step i (mem_range.mp hi)).2)
      rw [sum_add_distrib, down] at e; rw [sum_add_distrib, up] at f
      change A=M + _ at e; change B=P + _ at f
      exact ⟨⟨base, by omega, by omega⟩, h, by omega, step⟩
    · rintro ⟨⟨base, last, pl⟩, h, total, step⟩
      have e := sum_congr (s₁ := range n) rfl (fun i hi => (step i (mem_range.mp hi)).1)
      have f := sum_congr (s₁ := range n) rfl (fun i hi => (step i (mem_range.mp hi)).2)
      rw [sum_add_distrib, total] at e f
      change (∑ i ∈ range n, d i)=M + (B - P) at e
      change (∑ i ∈ range n, u i)=P + (B - P) at f
      refine ⟨base, e.trans (by omega), f.trans (by omega), ?_⟩
      intro i hi; obtain ⟨a, b⟩ := step i hi
      dsimp [neg, pos] at a b; omega
  have construct h (yes : ok) (mass : (∑ i ∈ range n, h i)=B - P) :=
    (law (fun i => neg i + h i) (fun i => pos i + h i)).2 ⟨yes, h, mass, fun _ _ => ⟨rfl, rfl⟩⟩
  refine ⟨⟨?_, ?_⟩, law, construct, ?_⟩
  · rintro ⟨d, u, yes⟩; exact ((law d u).1 yes).1
  · intro yes; let h := fun i : ℕ => if i=0 then B - P else 0
    have total : (∑ i ∈ range n, h i)=B - P := by dsimp [h]; simp [moves]
    exact ⟨_, _, construct h yes total⟩
  · intro i d u h de ue; dsimp [neg, pos] at de ue; omega

end MathlibExt.GameTheory.BundleSwitchInventory
