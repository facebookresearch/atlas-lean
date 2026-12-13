/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Threshold cuts for convex suffix-rank label repair -/

@[expose] public section
namespace LetterRepair
open Finset

/-- **Repair a bounded residual alphabet by independent suffix cuts at all letter levels.**
Work in suffix-rank order after subtracting the mandatory rises from each label.
The residual letters must be nondecreasing. Encode the level-$t$ upper set by the
number of positions before its cut; legal encodings have nondecreasing cuts.
An increment at one position has a nondecreasing price with level, but prices can
be negative and differ between positions. Separately minimizing every level cost
is attainable. The smallest and largest optimal cuts at each level are themselves
legal and give the two extremal repairs. Every optimal encoding chooses a minimum
at every level, so coincident extrema certify a fixed cut in all best repairs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
indexed suffixes. The convex editing and extremal cuts are local. Proved here. -/
theorem cuts (n h : Nat) (price : Fin h → Fin n → ℤ)
    (convex : ∀ i, Monotone (fun t => price t i)) :
    let fee := fun t (c : Fin (n+1)) => ∑ i : Fin n,if c.val ≤ i.val then price t i else 0
    let best := fun t c => ∀ d,fee t c≤fee t d
    let cost := fun f : Fin h → Fin (n+1) => ∑ t,fee t (f t)
    ∃ lo hi : Fin h → Fin (n+1),Monotone lo ∧ Monotone hi ∧
      (∀ t,best t (lo t) ∧ best t (hi t) ∧ ∀ c,best t c → lo t≤c ∧ c≤hi t) ∧
      (∀ f,Monotone f → ((∀ g,Monotone g → cost f≤cost g) ↔ ∀ t,best t (f t))) ∧
      (∀ t,(∀ f,Monotone f → (∀ g,Monotone g → cost f≤cost g) → f t=lo t) ↔ hi t=lo t) := by
  classical
  intro fee best cost
  let S := fun t => univ.filter (best t)
  have ex t : (S t).Nonempty := by
    obtain ⟨c,_,m⟩ := exists_min_image univ (fee t) univ_nonempty
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,fun d => m d (mem_univ _)⟩⟩
  let lo := fun t => (S t).min' (ex t); let hi := fun t => (S t).max' (ex t)
  have least t : best t (lo t) := (mem_filter.mp (min'_mem _ _)).2
  have most t : best t (hi t) := (mem_filter.mp (max'_mem _ _)).2
  have ext t c (b : best t c) : lo t≤c ∧ c≤hi t :=
    ⟨min'_le _ _ (mem_filter.mpr ⟨mem_univ _,b⟩),le_max' _ _ (mem_filter.mpr ⟨mem_univ _,b⟩)⟩
  have uncross {t u : Fin h} (tu : t≤u) {a b : Fin (n+1)} (ab : a≤b) :
      fee t a-fee t b≤fee u a-fee u b := by
    dsimp only [fee]; rw [←sum_sub_distrib,←sum_sub_distrib]; apply sum_le_sum; intro i _
    by_cases bi : b.val ≤ i.val
    · have ai : a.val ≤ i.val := le_trans ab bi; simp [ai,bi]
    · by_cases ai : a.val ≤ i.val <;> simp [ai,bi,convex i tu]
  have cross {t u : Fin h} (tu : t≤u) {a b} (ab : a≤b) (tb : best t b) (ua : best u a) :
      best t a ∧ best u b := by
    have e := uncross tu ab; have x := tb a; have y := ua b
    exact ⟨fun c => le_trans (by omega) (tb c),fun c => le_trans (by omega) (ua c)⟩
  have lm : Monotone lo := by
    intro t u tu; by_contra! inv; have e := (cross tu inv.le (least t) (least u)).1
    exact inv.not_ge (ext t _ e).1
  have hm : Monotone hi := by
    intro t u tu; by_contra! inv; have e := (cross tu inv.le (most t) (most u)).2
    exact inv.not_ge (ext u _ e).2
  have optimal f (mono : Monotone f) : (∀ g,Monotone g → cost f≤cost g) ↔ ∀ t,best t (f t) := by
    constructor
    · intro opt t c; have all u := least u (f u); by_contra! bad
      have strict : fee t (lo t)<fee t (f t) := lt_of_le_of_lt (least t c) bad
      exact (not_lt_of_ge (opt lo lm)) (sum_lt_sum (fun u _ => all u) ⟨t,mem_univ _,strict⟩)
    · exact fun b g _ => sum_le_sum (fun t _ => b t (g t))
  refine ⟨lo,hi,lm,hm,fun t => ⟨least t,most t,ext t⟩,optimal,?_⟩; intro t; constructor
  · intro all; exact all hi hm ((optimal _ hm).2 most)
  · intro eq f m opt; have both := ext t _ ((optimal _ m).1 opt t); rw [eq] at both
    exact le_antisymm both.2 both.1

end LetterRepair
