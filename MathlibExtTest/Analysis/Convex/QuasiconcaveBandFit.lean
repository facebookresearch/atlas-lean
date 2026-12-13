/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.QuasiconcaveBandFit
import Mathlib.Analysis.Convex.Segment
import Mathlib.Order.Bounds.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Monotone functions on a bounded interval and quasiconcave band obstructions -/

open Set

namespace QuasiconcaveBandFitTest

-- Jiří Lebl, Basic Analysis I, v6.3, §3.6, Exercise 3.6.1, p. 153, https://www.jirka.org/ra/.
-- The lower bound comes from the left endpoint in the increasing case and the right
-- endpoint in the decreasing case; the roles reverse for the upper bound.
example (f : Set.Icc (0 : ℝ) 1 → ℝ) (h : Monotone f ∨ Antitone f) :
    BddBelow (range f) ∧ BddAbove (range f) := by
  rw [← image_univ]
  rcases h with hi | hd
  · exact ⟨hi.map_bddBelow (OrderBot.bddBelow _), hi.map_bddAbove (OrderTop.bddAbove _)⟩
  · exact ⟨hd.map_bddAbove (OrderTop.bddAbove _), hd.map_bddBelow (OrderBot.bddBelow _)⟩

open QuasiconcaveFit

noncomputable section

private lemma middle {s : Set ℝ} {a : ℝ} (ha : 0 ≤ a) (hl : -a ∈ s) (hr : a ∈ s) :
    (0 : ℝ) ∈ convexHull ℝ s := by
  apply convexHull_mono (show {-a,a} ⊆ s by
    intro z hz; rcases hz with h | h
    · exact h ▸ hl
    · exact (mem_singleton_iff.mp h) ▸ hr)
  rw [convexHull_pair, segment_eq_Icc (by linarith)]; exact ⟨by linarith,ha⟩

private def notch (x : ℝ) : ℝ := if x = 0 then 0 else 1

private lemma spike (c L H : ℝ) (h : L ≤ H) :
    QuasiconcaveOn ℝ univ (fun z : ℝ ↦ if z = c then H else L) := by
  apply convex_univ.quasiconcaveOn_of_convex_ge; intro r
  by_cases hr : r ≤ L
  · convert (convex_univ : Convex ℝ (univ : Set ℝ)) using 1
    ext z; by_cases hz : z = c <;> simp [hz,hr,hr.trans h]
  · by_cases hh : r ≤ H
    · convert (convex_singleton c : Convex ℝ {c}) using 1
      ext z; by_cases hz : z = c <;> simp [hz,hr,hh]
    · convert (convex_empty : Convex ℝ (∅ : Set ℝ)) using 1
      ext z; by_cases hz : z = c <;> simp [hz,hr,hh]

-- Any two samples can be fit exactly; a third sample may obstruct the fit in dimension one.
example (a b : ℝ) : ∃ f : ℝ → ℝ, QuasiconcaveOn ℝ univ f ∧ f a = notch a ∧ f b = notch b := by
  rcases le_total (notch a) (notch b) with h | h
  · refine ⟨_, spike b _ _ h, ?_, by simp⟩; by_cases he : a = b <;> simp [he]
  · refine ⟨_, spike a _ _ h, by simp, ?_⟩; by_cases he : b = a <;> simp [he]

example : ¬ ∃ f : ℝ → ℝ, QuasiconcaveOn ℝ univ f ∧ notch ≤ f ∧ f ≤ notch := by
  intro h; have H := (exists_between_iff_level_hulls notch notch).mp h 1
  have bad := H (middle (a := 1) zero_le_one (by norm_num [notch]) (by norm_num [notch]))
  change 1 ≤ notch 0 at bad; norm_num [notch] at bad

-- The small-sample theorem finds a certificate on at most three points for any failed fit on ℝ.
example (l u : ℝ → ℝ) (h : ¬ ∃ f, QuasiconcaveOn ℝ univ f ∧ l ≤ f ∧ f ≤ u) :
    ∃ s : Finset ℝ, s.card ≤ 3 ∧ ¬ ∃ f, QuasiconcaveOn ℝ univ f ∧
      ∀ z ∈ s, f z ∈ Icc (l z) (u z) := by
  have H := mt (exists_between_iff_small_samples l u).mpr h
  simpa only [Module.finrank_self, not_forall, Classical.not_imp, exists_prop,
    Nat.reduceAdd] using H

-- A valley with near-unit heights on both sides of zero: the least error is attained
-- even though no level deficit attains its supremum of one.
private def valley (x : ℝ) := if |x| < 1 then |x| else 0
private lemma valley_bounds (x : ℝ) : 0 ≤ valley x ∧ valley x < 1 := by
  dsimp [valley]; split_ifs with h
  · exact ⟨abs_nonneg _,h⟩
  · exact ⟨le_rfl,zero_lt_one⟩

example : let D := {d : ℝ | ∃ (t x : ℝ), x ∈ convexHull ℝ {z | t ≤ valley z} ∧ d = t-valley x}
    (∀ d ∈ D, d < 1) ∧ IsLeast {r : ℝ | 0 ≤ r ∧ ∃ f : ℝ → ℝ, QuasiconcaveOn ℝ univ f ∧
      ∀ x, |f x - valley x| ≤ r} (1/2) := by
  intro D
  have hu (d : ℝ) : d ∈ D → d < 1 := by
    rintro ⟨t,x,hx,rfl⟩; have ht : t < 1 := by
      by_contra! h
      have he : {z | t ≤ valley z} = ∅ := by
        ext z; simp only [mem_ofPred_eq,notMem_empty,iff_false]; linarith [(valley_bounds z).2]
      rw [he,convexHull_empty] at hx; exact hx.elim
    linarith only [ht,(valley_bounds x).1]
  have hd : BddAbove D := ⟨1,fun d h ↦ (hu d h).le⟩
  have hm (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) : t ∈ D := by
    refine ⟨t,0,middle ht ?_ ?_,by norm_num [valley]⟩ <;>
      simp [valley,abs_of_nonneg ht,ht']
  have hs : sSup D = 1 := by
    apply le_antisymm (csSup_le ⟨0,hm 0 le_rfl zero_lt_one⟩ (fun d h ↦ (hu d h).le))
    by_contra! h
    have h0 := le_csSup hd (hm 0 le_rfl zero_lt_one)
    have H := le_csSup hd (hm ((sSup D + 1)/2) (by linarith) (by linarith)); linarith
  refine ⟨hu,?_⟩; rw [← hs]; exact isLeast_quasiconcave_uniform_error valley hd

-- The reverse hull criterion also covers exact fits with unbounded upper and lower values.
example : ∃ f : ℝ → ℝ, QuasiconcaveOn ℝ univ f ∧ id ≤ f ∧ f ≤ id := by
  apply (exists_between_iff_level_hulls id id).mpr
  intro t; exact convexHull_min (Subset.rfl) (convex_Ici t)

-- Convexifying the upper level of the notch fills its one missing point. The resulting
-- constant is the least majorant, not just a feasible choice of upper bounds.
example : IsLeast {f : ℝ → ℝ | QuasiconcaveOn ℝ univ f ∧ notch ≤ f} (fun _ ↦ 1) := by
  let U (x : ℝ) := sSup {t : ℝ | x ∈ convexHull ℝ {z | t ≤ notch z}}
  have h1 : notch ≤ fun _ ↦ 1 := by intro x; dsimp [notch]; split_ifs <;> norm_num
  have hc : QuasiconcaveOn ℝ univ (fun _ : ℝ ↦ (1:ℝ)) :=
    (concaveOn_const 1 convex_univ).quasiconcaveOn
  have hfit := (exists_between_iff_level_hulls notch (fun _ ↦ 1)).mp ⟨_,hc,h1,le_rfl⟩
  have H := isLeast_quasiconcave_majorant notch (fun x ↦ ⟨1,fun t ht ↦ hfit t ht⟩)
  change IsLeast _ U at H
  have hu := (exists_between_iff_level_hulls notch U).mp ⟨U,H.1.1,H.1.2,le_rfl⟩
  have he : U = fun _ ↦ 1 := by
    apply le_antisymm (H.2 ⟨hc,h1⟩); intro z; by_cases hz : z = 0
    · subst z; exact hu 1 (middle (a := 1) zero_le_one (by norm_num [notch]) (by norm_num [notch]))
    · simpa [notch,hz] using H.1.2 z
  exact he ▸ H

end

end QuasiconcaveBandFitTest
