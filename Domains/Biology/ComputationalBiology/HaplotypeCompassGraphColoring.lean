/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorEnergy
public import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import Mathlib.Tactic.FinCases

/-! # Colorings and selector phasings

Three selectors encode one of three colors relative to the reference SNP. Valid loops
are ignored exactly as in the canonical simple graph, while endpoint bounds are retained.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

open Cslib.Complexity.Karp

private def phasingOfColor (c : ℕ → Fin 3) (k : ℕ) : Bool :=
  if k = 0 then false else decide ((c ((k - 1) / 3)).val = (k - 1) % 3)

private theorem phasingOfColor_zero (c : ℕ → Fin 3) : phasingOfColor c 0 = false := rfl

private theorem phasingOfColor_site (c : ℕ → Fin 3) (v i : ℕ) (hi : i < 3) :
    phasingOfColor c (site v i) = decide ((c v).val = i) := by
  have hn : site v i ≠ 0 := by unfold site; omega
  have hd : (site v i - 1) / 3 = v := by unfold site; omega
  have hm : (site v i - 1) % 3 = i := by unfold site; omega
  simp only [phasingOfColor, ite_eq_right hn, hd, hm]

private theorem selected_phasingOfColor (c : ℕ → Fin 3) (v i : ℕ) (hi : i < 3) :
    IsSelected (phasingOfColor c) v i ↔ (c v).val = i := by
  rw [IsSelected, phasingOfColor_site c v i hi, phasingOfColor_zero]
  simp

private theorem oneHot_phasingOfColor (c : ℕ → Fin 3) (v : ℕ) :
    IsOneHot (phasingOfColor c) v := by
  rw [IsOneHot, selected_phasingOfColor c v 0 (by decide),
    selected_phasingOfColor c v 1 (by decide), selected_phasingOfColor c v 2 (by decide)]
  have hi := (c v).isLt
  omega

private theorem different_phasingOfColor (c : ℕ → Fin 3) (u v : ℕ) (hc : c u ≠ c v) :
    HasDifferentSelectedColors (phasingOfColor c) u v := by
  rw [HasDifferentSelectedColors, selected_phasingOfColor c u 0 (by decide),
    selected_phasingOfColor c u 1 (by decide), selected_phasingOfColor c u 2 (by decide),
    selected_phasingOfColor c v 0 (by decide), selected_phasingOfColor c v 1 (by decide),
    selected_phasingOfColor c v 2 (by decide)]
  exact ⟨fun h => hc (Fin.ext (h.1.trans h.2.symm)),
    fun h => hc (Fin.ext (h.1.trans h.2.symm)),
    fun h => hc (Fin.ext (h.1.trans h.2.symm))⟩

private def colorOfPhasing (h : ℕ → Bool) (v : ℕ) : Fin 3 :=
  if h (site v 0) == h 0 then
    (if h (site v 1) == h 0 then 2 else 1) else 0

private theorem colorOfPhasing_eq_iff (h : ℕ → Bool) (v : ℕ) (hv : IsOneHot h v)
    (c : Fin 3) : colorOfPhasing h v = c ↔ IsSelected h v c.val := by
  fin_cases c <;>
    cases hr : h 0 <;> cases h0 : h (site v 0) <;>
    cases h1 : h (site v 1) <;> cases h2 : h (site v 2) <;>
    simp_all [colorOfPhasing, IsOneHot, IsSelected]

private theorem different_selected_all (h : ℕ → Bool) (u v : ℕ)
    (hd : HasDifferentSelectedColors h u v) :
    ∀ c : Fin 3, ¬ (IsSelected h u c.val ∧ IsSelected h v c.val) := by
  intro c
  fin_cases c
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2

private theorem edgeGraph_nonloops (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeGraph n (nonloops es) = edgeGraph n es := by
  ext u v
  rw [edgeGraph, edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (List.mem_filter.mp h).1⟩
    · exact ⟨hne, Or.inr (List.mem_filter.mp h).1⟩
  · rintro ⟨hne, h | h⟩
    · have hn : u.val ≠ v.val := fun h => hne (Fin.ext h)
      exact ⟨hne, Or.inl (List.mem_filter.mpr ⟨h, by simpa using hn⟩)⟩
    · have hn : v.val ≠ u.val := fun h => hne (Fin.ext h.symm)
      exact ⟨hne, Or.inr (List.mem_filter.mpr ⟨h, by simpa using hn⟩)⟩

-- The selector constraints characterize the actual canonical graph's 3-colorability.
theorem exists_oneHot_iff_colorable (n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ h : ℕ → Bool, (∀ v < n, IsOneHot h v) ∧
      ∀ e ∈ nonloops es, HasDifferentSelectedColors h e.1 e.2) ↔
        (edgeGraph n es).Colorable 3 := by
  have hb : ∀ e ∈ nonloops es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨he, hne⟩ := List.mem_filter.mp he
    exact ⟨(hes e he).1, (hes e he).2, by simpa using hne⟩
  rw [← edgeGraph_nonloops n es, colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨h, hv, he⟩
    refine ⟨colorOfPhasing h, ?_⟩
    intro e hee hEq
    have hu := hv e.1 (hb e hee).1
    have hw := hv e.2 (hb e hee).2.1
    have hsU := (colorOfPhasing_eq_iff h e.1 hu (colorOfPhasing h e.1)).mp rfl
    have hsV := (colorOfPhasing_eq_iff h e.2 hw (colorOfPhasing h e.1)).mp hEq.symm
    exact different_selected_all h e.1 e.2 (he e hee) _ ⟨hsU, hsV⟩
  · rintro ⟨c, hc⟩
    exact ⟨phasingOfColor c, fun v _ => oneHot_phasingOfColor c v,
      fun e he => different_phasingOfColor c e.1 e.2 (hc e he)⟩

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
