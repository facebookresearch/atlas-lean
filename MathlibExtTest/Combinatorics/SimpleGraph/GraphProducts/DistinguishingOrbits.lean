/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.GraphProducts.DistinguishingOrbits
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

open SimpleGraph

-- Four disjoint triangles: one orbit at the minimum palette, 210 with one
-- more color. The complete four-partite complement has the same answers.
example : let U := (⊥ : SimpleGraph (Fin 4)).lexProduct (⊤ : SimpleGraph (Fin 3))
    let B := (⊤ : SimpleGraph (Fin 4)).lexProduct (⊥ : SimpleGraph (Fin 3))
    U.distinguishingNumber = 4 ∧ B.distinguishingNumber = 4 ∧
    Nat.card (U.DistinguishingOrbits (Fin 4)) = 1 ∧
    Nat.card (B.DistinguishingOrbits (Fin 5)) = 210 := by
  intro U B
  have h3 := equal_parts_distinguishing (Fin 4) (Fin 3) 3
  have h4 := equal_parts_distinguishing (Fin 4) (Fin 3) 4
  have h5 := equal_parts_distinguishing (Fin 4) (Fin 3) 5
  simp only [Nat.card_fin] at h3 h4 h5
  have lowerU : ¬U.distinguishingNumber ≤ 3 := mt h3.1.1.mp (by decide +kernel)
  have lowerB : ¬B.distinguishingNumber ≤ 3 := mt h3.2.1.mp (by decide +kernel)
  have upperU : U.distinguishingNumber ≤ 4 := h4.1.1.mpr (by decide +kernel)
  have upperB : B.distinguishingNumber ≤ 4 := h4.2.1.mpr (by decide +kernel)
  exact ⟨by omega, by omega, h4.1.2.trans (by decide +kernel), h5.2.2.trans (by decide +kernel)⟩

private def fiveAut (e : Equiv.Perm (Fin 3)) :
    (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)) := Iso.completeGraph e

-- Labeled assignments are not orbits: three vertices choosing five different
-- palette labels in order gives 60, but permutation of vertices leaves only ten orbits.
example : Nat.card {c : Fin 3 → Fin 5 // (⊤ : SimpleGraph (Fin 3)).IsDistinguishing c} = 60 := by
  let eq : Equiv.Perm (Fin 3) ≃ ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) :=
    ⟨fiveAut, (·.toEquiv), fun _ => rfl, fun _ => RelIso.ext (fun _ => rfl)⟩
  rw [card_distinguishing_eq, (distinguishing_uniform_graph (Fin 3) 5 ⊤ (.inl rfl)).2.1,
    ← Nat.card_congr eq, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)), Fintype.card_perm,
    Fintype.card_fin, Nat.card_fin]; decide +kernel

-- Alikhani–Soltani, arXiv:1606.08184v1, p. 2, use K₂[K₂] as a non-natural product.
-- Without naturality the scalar condition is not sufficient: K₂[K₂] = K₄.
-- Its two rows can each be injective and inequivalent while sharing a color.
private lemma all_four : (⊤ : SimpleGraph (Fin 2)).lexProduct (⊤ : SimpleGraph (Fin 2)) = ⊤ := by
  ext p q; rcases p with ⟨x, y⟩; rcases q with ⟨z, w⟩
  by_cases a : x = z <;> by_cases b : y = w <;> simp [lexProduct, a, b, ne_comm]

example : let K := (⊤ : SimpleGraph (Fin 2))
    ¬ K.HasNaturalLexAut K ∧ K.distinguishingNumber ≤ Nat.card (K.DistinguishingOrbits (Fin 3)) ∧
    ¬ (K.lexProduct K).distinguishingNumber ≤ 3 := by
  intro K
  have outer := distinguishing_uniform_graph (Fin 2) 3 K (.inl rfl)
  have bad : ¬ (K.lexProduct K).distinguishingNumber ≤ 3 := by
    rw [show K.lexProduct K = ⊤ from all_four, (distinguishing_uniform_graph _ 3 ⊤ (.inl rfl)).1]
    rw [Nat.card_prod, Nat.card_fin]; decide +kernel
  have enough : K.distinguishingNumber ≤ Nat.card (K.DistinguishingOrbits (Fin 3)) := by
    rw [outer.1, outer.2.1, Nat.card_fin]; decide +kernel
  exact ⟨fun h => bad ((distinguishingNumber_lexProduct_le_iff K K h 3).mpr enough), enough, bad⟩

private def pattern (p : Fin 3 × Fin 2) : Fin 3 := if p.2 = 0 then 0 else if p.1 = 2 then 2 else 1

-- The middle and one end of P₃ get the same two-color pattern. This is fine:
-- the base cannot swap these two vertices just because their patterns agree.
example : ((pathGraph 3).lexProduct (⊤ : SimpleGraph (Fin 2))).IsDistinguishing pattern := by
  have sep : Function.Injective (pathGraph 3)ᶜ.neighborSet := by
    intro x y eq
    have hx : ∀ z, (pathGraph 3)ᶜ.Adj x z ↔ (pathGraph 3)ᶜ.Adj y z := Set.ext_iff.mp eq
    exact (by decide +kernel : ∀ x y : Fin 3,
      (∀ z, (pathGraph 3)ᶜ.Adj x z ↔ (pathGraph 3)ᶜ.Adj y z) → x = y) x y hx
  have nat := (hasNaturalLexAut_iff (pathGraph 3) (⊤ : SimpleGraph (Fin 2))).mpr
    ⟨fun h => (h fun _ _ => reachable_top).elim, fun _ => sep⟩
  apply (isDistinguishing_lexProduct_iff _ _ nat _).mpr
  have inj : ∀ x : Fin 3, Function.Injective (fun y : Fin 2 => pattern (x, y)) := by decide +kernel
  refine ⟨fun x => ((distinguishing_uniform_graph (Fin 2) 3 ⊤ (.inl rfl)).2.2 _).mpr (inj x), ?_⟩
  intro e he
  obtain ⟨b, pres⟩ := Quotient.exact (he 2).symm
  have two : e 2 = 2 := by
    have h : pattern (e 2, b 1) = 2 := pres 1
    exact (by decide +kernel : ∀ i : Fin 3, ∀ j : Fin 2, pattern (i, j) = 2 → i = 2) _ _ h
  have one : e 1 = 1 := by
    have edge := e.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 2); rw [two] at edge
    exact (by decide +kernel : ∀ i : Fin 3, (pathGraph 3).Adj i 2 → i = 1) _ edge
  intro i; fin_cases i
  · have a : e 0 ≠ 1 := one ▸ e.injective.ne (by decide : (0 : Fin 3) ≠ 1)
    have b : e 0 ≠ 2 := two ▸ e.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    exact (by decide : ∀ i : Fin 3, i ≠ 1 → i ≠ 2 → i = 0) _ a b
  · exact one
  · exact two

-- The number of components matters even when the connected inner graph is a
-- singleton. The empty disjoint union has one empty labeling and needs no colors.
example : let U := (⊥ : SimpleGraph (Fin 0)).lexProduct (⊤ : SimpleGraph Unit)
    U.distinguishingNumber = 0 ∧ Nat.card (U.DistinguishingOrbits (Fin 0)) = 1 := by
  intro U
  have h := connected_copies_distinguishing (⊤ : SimpleGraph Unit) (Fin 0)
    (by constructor; exact fun _ _ => reachable_top) 0
  exact ⟨Nat.eq_zero_of_le_zero (h.1.mpr (by simp)), by simpa using h.2⟩

-- Test each obstruction separately. Two copies of an edgeless pair admit a
-- one-vertex exchange; the complementary complete graph has the dual obstruction.
example : ¬ (⊥ : SimpleGraph (Fin 2)).HasNaturalLexAut (⊥ : SimpleGraph (Fin 2)) ∧
    ¬ (⊤ : SimpleGraph (Fin 2)).HasNaturalLexAut (⊤ : SimpleGraph (Fin 2)) := by
  have notConn : ¬ (⊥ : SimpleGraph (Fin 2)).Preconnected := fun hc =>
    (by decide : (0 : Fin 2) ≠ 1) (reachable_bot.mp (hc 0 1))
  have twins : ¬Function.Injective (⊥ : SimpleGraph (Fin 2)).neighborSet := fun inj =>
    (by decide : (0 : Fin 2) ≠ 1) (inj (by simp))
  exact ⟨fun h => twins (((hasNaturalLexAut_iff _ _).mp h).1 notConn),fun h => by
    have dual := ((hasNaturalLexAut_iff _ _).mp h).2; simp only [compl_top] at dual
    exact twins (dual notConn)⟩

-- The raw four-triangle orbit at its optimal palette has 4! * (3!)^4 labelings.
example : let U := (⊥ : SimpleGraph (Fin 4)).lexProduct (⊤ : SimpleGraph (Fin 3))
    Nat.card {c : Fin 4 × Fin 3 → Fin 4 // U.IsDistinguishing c} = 31104 := by
  intro U
  let emptyPerm : Equiv.Perm (Fin 4) ≃ ((⊥ : SimpleGraph (Fin 4)) ≃g (⊥ : SimpleGraph (Fin 4))) :=
    ⟨fun e => ⟨e, Iff.rfl⟩, (·.toEquiv), fun _ => rfl, fun _ => RelIso.ext (fun _ => rfl)⟩
  let fullPerm : Equiv.Perm (Fin 3) ≃ ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) :=
    ⟨fiveAut, (·.toEquiv), fun _ => rfl, fun _ => RelIso.ext (fun _ => rfl)⟩
  have nat : (⊥ : SimpleGraph (Fin 4)).HasNaturalLexAut (⊤ : SimpleGraph (Fin 3)) := by
    apply (hasNaturalLexAut_iff _ _).mpr; refine ⟨fun hn => (hn fun _ _ => reachable_top).elim, ?_⟩
    intro _; simp only [compl_bot]; intro a b eq; by_contra ne
    have mem := (Set.ext_iff.mp eq b).mp ne
    exact (show ¬(⊤ : SimpleGraph (Fin 4)).Adj b b by simp) mem
  rw [card_distinguishing_eq, (equal_parts_distinguishing (Fin 4) (Fin 3) 4).1.2,
    card_aut_lexProduct _ _ nat, ← Nat.card_congr emptyPerm, ← Nat.card_congr fullPerm]
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide +kernel

-- Cyclic labels 0, 0, 1, 2 distinguish C₄ even though a rotation takes one 0 to the other.
example : let c (i : Fin 4) := i.val - 1
    (cycleGraph 4).IsDistinguishing c ∧
      ∃ g : cycleGraph 4 ≃g cycleGraph 4, g 0 = 1 ∧ c (g 0) = c 0 := by
  intro c
  constructor
  · intro e keep i
    have h₂ := (by decide +kernel : ∀ j : Fin 4, j.val - 1 = 1 → j = 2) (e 2) (keep 2)
    have edge := e.map_adj_iff (v := i) (w := 2)
    rw [h₂] at edge
    exact (by decide +kernel : ∀ a b : Fin 4, a.val - 1 = b.val - 1 →
      ((cycleGraph 4).Adj a 2 ↔ (cycleGraph 4).Adj b 2) → a = b) _ _ (keep i) edge
  · let rot : cycleGraph 4 ≃g cycleGraph 4 :=
      ⟨Equiv.addRight (1 : Fin 4), by decide +kernel⟩
    exact ⟨rot, rfl, rfl⟩
