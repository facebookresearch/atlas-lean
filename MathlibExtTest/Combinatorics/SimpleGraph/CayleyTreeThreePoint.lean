/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CayleyTreeThreePoint
import Mathlib.Tactic.NormNum

/-! # Five-vertex three-point census -/

noncomputable section
open Finset
open MathlibExt.Combinatorics.CayleyTreeThreePoint
namespace MathlibExtTest.CayleyTreeThreePoint

private abbrev G := SimpleGraph (Fin 5)
private def marks : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
private def count (P : G → Prop) := Nat.card {g : G // g.IsTree ∧ P g}
private lemma five (P : G → Prop) : (count P : ℝ) = probability P * 125 :=
  (event_count (by decide) P).trans (by norm_num)
private lemma spans (l : ℕ) (lo : 2 ≤ l) (hi : l < 5) :
    ((count fun g ↦ span marks g = l) : ℝ) = ((l - 1 : ℝ) * (l + 4) / 2) *
      (((5 - 3).descFactorial (l - 2) : ℝ) * (l + 1) / 5 ^ l) * 125 := by
  rw [five, span_probability marks (by decide) lo hi]; norm_num

example : (count fun g ↦ span marks g = 2) = 45 ∧
    (count fun g ↦ span marks g = 3) = 56 ∧ (count fun g ↦ span marks g = 4) = 24 := by
  have a := spans 2 (by decide) (by decide)
  have b := spans 3 (by decide) (by decide)
  have c := spans 4 (by decide) (by decide)
  norm_num [Nat.descFactorial] at a b c
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩

private lemma atom (a b c : ℕ) (hab : 0 < a + b) (hac : 0 < a + c) (hbc : 0 < b + c)
    (h : a + b + c < 5) : (count (hasArms marks a b c) : ℝ) =
    ((2 : ℕ).descFactorial (a + b + c - 2) : ℝ) * ((a + b + c + 1 : ℕ) : ℝ) /
      5 ^ (a + b + c) * 125 := by
  rw [five, three_point marks (by decide) hab hac hbc h]; norm_num

example : count (hasArms marks 0 1 1) = 15 ∧ count (hasArms marks 0 2 1) = 8 ∧
    count (hasArms marks 1 1 1) = 8 ∧ count (hasArms marks 1 2 1) = 2 := by
  have a := atom 0 1 1 (by decide) (by decide) (by decide) (by decide)
  have b := atom 0 2 1 (by decide) (by decide) (by decide) (by decide)
  have c := atom 1 1 1 (by decide) (by decide) (by decide) (by decide)
  have d := atom 1 2 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [Nat.descFactorial] at a b c d
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d⟩

example : probability (fun g ↦ 3 ≤ span marks g) = 16 / 25 ∧
    probability (fun g ↦ 5 ≤ span marks g) = 0 := by
  constructor
  · rw [span_tail marks (by decide) (by decide) (by decide)]; norm_num [Nat.descFactorial]
  · rw [span_tail marks (by decide) (by decide) (by decide)]; norm_num [Nat.descFactorial]

example : probability (fun g ↦ hasArms marks 0 2 1 g ∧ span marks g = 3) /
    probability (fun g ↦ span marks g = 3) = 1 / 7 := by
  rw [conditional_arms marks (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]; norm_num

-- The four interior shapes fit on five vertices. All other admissible shapes have a zero arm.
private def arms (i : Fin 4) : ℕ × ℕ × ℕ := ![(1,1,1), (2,1,1), (1,2,1), (1,1,2)] i
private def inner (g : G) := ∃ a b c : ℕ, hasArms marks (a+1) (b+1) (c+1) g
private lemma inner_iff (g : G) (tree : g.IsTree) : inner g ↔
    ∃ i : Fin 4, hasArms marks (arms i).1 (arms i).2.1 (arms i).2.2 g := by
  constructor
  · rintro ⟨a,b,c,h⟩
    obtain ⟨⟨x,y,z⟩,⟨_,_,_,len,d,e,f⟩,_⟩ := arm_support marks (by decide) g tree
    obtain ⟨p,q,r⟩ := h
    dsimp only at len d e f
    have small : a+b+c ≤ 1 := by omega
    have ha : a ≤ 1 := by omega
    have hb : b ≤ 1 := by omega
    have hc : c ≤ 1 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | omega | exact ⟨0,p,q,r⟩ | exact ⟨1,p,q,r⟩ | exact ⟨2,p,q,r⟩ | exact ⟨3,p,q,r⟩
  · rintro ⟨i,h⟩; fin_cases i <;>
      first | exact ⟨0,0,0,h⟩ | exact ⟨1,0,0,h⟩ | exact ⟨0,1,0,h⟩ | exact ⟨0,0,1,h⟩

open scoped Classical in
private lemma count_filter (Q : G → Prop) :
    count Q = ((univ.filter SimpleGraph.IsTree).filter Q).card := by
  classical
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg Finset.card; apply Finset.ext; intro g
  simp only [mem_filter, mem_univ, true_and]

private lemma inside_count : count inner = 14 := by
  classical
  let P (i : Fin 4) (g : G) := hasArms marks (arms i).1 (arms i).2.1 (arms i).2.2 g
  let X := (univ : Finset G).filter SimpleGraph.IsTree
  have unique (g : G) (i j : Fin 4) (p : P i g) (q : P j g) : i = j := by
    fin_cases i <;> fin_cases j <;> obtain ⟨a,b,c⟩ := p <;> obtain ⟨d,e,f⟩ := q <;>
      simp [arms] at * <;> omega
  have eq : X.filter inner = univ.biUnion (fun i ↦ X.filter (P i)) := by
    ext g; simp only [mem_filter, mem_biUnion, mem_univ, true_and]; by_cases h : g ∈ X
    · simp [h, inner_iff g (mem_filter.mp h).2, P]
    · simp [h]
  have dis : ∀ i ∈ (univ : Finset (Fin 4)), ∀ j ∈ univ, i ≠ j →
      Disjoint (X.filter (P i)) (X.filter (P j)) := by
    intro i _ j _ ne; exact disjoint_left.mpr fun {g} hg hj ↦
      ne (unique _ _ _ (mem_filter.mp hg).2 (mem_filter.mp hj).2)
  have card (Q : G → Prop) : count Q = (X.filter Q).card := count_filter Q
  rw [card, eq, card_biUnion (fun _ hi _ hj ne ↦ dis _ hi _ hj ne)]
  simp_rw [← card]; rw [Fin.sum_univ_four]
  have a := atom 1 1 1 (by decide) (by decide) (by decide) (by decide)
  have b := atom 2 1 1 (by decide) (by decide) (by decide) (by decide)
  have c := atom 1 2 1 (by decide) (by decide) (by decide) (by decide)
  have d := atom 1 1 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [Nat.descFactorial] at a b c d
  exact_mod_cast (show (count (P 0) : ℝ) + count (P 1) + count (P 2) + count (P 3) = 14 by
    change (count (hasArms marks 1 1 1) : ℝ) + count (hasArms marks 2 1 1) +
      count (hasArms marks 1 2 1) + count (hasArms marks 1 1 2) = 14; linarith)

-- Thus 14 of the 125 trees have an unmarked median; the other 111 have a marked median.
example : count inner = 14 := inside_count

end MathlibExtTest.CayleyTreeThreePoint
