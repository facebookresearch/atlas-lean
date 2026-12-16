/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import MathlibExt.GameTheory.CongestionGameSingleton
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # The graph coloring game -/

@[expose] public section

namespace MathlibExt.GameTheory.GraphColoring

open Finset Function SimpleGraph
open PotentialGame (CongestionGame)

variable {n : ℕ}

/-- **Graph coloring game.** Each vertex of a finite simple graph on $n$ vertices independently
chooses one of $n$ colors. A player's payoff is zero if any neighbor chose its color; otherwise
it is the number of vertices of that color, including the player itself.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of
December 13, 2016, Example 4.4.9, displayed payoff. -/
noncomputable def game (G : SimpleGraph (Fin n)) : StrategicGame (Fin n) (fun _ => Fin n) := by
  classical
  exact { strategy_nonempty := fun i => ⟨i⟩
          payoff := fun i s => if ∀ w, G.Adj i w → s i ≠ s w then
            ((univ.filter fun w => s w = s i).card : ℝ) else 0 }

/-- **An equilibrium using exactly the chromatic number of colors.** For every finite simple
undirected graph $G$ on $n$ vertices, there is a proper coloring using exactly $\chi(G)$ colors
that is a pure Nash equilibrium even when all $n$ colors are available to each vertex. This
includes the empty graph, with its empty coloring.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, Corollary 4.4.11, p. 90, gives a pure equilibrium using the
chromatic number of colors for the game with the displayed payoff of Example 4.4.9, p. 89. The
case of no vertices ($n=0$) uses no colors and is included here. -/
theorem exists_chromatic_equilibrium (G : SimpleGraph (Fin n)) :
    ∃ C : G.Coloring (Fin n), (game G).IsNash C ∧
      ((univ.image C).card : ℕ∞) = G.chromaticNumber := by
  classical
  let k := G.chromaticNumber.toNat
  have hχ : (k : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card)
  have hk : k ≤ n := by
    have H := G.chromaticNumber_le_card
    rw [← hχ, Fintype.card_fin] at H
    exact_mod_cast H
  let emb := Fin.castLE hk
  let palette := univ.image emb
  obtain ⟨C₀⟩ := G.colorable_chromaticNumber_of_fintype
  let good : Finset (Fin n → Fin n) := univ.filter fun s =>
    (∀ x y, G.Adj x y → s x ≠ s y) ∧ ∀ x, s x ∈ palette
  have start : emb ∘ C₀ ∈ good := by
    apply mem_filter.mpr
    exact ⟨mem_univ _, fun x y h => fun e => C₀.valid h (Fin.castLE_injective hk e),
      fun x => mem_image_of_mem emb (mem_univ (C₀ x))⟩
  -- On proper colorings the payoff is precisely the load in the singleton resource game.
  let d := fun (_ : Fin n) (z : ℕ) => (z : ℝ)
  let K := CongestionGame.singleton (ι := Fin n) d
  obtain ⟨s, hgood, hmax⟩ := exists_max_image good K.potential ⟨_, start⟩
  obtain ⟨hproper, hpal⟩ := (mem_filter.mp hgood).2
  let C := Coloring.mk s (fun h => hproper _ _ h)
  refine ⟨C, ?_, ?_⟩
  · apply (StrategicGame.isNash_iff_update_le ..).2
    intro i c
    let t := update s i c
    have hclean : ∀ w, G.Adj i w → s i ≠ s w := hproper i
    have hone : 0 < (univ.filter fun w => s w = s i).card :=
      card_pos.mpr ⟨i, by simp⟩
    change (if ∀ w, G.Adj i w → t i ≠ t w then
      ((univ.filter fun w => t w = t i).card : ℝ) else 0) ≤
      (if ∀ w, G.Adj i w → s i ≠ s w then ((univ.filter fun w => s w = s i).card : ℝ) else 0)
    rw [ite_eq_left hclean]
    by_cases hnew : ∀ w, G.Adj i w → t i ≠ t w
    · rw [ite_eq_left hnew, Nat.cast_le]
      by_cases hc : c ∈ palette
      · have ht : t ∈ good := by
          apply mem_filter.mpr
          refine ⟨mem_univ _, ?_, ?_⟩
          · intro x y hxy
            by_cases hx : x = i
            · subst x; exact hnew y hxy
            by_cases hy : y = i
            · subst y; exact (hnew x hxy.symm).symm
            simpa [t, update_of_ne hx, update_of_ne hy] using hproper x y hxy
          · intro x
            by_cases hx : x = i <;> simp_all [t, update_of_ne]
        have hdiff := K.isExactPotential_potential s i c
        have hm := hmax t ht
        change K.cost i t - K.cost i s = K.potential t - K.potential s at hdiff
        have hle : K.cost i t ≤ K.cost i s := by linarith
        simpa [K, CongestionGame.cost_singleton, d] using hle
      · have hsub : (univ.filter fun w => t w = t i) ⊆ {i} := by
          intro w hw
          by_contra hn
          have hwi : w ≠ i := by simpa using hn
          have he : s w = c := by simpa [t, update_of_ne hwi] using (mem_filter.mp hw).2
          exact hc (he ▸ hpal w)
        exact (card_le_card hsub).trans (by
          simpa only [card_singleton] using Nat.succ_le_of_lt hone)
    · rw [ite_eq_right hnew]; positivity
  · have hsub : univ.image s ⊆ palette := image_subset_iff.mpr fun x _ => hpal x
    have hcard : (univ.image s).card ≤ k :=
      (card_le_card hsub).trans (by simpa [palette] using card_image_le (s := univ) (f := emb))
    have c' : G.Coloring (univ.image s) := Coloring.mk
      (fun v => ⟨s v, mem_image_of_mem _ (mem_univ v)⟩)
      (fun h e => hproper _ _ h (congrArg Subtype.val e))
    change ((univ.image s).card : ℕ∞) = G.chromaticNumber
    apply le_antisymm
    · rw [← hχ]; exact_mod_cast hcard
    · simpa only [Fintype.card_coe] using c'.colorable.chromaticNumber_le

/-- **Existence of a pure equilibrium in the graph coloring game.** With one player per vertex
of a finite simple undirected graph and as many colors as vertices, some profile admits no
profitable single-vertex recoloring.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, Lemma 4.4.10, p. 90, states pure equilibrium existence for
Example 4.4.9, p. 89. The zero-player case under the empty-coloring convention is included here. -/
theorem exists_equilibrium (G : SimpleGraph (Fin n)) : ∃ s, (game G).IsNash s := by
  obtain ⟨C, h, _⟩ := exists_chromatic_equilibrium G
  exact ⟨C, h⟩

end MathlibExt.GameTheory.GraphColoring
