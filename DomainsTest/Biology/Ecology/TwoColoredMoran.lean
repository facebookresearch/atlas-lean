/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TwoColoredMoran
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the fixation probability on properly two-colored biregular graphs

* The complete graph on two vertices, one green and one red: `N_G = N_R = k_G = k_R = 1`. With
  `a_G = 2` and `a_R = b_G = b_R = 1`, `ζ_G = 2/3` and `ζ_R = 3/4`, and the formula gives
  `ρ_A = (1 - 17/24) / (1 - 1/2) = 7/12`. A direct computation agrees: a single `A` on the green
  node fixes when it reproduces first, with probability `a_G / (a_G + b_R) = 2/3`, and one on the
  red node with probability `a_R / (a_R + b_G) = 1/2`, whose average is `7/12`.
* On the same graph with `(a_G, a_R, b_G, b_R) = (2, 1, 1, 3)`, so `a_R ≠ b_R`, the exchanged
  formula gives `ρ_B = 11/20`, and so does the direct computation: a single `B` fixes with
  probability `b_G / (b_G + a_R) = 1/2` from the green node and `b_R / (b_R + a_G) = 3/5` from the
  red one. The source's Eq. (3) as printed gives `-1/4` here: the `N_R` term of its numerator is
  `a_G (b_G k_R + a_R k_G) / (b_G (a_R k_G + a_G k_R)) = 4/3`, where the exchange gives `4/5`.
* On the same graph with `a_G a_R = b_G b_R` (`a_G = 2`, `a_R = 3`, `b_G = 1`, `b_R = 6`), where
  the formula reads `0 / 0`, `ρ_A = 1/2 = 1/N`; directly, `(2/8 + 3/4) / 2 = 1/2`.
* The star `K_{3,1}` with a red centre and three green leaves: `N_G = k_R = 3` and
  `N_R = k_G = 1`. The theorem gives the source's Example 1, Eq. (25), for `N = 4`.
* The cycle on six nodes, colored by parity, is regular of degree `2`, and so has the same
  fixation probabilities as `K_{3,3}`, which is regular of degree `3`.
* Two connected graphs with proper colorings and the same `N_G`, `N_R`, `k_G` and `k_R`, on vertex
  types in any universes, have the same `ρ_A`, by item 5 applied to each.

Source: K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402, Theorem 1 with Eqs. (2)–(3) and Appendix,
Eq. (25).
-/

namespace DomainsTest.Biology.Ecology.TwoColoredMoran

open Finset Domains.Biology.Ecology.BirthDeathMoran Domains.Biology.Ecology.TwoColoredMoran
open Domains.Biology.Ecology.DeathBirthMoran (replace)

/-! ### Two vertices -/

-- The complete graph on two vertices.
private abbrev twoVertices : SimpleGraph (Fin 2) := ⊤

-- Vertex `0` is green and vertex `1` red.
private def twoColoring : twoVertices.Coloring NodeColor :=
  SimpleGraph.Coloring.mk (fun v => if v = 0 then .green else .red) (by decide)

private theorem twoColoring_zero : twoColoring 0 = .green := rfl

private theorem twoColoring_one : twoColoring 1 = .red := rfl

private theorem degree_twoVertices (v : Fin 2) : twoVertices.degree v = 1 := by
  simp

private theorem hkG : ∀ v, twoColoring v = .green → twoVertices.degree v = 1 :=
  fun v _ => degree_twoVertices v

private theorem hkR : ∀ v, twoColoring v = .red → twoVertices.degree v = 1 :=
  fun v _ => degree_twoVertices v

private theorem card_green : #{v | twoColoring v = .green} = 1 := by decide

private theorem card_red : #{v | twoColoring v = .red} = 1 := by decide

private theorem transient_twoVertices (S : Finset (Fin 2)) (h0 : S ≠ ∅) (h1 : S ≠ univ) :
    S = {0} ∨ S = {1} := by
  revert S
  decide

-- The solution of the first-step equations on two vertices with the given values at the two
-- singletons.
private noncomputable def twoSolution (p q : ℝ) (S : Finset (Fin 2)) : ℝ :=
  if S = ∅ then 0 else if S = univ then 1 else if S = {0} then p else q

-- The formula gives `7/12` for `a_G = 2`, `a_R = b_G = b_R = 1`.
example : fixationProb twoVertices (colorFitness twoColoring 2 1) (colorFitness twoColoring 1 1) =
    7 / 12 := by
  rw [(fixationProb_twoColored_biregular SimpleGraph.connected_top twoColoring hkG hkR
    (by norm_num : (0 : ℝ) < 2) one_pos one_pos one_pos).2.1 (by norm_num)]
  simp only [card_green, card_red, zetaGreen, zetaRed, Fintype.card_fin]
  norm_num

-- A direct computation of the same value, from the first-step equations: a single `A` on the
-- green node fixes with probability `2/3` and one on the red node with probability `1/2`.
example : fixationProb twoVertices (colorFitness twoColoring 2 1) (colorFitness twoColoring 1 1) =
    7 / 12 := by
  have ha (v : Fin 2) : 0 < colorFitness twoColoring 2 1 v := by
    unfold colorFitness; split_ifs <;> norm_num
  have hb (v : Fin 2) : 0 < colorFitness twoColoring 1 1 v := by
    unfold colorFitness; split_ifs <;> norm_num
  have e0 : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have e1 : (insert (1 : Fin 2) {0} : Finset (Fin 2)) = univ := by decide
  have e2 : (insert (0 : Fin 2) {1} : Finset (Fin 2)) = univ := by decide
  have e3 : ({0} : Finset (Fin 2)) ≠ univ := by decide
  have e4 : ({1} : Finset (Fin 2)) ≠ univ := by decide
  have e5 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have hφ : ∀ S, S ≠ ∅ → S ≠ univ → twoSolution (2 / 3) (1 / 2) S = ∑ T, transitionMatrix
      twoVertices (colorFitness twoColoring 2 1) (colorFitness twoColoring 1 1) S T *
        twoSolution (2 / 3) (1 / 2) T := by
    intro S h0 h1
    rw [sum_transitionMatrix_mul]
    rcases transient_twoVertices S h0 h1 with rfl | rfl
    · simp [Fin.sum_univ_two, dispersal, fitness, replace, twoSolution, colorFitness,
        twoColoring_zero, e0, e1, e3]
      norm_num
    · simp [Fin.sum_univ_two, dispersal, fitness, replace, twoSolution, colorFitness,
        twoColoring_one, e0, e2, e4, e5]
      norm_num
  simp only [fixationProb, Fin.sum_univ_two, Fintype.card_fin,
    fixationProbFrom_eq_of_harmonic SimpleGraph.connected_top ha hb
      (φ := twoSolution (2 / 3) (1 / 2)) (by simp [twoSolution]) (by simp [twoSolution, e0]) hφ]
  simp [twoSolution, e3, e4, e5]
  norm_num

-- `ρ_B` for `(a_G, a_R, b_G, b_R) = (2, 1, 1, 3)`, with `a_R ≠ b_R`: the exchanged formula gives
-- `11/20`.
example : fixationProb twoVertices (colorFitness twoColoring 1 3) (colorFitness twoColoring 2 1) =
    11 / 20 := by
  rw [(fixationProb_twoColored_biregular SimpleGraph.connected_top twoColoring hkG hkR
    (by norm_num : (0 : ℝ) < 2) one_pos one_pos (by norm_num : (0 : ℝ) < 3)).2.2.2.1
    (by norm_num)]
  simp only [card_green, card_red, zetaGreen, zetaRed, Fintype.card_fin]
  norm_num

-- A direct computation of the same value: a single `B` on the green node fixes with probability
-- `1/2` and one on the red node with probability `3/5`.
example : fixationProb twoVertices (colorFitness twoColoring 1 3) (colorFitness twoColoring 2 1) =
    11 / 20 := by
  have ha (v : Fin 2) : 0 < colorFitness twoColoring 1 3 v := by
    unfold colorFitness; split_ifs <;> norm_num
  have hb (v : Fin 2) : 0 < colorFitness twoColoring 2 1 v := by
    unfold colorFitness; split_ifs <;> norm_num
  have e0 : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have e1 : (insert (1 : Fin 2) {0} : Finset (Fin 2)) = univ := by decide
  have e2 : (insert (0 : Fin 2) {1} : Finset (Fin 2)) = univ := by decide
  have e3 : ({0} : Finset (Fin 2)) ≠ univ := by decide
  have e4 : ({1} : Finset (Fin 2)) ≠ univ := by decide
  have e5 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have hφ : ∀ S, S ≠ ∅ → S ≠ univ → twoSolution (1 / 2) (3 / 5) S = ∑ T, transitionMatrix
      twoVertices (colorFitness twoColoring 1 3) (colorFitness twoColoring 2 1) S T *
        twoSolution (1 / 2) (3 / 5) T := by
    intro S h0 h1
    rw [sum_transitionMatrix_mul]
    rcases transient_twoVertices S h0 h1 with rfl | rfl
    · simp [Fin.sum_univ_two, dispersal, fitness, replace, twoSolution, colorFitness,
        twoColoring_zero, twoColoring_one, e0, e1, e3]
      norm_num
    · simp [Fin.sum_univ_two, dispersal, fitness, replace, twoSolution, colorFitness,
        twoColoring_zero, twoColoring_one, e0, e2, e4, e5]
      norm_num
  simp only [fixationProb, Fin.sum_univ_two, Fintype.card_fin,
    fixationProbFrom_eq_of_harmonic SimpleGraph.connected_top ha hb
      (φ := twoSolution (1 / 2) (3 / 5)) (by simp [twoSolution]) (by simp [twoSolution, e0]) hφ]
  simp [twoSolution, e3, e4, e5]
  norm_num

-- With `a_G a_R = b_G b_R` the fixation probability is `1 / N = 1/2`.
example : fixationProb twoVertices (colorFitness twoColoring 2 3) (colorFitness twoColoring 1 6) =
    1 / 2 := by
  rw [(fixationProb_twoColored_biregular SimpleGraph.connected_top twoColoring hkG hkR
    (by norm_num : (0 : ℝ) < 2) (by norm_num) one_pos (by norm_num)).2.2.1 (by norm_num)]
  simp

/-! ### The star with a red centre -/

-- The star `K_{3,1}`: three green leaves (the first part) around a red centre (the second part).
private abbrev star : SimpleGraph (Fin 3 ⊕ Fin 1) := completeBipartiteGraph (Fin 3) (Fin 1)

private theorem star_degree_inl (i : Fin 3) : star.degree (Sum.inl i) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : star.neighborFinset (Sum.inl i) = univ.map Function.Embedding.inr := by
    ext w
    rcases w with j | j
    · simp
    · simp [Subsingleton.elim j 0]
  rw [this, card_map, card_univ, Fintype.card_fin]

private theorem star_degree_inr (j : Fin 1) : star.degree (Sum.inr j) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : star.neighborFinset (Sum.inr j) = univ.map Function.Embedding.inl := by
    ext w
    cases w <;> simp
  rw [this, card_map, card_univ, Fintype.card_fin]

private theorem star_connected : star.Connected := by
  have h (v : Fin 3 ⊕ Fin 1) : star.Reachable v (Sum.inr 0) := by
    rcases v with i | j
    · exact (show star.Adj (Sum.inl i) (Sum.inr 0) by simp).reachable
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      exact SimpleGraph.Reachable.refl _
  have : Nonempty (Fin 3 ⊕ Fin 1) := ⟨Sum.inr 0⟩
  exact ⟨fun u v => (h u).trans (h v).symm⟩

private theorem star_hkG : ∀ v, bipartiteColoring 3 1 v = .green → star.degree v = 1 := by
  rintro (i | j) h
  · exact star_degree_inl i
  · have hr : bipartiteColoring 3 1 (Sum.inr j) = .red := rfl
    rw [hr] at h
    exact absurd h (by decide)

private theorem star_hkR : ∀ v, bipartiteColoring 3 1 v = .red → star.degree v = 3 := by
  rintro (i | j) h
  · have hg : bipartiteColoring 3 1 (Sum.inl i) = .green := rfl
    rw [hg] at h
    exact absurd h (by decide)
  · exact star_degree_inr j

private theorem star_card_green : #{v | bipartiteColoring 3 1 v = .green} = 3 := by decide

private theorem star_card_red : #{v | bipartiteColoring 3 1 v = .red} = 1 := by decide

-- On the star `K_{3,1}` with a red centre (`N_G = k_R = 3`, `N_R = k_G = 1`), the theorem gives the
-- source's Eq. (25) for `N = 4`.
example (aG aR bG bR : ℝ) (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR)
    (hD : aG * aR ≠ bG * bR) :
    fixationProb star (colorFitness (bipartiteColoring 3 1) aG aR)
        (colorFitness (bipartiteColoring 3 1) bG bR) =
      (1 - 1 / 4 * (3 * (bR * (aR + bG * 3) / (aR * (aG * 3 + bR))) +
          bG * (aG * 3 + bR) / (aG * (aR + bG * 3)))) /
        (1 - (bR * (aR + bG * 3) / (aR * (aG * 3 + bR))) ^ 3 *
          (bG * (aG * 3 + bR) / (aG * (aR + bG * 3)))) := by
  rw [(fixationProb_twoColored_biregular star_connected (bipartiteColoring 3 1)
    star_hkG star_hkR haG haR hbG hbR).2.1 hD, star_card_green, star_card_red]
  simp only [zetaGreen, zetaRed, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

/-! ### The cycle on six nodes and `K_{3,3}` -/

-- The cycle on six nodes, colored by parity.
private def cycleColoring : (SimpleGraph.cycleGraph 6).Coloring NodeColor :=
  SimpleGraph.Coloring.mk (fun v => if v.val % 2 = 0 then .green else .red) (by decide)

private theorem degree_cycle (v : Fin 6) : (SimpleGraph.cycleGraph 6).degree v = 2 :=
  SimpleGraph.cycleGraph_degree_three_le

-- The cycle on six nodes, regular of degree `2`, has the same fixation probability `ρ_A` as the
-- complete bipartite graph `K_{3,3}`, regular of degree `3`.
example (aG aR bG bR : ℝ) (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR) :
    fixationProb (SimpleGraph.cycleGraph 6) (colorFitness cycleColoring aG aR)
        (colorFitness cycleColoring bG bR) =
      fixationProb (completeBipartiteGraph (Fin (Fintype.card (Fin 6) / 2))
          (Fin (Fintype.card (Fin 6) / 2)))
        (colorFitness (bipartiteColoring _ _) aG aR) (colorFitness (bipartiteColoring _ _) bG bR) :=
  ((fixationProb_twoColored_biregular SimpleGraph.connected_cycleGraph_add_one
    cycleColoring (kG := 2) (kR := 2) (fun v _ => degree_cycle v) (fun v _ => degree_cycle v)
    haG haR hbG hbR).2.2.2.2.2.2 rfl (by simp)).2.1

/-! ### Two graphs with the same parameters -/

-- Two connected graphs with proper colorings and the same `N_G`, `N_R`, `k_G` and `k_R`, on vertex
-- types in any universes, have the same `ρ_A`: item 5 gives both the value `biregularFixation`.
example {V : Type*} {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected) (c : G.Coloring NodeColor) (d : H.Coloring NodeColor)
    {kG kR : ℕ} (hcG : ∀ v, c v = .green → G.degree v = kG)
    (hcR : ∀ v, c v = .red → G.degree v = kR) (hdG : ∀ w, d w = .green → H.degree w = kG)
    (hdR : ∀ w, d w = .red → H.degree w = kR) (hNG : #{w | d w = .green} = #{v | c v = .green})
    (hNR : #{w | d w = .red} = #{v | c v = .red}) {aG aR bG bR : ℝ} (haG : 0 < aG) (haR : 0 < aR)
    (hbG : 0 < bG) (hbR : 0 < bR) :
    fixationProb H (colorFitness d aG aR) (colorFitness d bG bR) =
      fixationProb G (colorFitness c aG aR) (colorFitness c bG bR) := by
  rw [(fixationProb_twoColored_biregular hH d hdG hdR haG haR hbG hbR).2.2.2.2.2.1.1,
    (fixationProb_twoColored_biregular hG c hcG hcR haG haR hbG hbR).2.2.2.2.2.1.1, hNG, hNR]

end DomainsTest.Biology.Ecology.TwoColoredMoran
