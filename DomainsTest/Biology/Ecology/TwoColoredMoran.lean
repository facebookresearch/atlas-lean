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
* On the same graph with `a_G a_R = b_G b_R` (`a_G = 2`, `a_R = 3`, `b_G = 1`, `b_R = 6`), where
  the formula reads `0 / 0`, `ρ_A = 1/2 = 1/N`; directly, `(2/8 + 3/4) / 2 = 1/2`.
* The star with a red centre and three green leaves (the source's Example 1, Eq. (25), with
  `N = 4`): `N_G = k_R = 3` and `N_R = k_G = 1`, where `ζ_G` and `ζ_R` take the forms of Eq. (25).
* The cycle on six nodes, colored by parity, is regular of degree `2`, and so has the same
  fixation probabilities as `K_{3,3}`, which is regular of degree `3`.

Source: K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402, Theorem 1 and Appendix, Eq. (25).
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

-- The formula gives `7/12` for `a_G = 2`, `a_R = b_G = b_R = 1`.
example : fixationProb twoVertices (colorFitness twoColoring 2 1) (colorFitness twoColoring 1 1) =
    7 / 12 := by
  rw [(fixationProb_twoColored_biregular SimpleGraph.connected_top twoColoring hkG hkR
    (by norm_num : (0 : ℝ) < 2) one_pos one_pos one_pos).2.1 (by norm_num)]
  simp only [card_green, card_red, zetaGreen, zetaRed, Fintype.card_fin]
  norm_num

-- A direct computation of the same value, from the first-step equations: a single `A` on the
-- green node fixes with probability `2/3` and one on the red node with probability `1/2`.
private noncomputable def twoSolution (S : Finset (Fin 2)) : ℝ :=
  if S = ∅ then 0 else if S = univ then 1 else if S = {0} then 2 / 3 else 1 / 2

private theorem transient_twoVertices (S : Finset (Fin 2)) (h0 : S ≠ ∅) (h1 : S ≠ univ) :
    S = {0} ∨ S = {1} := by
  revert S
  decide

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
  have hφ : ∀ S, S ≠ ∅ → S ≠ univ → twoSolution S = ∑ T, transitionMatrix twoVertices
      (colorFitness twoColoring 2 1) (colorFitness twoColoring 1 1) S T * twoSolution T := by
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
    fixationProbFrom_eq_of_harmonic SimpleGraph.connected_top ha hb (φ := twoSolution)
      (by simp [twoSolution]) (by simp [twoSolution, e0]) hφ]
  simp [twoSolution, e3, e4, e5]
  norm_num

-- With `a_G a_R = b_G b_R` the fixation probability is `1 / N = 1/2`.
example : fixationProb twoVertices (colorFitness twoColoring 2 3) (colorFitness twoColoring 1 6) =
    1 / 2 := by
  rw [(fixationProb_twoColored_biregular SimpleGraph.connected_top twoColoring hkG hkR
    (by norm_num : (0 : ℝ) < 2) (by norm_num) one_pos (by norm_num)).2.2.1 (by norm_num)]
  simp

/-! ### The star with a red centre -/

-- With `N_G = k_R = N - 1` and `N_R = k_G = 1`, `ζ_G` and `ζ_R` are those of the source's
-- Eq. (25), here for `N = 4`.
example (aG aR bG bR : ℝ) :
    zetaGreen aG aR bG bR 1 3 = bR * (aR + bG * 3) / (aR * (aG * 3 + bR)) ∧
      zetaRed aG aR bG bR 1 3 = bG * (aG * 3 + bR) / (aG * (aR + bG * 3)) := by
  constructor <;> simp [zetaGreen, zetaRed]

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
  ((fixationProb_twoColored_biregular SimpleGraph.connected_cycleGraph_add_one cycleColoring
    (kG := 2) (kR := 2) (fun v _ => degree_cycle v) (fun v _ => degree_cycle v)
    haG haR hbG hbR).2.2.2.2.2.2 rfl (by simp)).2.1

end DomainsTest.Biology.Ecology.TwoColoredMoran
