/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.NordhausGaddum
import Mathlib.Tactic.NormNum

open SimpleGraph

-- On m² vertices the pair (m,m) attains both lower bounds; on 2m−1 vertices the same
-- pair attains both upper bounds. In each case there is an actual labelled graph.
example (m : ℕ) (hm : 0 < m) :
    (∃ G : SimpleGraph (Fin (m * m)), G.chromaticNumber = m ∧ Gᶜ.chromaticNumber = m) ∧
    (∃ G : SimpleGraph (Fin (2 * m - 1)), G.chromaticNumber = m ∧ Gᶜ.chromaticNumber = m) := by
  have hs : m + m ≤ m * m + 1 := by nlinarith [Nat.sub_add_cancel hm, Nat.zero_le ((m - 1)^2)]
  constructor <;> apply (exists_chromaticNumber_compl_eq_iff hm hm).mpr <;> omega

-- Strictly between the endpoints, there is room for 17 of the 18 cells of a 3-by-6 array.
example : ∃ G : SimpleGraph (Fin 17), G.chromaticNumber = 3 ∧ Gᶜ.chromaticNumber = 6 :=
  (exists_chromaticNumber_compl_eq_iff (by decide : 0 < 3) (by decide : 0 < 6)).2 (by decide)

-- The product constraint is essential even when the sum is allowed.
example : ¬∃ G : SimpleGraph (Fin 17), G.chromaticNumber = 2 ∧ Gᶜ.chromaticNumber = 8 := by
  intro h
  have hp := ((exists_chromaticNumber_compl_eq_iff (n := 17) (by decide : 0 < 2)
    (by decide : 0 < 8)).mp h).2
  omega

-- On 25 vertices a 2-chromatic graph needs at least 13 colors in its complement. This
-- tests the numerical inequality on an arbitrary graph, independently of its construction.
example (G : SimpleGraph (Fin 25)) (h : G.chromaticNumber = 2) :
    13 ≤ Gᶜ.chromaticNumber.toNat := by
  have hp := (nordhausGaddum_chromaticNumber G).2.1
  rw [h] at hp
  norm_num at hp
  have : (25 : ℕ) ≤ 2 * Gᶜ.chromaticNumber.toNat := by exact_mod_cast hp
  omega
