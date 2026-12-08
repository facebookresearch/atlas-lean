/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.HeilmannLieb

open Polynomial SimpleGraph

private theorem smallComplete_matchingPolynomial (n : ℕ) (hn : n < 4) :
    (⊤ : SimpleGraph (Fin n)).matchingPolynomial = X ^ n - (n.choose 2 : ℤ[X]) * X ^ (n - 2) := by
  classical
  have he : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  have hn' : Fintype.card (Fin n) / 2 < 2 := by
    rw [Fintype.card_fin]
    omega
  rw [matchingPolynomial_eq_sum_range _ hn', Finset.sum_range_succ, Finset.sum_range_one,
    card_isMatching_ncard_edgeSet_zero, card_isMatching_ncard_edgeSet_one, he]
  simp
  ring

private theorem triangle_polynomial :
    (⊤ : SimpleGraph (Fin 3)).matchingPolynomial = X ^ 3 - 3 * X := by
  rw [smallComplete_matchingPolynomial 3 (by decide)]
  norm_num

/-- Test a genuine nonzero root of the triangle for any declared degree bound `D ≥ 2`. -/
example {D : ℕ} (hD : 2 ≤ D) : ‖((Real.sqrt 3 : ℝ) : ℂ)‖ ≤ 2 * Real.sqrt ((D : ℝ) - 1) := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  have hd (v : Fin 3) : G.degree v ≤ D := by
    have h : G.degree v = 2 := by
      simp [G, ← card_neighborFinset_eq_degree, Finset.card_compl]
    exact h.trans_le hD
  have hp : (G.matchingPolynomial.map (Int.castRingHom ℂ)).Monic :=
    G.matchingPolynomial_monic.map _
  have hz : ((Real.sqrt 3 : ℝ) : ℂ) ∈ (G.matchingPolynomial.map (Int.castRingHom ℂ)).roots := by
    apply (mem_roots hp.ne_zero).mpr
    change ((⊤ : SimpleGraph (Fin 3)).matchingPolynomial.map _).eval _ = 0
    rw [triangle_polynomial]
    simp
    have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    linear_combination ((Real.sqrt 3 : ℝ) : ℂ) * hsq
  exact (G.heilmannLieb hD hd).2 _ hz

/-- The real-root theorem rules out the triangle's having a root at `I`. -/
example :
    Complex.I ∉ ((⊤ : SimpleGraph (Fin 3)).matchingPolynomial.map (Int.castRingHom ℂ)).roots := by
  intro h
  simpa using (⊤ : SimpleGraph (Fin 3)).matchingPolynomial_isRealRooted Complex.I h

/-- The empty matching on an empty vertex type contributes the constant one. -/
example : (⊤ : SimpleGraph (Fin 0)).matchingPolynomial = 1 := by
  rw [smallComplete_matchingPolynomial 0 (by decide)]
  norm_num

/-- The degree-one graph with one edge has a root at `1`, so substituting `D = 1` in the
radius formula would give a false assertion. -/
example : ¬ ∀ z ∈ ((⊤ : SimpleGraph (Fin 2)).matchingPolynomial.map (Int.castRingHom ℂ)).roots,
    ‖z‖ ≤ 2 * Real.sqrt ((1 : ℝ) - 1) := by
  intro h
  have hroot : (1 : ℂ) ∈
      ((⊤ : SimpleGraph (Fin 2)).matchingPolynomial.map (Int.castRingHom ℂ)).roots := by
    refine (mem_roots (((⊤ : SimpleGraph (Fin 2)).matchingPolynomial_monic.map _).ne_zero)).mpr ?_
    change (((⊤ : SimpleGraph (Fin 2)).matchingPolynomial).map _).eval 1 = 0
    rw [smallComplete_matchingPolynomial 2 (by decide)]
    norm_num
  have hbad := h 1 hroot
  norm_num at hbad
