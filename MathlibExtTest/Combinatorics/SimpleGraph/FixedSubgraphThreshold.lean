/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.FixedSubgraphThreshold
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! # Unbalanced subgraph appearance: a four-clique with a pendant edge -/

open Finset MeasureTheory Filter Real unitInterval Asymptotics
open MathlibExt.Combinatorics.FixedSubgraphThreshold MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped SimpleGraph Topology

namespace MathlibExtTest.FixedSubgraphThreshold

private def kite : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ ((x < 4 ∧ y < 4) ∨ (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0))
  symm := ⟨fun i j ⟨h, h'⟩ ↦ ⟨Ne.symm h, by tauto⟩⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩
private instance : DecidableRel kite.Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ ((x < 4 ∧ y < 4) ∨ (x = 0 ∧ y = 4) ∨
    (x = 4 ∧ y = 0))))
private lemma edges : (requiredEdges kite).card = 7 := by decide +kernel
private lemma density : maxDensity kite = 3 / 2 := by decide +kernel
private lemma nontrivial : kite ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩

-- A connected, unbalanced template: its seven edges on five vertices give density 7/5,
-- but its four-clique already has six edges and density 3/2.
example : (requiredEdges kite).card = 7 ∧ maxDensity kite = 3 / 2 ∧
    ((requiredEdges kite).filter fun e ↦ e.val ⊆ ({0, 1, 2, 3} : Finset (Fin 5))).card = 6 := by
  exact ⟨edges, density, by decide +kernel⟩

-- A triangle is the balanced special case; its threshold scale is 1/n.
example : maxDensity (SimpleGraph.completeGraph (Fin 3)) = 1 := by decide +kernel

-- At p=n^(-7/10), the mean number of labeled kites diverges like n^(1/10), but the
-- probability of even one tends to zero. The parameter need only follow this formula
-- eventually, so there is no convention for 0 to a negative power in the claim.
example (p : ℕ → I) (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = (n : ℝ) ^ (-(7 / 10 : ℝ))) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | kite ⊑ pairGraph w})
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ w, ((pairGraph w).labelledCopyCount kite : ℝ)
      ∂randomSubsetLaw (fun _ : Pair n ↦ p n)) atTop atTop := by
  have D : (maxDensity kite : ℝ) = 3 / 2 := by rw [density]; norm_num
  constructor
  · apply below kite nontrivial; rw [D]
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'; filter_upwards [hp, eventually_gt_atTop 0] with n eq hn
    change (n : ℝ) ^ (-(1 / 30 : ℝ)) = _; rw [eq, ← rpow_add (Nat.cast_pos.mpr hn)]; norm_num
  · have model := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have ratio : Tendsto (fun n : ℕ ↦ (n.descFactorial 5 : ℝ) / (n : ℝ) ^ 5) atTop (𝓝 1) := by
      apply (isEquivalent_iff_tendsto_one ?_).mp (isEquivalent_descFactorial 5)
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact pow_ne_zero _ (Nat.cast_pos.mpr hn).ne'
    have result := ratio.pos_mul_atTop zero_lt_one model
    refine result.congr' ?_; filter_upwards [hp, eventually_gt_atTop 0] with n eq hn
    rw [mean_labelledCopyCount, edges, eq]
    change (n.descFactorial 5 : ℝ) / (n : ℝ) ^ 5 * (n : ℝ) ^ (1 / 10 : ℝ) = _
    have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ pos.ne'), mul_assoc]
    congr 1
    rw [← rpow_natCast ((n : ℝ) ^ (-(7 / 10 : ℝ))) 7, ← rpow_mul pos.le,
      ← rpow_natCast (n : ℝ) 5, ← rpow_add pos]
    norm_num

-- The general theorem recovers the sparse side in the library's triangle-free notation.
example (p : ℕ → I) (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
      {w | ¬ (pairGraph w).CliqueFree 3})
      atTop (𝓝 0) := by
  let K := SimpleGraph.completeGraph (Fin 3)
  have ne : K ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  simp_rw [SimpleGraph.not_cliqueFree_iff_top_isContained]
  apply below K ne; rw [show maxDensity K = 1 by decide +kernel]
  simpa [mul_comm] using h

-- Among two block transversals for the triangle, agreement on precisely two vertices
-- saves one required edge: the joint probability is p^5 rather than p^6.
example (p : I) : let C := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).toEmbedding
    let a : Fin 3 → Fin 2 := fun _ ↦ 0
    let b : Fin 3 → Fin 2 := ![0, 0, 1]
    let K := SimpleGraph.completeGraph (Fin 3)
    (randomSubsetLaw (fun _ : Pair 6 ↦ p)).real {w |
      (∀ i j, K.Adj i j → (pairGraph w).Adj (C (i, a i)) (C (j, a j))) ∧
      ∀ i j, K.Adj i j → (pairGraph w).Adj (C (i, b i)) (C (j, b j))} = (p : ℝ) ^ 5 := by
  intro C a b K; rw [transversal_joint K C a b p]
  congr 1

end MathlibExtTest.FixedSubgraphThreshold
