/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SparseCycleLaw
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # The cycle distribution on four vertices and the critical forest probability -/

noncomputable section
open MeasureTheory Filter Topology Finset unitInterval
open MathlibExt.Combinatorics.SparseCycleLaw MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExtTest.SparseCycleLaw

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev μ := randomSubsetLaw fun _ : Pair 4 ↦ half
private def bits (s : Finset (Pair 4)) (e : Pair 4) := decide (e ∈ s)
-- The seven explicit traversals below cover the catalogue by its proved size;
-- evaluating the fair test never has to compute an arbitrary finite-type equivalence.
private def triangles (i : Fin 4) : Fin (0 + 3) ↪ Fin 4 :=
  ⟨![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]] i, by fin_cases i <;> decide +kernel⟩
private def squares (i : Fin 3) : Fin (1 + 3) ↪ Fin 4 :=
  ⟨![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3]] i, by fin_cases i <;> decide +kernel⟩
private def T := univ.image fun i ↦ cycleEdges (triangles i)
private def Q := univ.image fun i ↦ cycleEdges (squares i)
private lemma tri_catalog : cycleSets 4 3 = T := by
  symm; apply eq_of_subset_of_card_le
  · intro C h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact cycleEdges_mem _
  · have c := cycleSets_card 4 3 (by decide); norm_num [Nat.descFactorial] at c
    have t : T.card = 4 := by decide +kernel
    omega
private lemma sq_catalog : cycleSets 4 4 = Q := by
  symm; apply eq_of_subset_of_card_le
  · intro C h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact cycleEdges_mem _
  · have c := cycleSets_card 4 4 (by decide); norm_num [Nat.descFactorial] at c
    have t : Q.card = 3 := by decide +kernel
    omega
private def ways (s : Finset (Pair 4)) := ((T ∪ Q).filter (· ⊆ s)).card
private lemma ways_eq (s : Finset (Pair 4)) : total (bits s) = ways s := by
  have small (i : ℕ) (h : i < 3) : cycleSets 4 i = ∅ := by simp [cycleSets, h.not_ge]
  have pref : (range 5).biUnion (cycleSets 4) = T ∪ Q := by
    rw [show range 5 = {0, 1, 2, 3, 4} by decide +kernel]
    simp [small 0 (by decide), small 1 (by decide), small 2 (by decide),
      tri_catalog, sq_catalog, union_comm]
  rw [total, count, pref]; unfold ways; congr 1; apply filter_congr; intro C _
  simp [bits, subset_iff]

private def layer (k : ℕ) := (univ : Finset (Pair 4)).powerset.filter fun s ↦ ways s = k

-- Chords are allowed: K₄ contains three distinct four-cycles (and four triangles).
example : count {3} (fun _ : Pair 4 ↦ true) = 4 ∧ count {4} (fun _ : Pair 4 ↦ true) = 3 := by
  simp [count, tri_catalog, sq_catalog]; decide +kernel
private lemma sizes : (layer 0).card = 38 ∧ (layer 1).card = 19 ∧ (layer 3).card = 6 ∧
    (layer 7).card = 1 := by decide +kernel
private lemma atom (k : ℕ) : μ.real {w | total w = k} = ((layer k).card : ℝ) / 64 := by
  classical
  have eq : {w : Pair 4 → Bool | total w = k} = (↑((layer k).image bits) : Set _) := by
    ext w; constructor
    · intro h; let s := univ.filter fun e ↦ w e = true
      have f : bits s = w := by funext i; cases h : w i <;> simp [bits, s, h]
      exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        ways_eq s ▸ (f ▸ h : total (bits s) = k)⟩, f⟩
    · intro h; obtain ⟨s, hs, rfl⟩ := mem_image.mp h; exact (ways_eq s).trans (mem_filter.mp hs).2
  have inj : Function.Injective bits := by
    intro a b h; ext i; have e := congrFun h i; simpa [bits] using e
  have one (w : Pair 4 → Bool) : μ.real {w} = 1 / 64 := by
    rw [randomSubsetLaw_real_singleton]
    have e (i) : (if w i then (half : ℝ) else 1 - half) = 1 / 2 := by cases w i <;> norm_num [half]
    simp only [e, prod_const, card_univ, Fintype.card_finset_len, Fintype.card_fin]
    norm_num [Nat.choose]
  rw [eq, ← sum_measureReal_singleton]; simp [one, card_image_of_injective _ inj, div_eq_mul_inv]

example : μ.real {w | (pairGraph w).IsAcyclic} = 19 / 32 ∧
    μ.real {w | total w = 1} = 19 / 64 ∧ μ.real {w | total w = 3} = 3 / 32 ∧
    μ.real {w | total w = 7} = 1 / 64 := by
  simp_rw [← total_eq_zero, atom]; rw [sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2]; norm_num
example : (∫ w, (count {3} w : ℝ) ∂μ) = 1 / 2 ∧ (∫ w, (count {4} w : ℝ) ∂μ) = 3 / 16 := by
  rw [mean_count, mean_count]; norm_num [half, Nat.descFactorial]

-- At np → 1, the probability of no triangles or four-cycles stays positive,
-- but the probability of avoiding *all* cycles tends to zero.
example : ∃ p : ℕ → I,
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | count {3, 4} w = 0})
      atTop (𝓝 (Real.exp (-(7 / 24)))) ∧
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | (pairGraph w).IsAcyclic})
      atTop (𝓝 0) := by
  let p (n : ℕ) : I := ⟨1 / (n + 1 : ℝ), by positivity, by
    apply (div_le_one (by positivity)).mpr; simp⟩
  have sc : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 1) := by
    simpa [p, div_eq_mul_inv] using tendsto_natCast_div_add_atTop (1 : ℝ)
  refine ⟨p, ?_, ?_⟩
  · have t := finite_law p 1 sc {3, 4} 0; norm_num [intensity] at t ⊢; exact t
  · simpa using forest_law p 1 sc

-- At density 1/(2(n+1)) the all-cycle void limit is strictly between zero and one.
example : ∃ p : ℕ → I, Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
    {w | (pairGraph w).IsAcyclic}) atTop (𝓝 (Real.sqrt (1 / 2) * Real.exp (5 / 16))) := by
  let p (n : ℕ) : I := ⟨(1 / (n + 1 : ℝ)) / 2, by positivity, by
    have h : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    linarith⟩
  have sc : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa [p, div_eq_mul_inv, mul_assoc] using (tendsto_natCast_div_add_atTop (1 : ℝ)).div_const 2
  refine ⟨p, ?_⟩
  have t := forest_law p (1 / 2) sc; norm_num at t ⊢; exact t

end MathlibExtTest.SparseCycleLaw
