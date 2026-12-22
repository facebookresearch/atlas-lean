/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Sampling.ReverseMaximal
import Mathlib.Tactic

/-!
# Crossing at three draws after missing at two

With two ones and two zeros, the one-sided positive-part loss crosses $1/6$ on half of the
orders when sizes two through four are inspected. At size two alone only one sixth cross.
The maximal convex-loss bound is attained. All calculations below count labelled orders.
-/

noncomputable section

namespace MathlibExtTest.ReverseMaximal

open MathlibExt.Probability.Sampling MathlibExt.Probability.Causality Finset

private abbrev pop := (Finset.univ : Finset (Fin 4))
private abbrev labels : List (Fin 4) := [0, 1, 2, 3]
private def bit (x : Fin 4) : ℕ := if x.val < 2 then 1 else 0
private def value (i : Fin 4) := (bit i : ℝ)
private def loss (z : ℝ) := max (z - 1 / 2) 0
private def score (t : Finset (Fin 4)) := loss (sampleMean value t)
private def points (t : Finset (Fin 4)) := ∑ i ∈ t, bit i

private lemma order_eq : sampleOrders pop = labels.permutations'.toFinset := by
  have perm : pop.toList.Perm labels := List.perm_of_nodup_nodup_toFinset_eq pop.nodup_toList
    (by decide +kernel) (by rw [Finset.toList_toFinset]; decide +kernel)
  ext l
  simp only [sampleOrders, List.mem_toFinset, List.mem_permutations, List.mem_permutations']
  exact ⟨fun h ↦ h.trans perm, fun h ↦ h.trans perm.symm⟩

private lemma integer_cross (t : Finset (Fin 4)) (nz : 0 < t.card) :
    (1 / 6 : ℝ) ≤ score t ↔ 2 * t.card ≤ 3 * points t := by
  have pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr nz
  change 1 / 6 ≤ max ((∑ i ∈ t, (bit i : ℝ)) / t.card - 1 / 2) 0 ↔ _
  rw [le_max_iff, or_iff_left (by norm_num), le_sub_iff_add_le, le_div_iff₀ pos, ← Nat.cast_sum]
  constructor
  · intro h; change (1 / 6 + 1 / 2 : ℝ) * t.card ≤ (points t : ℝ) at h
    exact_mod_cast (by linarith : (2 : ℝ) * t.card ≤ 3 * (points t : ℝ))
  · intro h; have h' : (2 : ℝ) * t.card ≤ 3 * (points t : ℝ) := by exact_mod_cast h
    change _ ≤ (points t : ℝ); linarith

private def hit (l : List (Fin 4)) : Prop := ∃ j ∈ Icc 2 l.length,
  2 * (l.take j).toFinset.card ≤ 3 * points (l.take j).toFinset
private instance (l : List (Fin 4)) : Decidable (hit l) := by unfold hit; infer_instance
private lemma counted : (labels.permutations'.toFinset.filter hit).card = 12 := by decide +kernel

private lemma max_card : (crossingOrders pop 2 score (1 / 6)).card = 12 := by
  let orders := labels.permutations'.toFinset
  have eq : crossingOrders pop 2 score (1 / 6) = orders.filter hit := by
    unfold crossingOrders; rw [order_eq]; apply filter_congr; intro l hl
    have p := List.mem_permutations'.mp (List.mem_toFinset.mp hl)
    have nd := p.nodup_iff.mpr (by decide +kernel : labels.Nodup)
    apply exists_congr; intro j; apply and_congr_right; intro hj
    apply integer_cross
    rw [List.toFinset_card_of_nodup nd.take, List.length_take, min_eq_left (mem_Icc.mp hj).2]
    exact lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hj).1
  rw [eq]; exact counted

-- The four orders crossing at size two are a proper subset of the twelve crossing paths.
example : (crossingOrders pop 2 score (1 / 6)).card = 12 ∧
    (labels.permutations'.toFinset.filter (fun l ↦
      2 * (l.take 2).toFinset.card ≤ 3 * points (l.take 2).toFinset)).card = 4 :=
  ⟨max_card, by decide +kernel⟩

-- The maximal loss bound is sharp, not just nonvacuous: P(hit)=1/2 and the fixed-size
-- expected positive excess above 1/2 is 1/12.
example :
    ((crossingOrders pop 2 score (1 / 6)).card : ℝ) / (Fintype.card (Fin 4)).factorial = 1 / 2 ∧
    randExp 2 (fun S ↦ loss (sampleMean value S)) / (1 / 6) = 1 / 2 := by
  constructor
  · rw [max_card]; norm_num [Nat.factorial]
  · let L (t : Finset (Fin 4)) : ℚ := max ((points t:ℚ) / 2 - 1 / 2) 0
    have total : (∑ t ∈ pop.powersetCard 2, L t) = 1 / 2 := by decide +revert +kernel
    have val (t) (ht : t ∈ pop.powersetCard 2) : loss (sampleMean value t) = (L t : ℝ) := by
      simp [L, loss, sampleMean, value, points, (mem_powersetCard.mp ht).2]
    unfold randExp; rw [sum_congr rfl val, ← Rat.cast_sum, total]; norm_num [Nat.choose]

-- Nonnegativity matters when extending the sum from crossing orders to every order.
-- The signed linear loss for labels valued 1 and -1 crosses on [0,1] but has mean zero.
example :
    let y := fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1
    (crossingOrders univ 1 (sampleMean y) 1).Nonempty ∧ randExp 1 (sampleMean y) = 0 := by
  intro y
  have mem : [0, 1] ∈ sampleOrders (univ : Finset (Fin 2)) := by
    simp only [sampleOrders, List.mem_toFinset, List.mem_permutations]
    exact List.perm_of_nodup_nodup_toFinset_eq (by decide) univ.nodup_toList
      (by rw [Finset.toList_toFinset]; decide)
  constructor
  · refine ⟨[0, 1], mem_filter.mpr ⟨mem, 1, by decide, ?_⟩⟩
    norm_num [sampleMean, y]
  · rw [randExp_sampleMean y (by decide) (by decide)]
    norm_num [popMean, y, Fin.sum_univ_succ]

-- A full census cannot have a positive running deviation.
example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (y : ι → ℝ) {e : ℝ} (he : 0 < e) :
    crossingOrders (univ : Finset ι) (Fintype.card ι)
      (fun s ↦ |sampleMean y s - popMean y|) e = ∅ := by
  have h := running_mean_deviation y (n := Fintype.card ι) (Fintype.card_pos) le_rfl he
  rw [div_self (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card ι)).ne',
    sub_self, zero_mul, zero_div] at h
  have z := (div_le_iff₀ (by positivity)).mp h
  rw [zero_mul] at z; exact card_eq_zero.mp (by exact_mod_cast (le_antisymm z (Nat.cast_nonneg _)))

-- For the same four labels V_2 = 1/12. The one-sided running-mean bound at e=1/6
-- is 3/4, whereas the two-sided second-moment bound alone would exceed one.
example :
    ((crossingOrders pop 2 (fun t ↦ sampleMean value t - popMean value) (1 / 6)).card : ℝ) /
      24 ≤ 3 / 4 := by
  have H := running_upper_cantelli value (n := 2) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 6)
  have m : popMean value = 1 / 2 := by
    have c : (∑ i : Fin 4, bit i) = 2 := by decide +kernel
    unfold popMean value; rw [← Nat.cast_sum, c]; norm_num
  have v : popVar value = 1 / 3 := by rw [popVar, m]; norm_num [value, bit, Fin.sum_univ_succ]
  dsimp only at H; rw [v] at H; norm_num [Nat.factorial] at H; exact H

end MathlibExtTest.ReverseMaximal
