/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AdditiveEnergySmallDoubling
import Mathlib.Tactic.NormNum

/-!
# Tests for the additive energy to small-doubling bridge
-/

namespace MathlibExtTest.Combinatorics.AdditiveEnergySmallDoubling

open scoped Pointwise
open MathlibExt.Combinatorics.AdditiveEnergySmallDoublingWanted

private def A : Finset (ZMod 7) := {0, 1, 2}

private lemma hAcard : A.card = 3 := by decide

private lemma hAsum : (A + A).card = 5 := by decide

private lemma hAdiff : (A - A).card = 5 := by decide

private lemma hAenergy : Finset.addEnergy A A = 19 := by decide

private lemma hAnonempty : A.Nonempty := ⟨0, by decide⟩

-- The Cauchy–Schwarz sum bound on `{0, 1, 2}`: `3 ^ 4 / 5 ≤ E₊(A)`.
private theorem add_cs_sum : ((3 : ℝ) ^ 4 / 5 : ℝ) ≤ (Finset.addEnergy A A : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hadd, _⟩ := additive_energy_small_doubling_bridge.{0, 0}
  obtain ⟨hsum, _, _⟩ := hadd (ZMod 7) A 2 hAnonempty (by norm_num)
  rw [hAcard, hAsum] at hsum
  simpa using hsum

-- The Cauchy–Schwarz difference bound on `{0, 1, 2}`: `3 ^ 4 / 5 ≤ E₊(A)`.
private theorem add_cs_diff : ((3 : ℝ) ^ 4 / 5 : ℝ) ≤ (Finset.addEnergy A A : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hadd, _⟩ := additive_energy_small_doubling_bridge.{0, 0}
  obtain ⟨_, hdiff, _⟩ := hadd (ZMod 7) A 2 hAnonempty (by norm_num)
  rw [hAcard, hAdiff] at hdiff
  simpa using hdiff

-- Extraction at `K = 2`: positive constants and a dense low-doubling witness.
private theorem add_extraction : ∃ (c₁ C₁ C₂ : ℝ) (A' : Finset (ZMod 7)),
    0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ A' ⊆ A ∧ A'.Nonempty ∧
    c₁ * 2 ^ (-C₁) * 3 ≤ (A'.card : ℝ) ∧
    ((A' - A').card : ℝ) ≤ C₂ * 2 ^ C₂ * (A'.card : ℝ) := by
  obtain ⟨c₁, C₁, C₂, hc₁, hC₁, hC₂, hadd, _⟩ := additive_energy_small_doubling_bridge.{0, 0}
  obtain ⟨_, _, hext⟩ := hadd (ZMod 7) A 2 hAnonempty (by norm_num)
  obtain ⟨A', hsub, hne, hsize, hd, _⟩ := hext (by rw [hAcard, hAenergy]; norm_num)
  rw [hAcard] at hsize
  refine ⟨c₁, C₁, C₂, A', hc₁, hC₁, hC₂, hsub, hne, ?_, hd⟩
  simpa using hsize

-- The iterated sumset bound at `k = l = 1` on a nonempty extracted witness.
private theorem add_iterated : ∃ (c₁ C₁ C₂ : ℝ) (A' : Finset (ZMod 7)),
    0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ A' ⊆ A ∧ A'.Nonempty ∧
    (((1 • A') - (1 • A')).card : ℝ) ≤ (C₂ * 2 ^ C₂) ^ (1 + 1) * (A'.card : ℝ) := by
  obtain ⟨c₁, C₁, C₂, hc₁, hC₁, hC₂, hadd, _⟩ := additive_energy_small_doubling_bridge.{0, 0}
  obtain ⟨_, _, hext⟩ := hadd (ZMod 7) A 2 hAnonempty (by norm_num)
  obtain ⟨A', hsub, hne, _, _, hiter⟩ := hext (by rw [hAcard, hAenergy]; norm_num)
  exact ⟨c₁, C₁, C₂, A', hc₁, hC₁, hC₂, hsub, hne, hiter 1 1⟩

private def M : Finset (Multiplicative (ZMod 7)) :=
  {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2}

private lemma hMcard : M.card = 3 := by decide

private lemma hMprod : (M * M).card = 5 := by decide

private lemma hMquot : (M / M).card = 5 := by decide

private lemma hMenergy : Finset.mulEnergy M M = 19 := by decide

private lemma hMnonempty : M.Nonempty := ⟨Multiplicative.ofAdd 0, by decide⟩

-- The Cauchy–Schwarz product bound on the three-element multiplicative set.
private theorem mul_cs_prod : ((3 : ℝ) ^ 4 / 5 : ℝ) ≤ (Finset.mulEnergy M M : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, hmul⟩ := additive_energy_small_doubling_bridge.{0, 0}
  obtain ⟨hprod, _, _⟩ := hmul (Multiplicative (ZMod 7)) M 2 hMnonempty (by norm_num)
  rw [hMcard, hMprod] at hprod
  simpa using hprod

-- The Cauchy–Schwarz quotient bound on the three-element multiplicative set.
private theorem mul_cs_quot : ((3 : ℝ) ^ 4 / 5 : ℝ) ≤ (Finset.mulEnergy M M : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, hmul⟩ := additive_energy_small_doubling_bridge.{0, 0}
  obtain ⟨_, hquot, _⟩ := hmul (Multiplicative (ZMod 7)) M 2 hMnonempty (by norm_num)
  rw [hMcard, hMquot] at hquot
  simpa using hquot

-- Multiplicative extraction at `K = 2`: positive constants and a dense witness.
private theorem mul_extraction : ∃ (c₁ C₁ C₂ : ℝ) (M' : Finset (Multiplicative (ZMod 7))),
    0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ M' ⊆ M ∧ M'.Nonempty ∧
    c₁ * 2 ^ (-C₁) * 3 ≤ (M'.card : ℝ) ∧
    ((M' / M').card : ℝ) ≤ C₂ * 2 ^ C₂ * (M'.card : ℝ) := by
  obtain ⟨c₁, C₁, C₂, hc₁, hC₁, hC₂, _, hmul⟩ := additive_energy_small_doubling_bridge.{0, 0}
  obtain ⟨_, _, hext⟩ := hmul (Multiplicative (ZMod 7)) M 2 hMnonempty (by norm_num)
  obtain ⟨M', hsub, hne, hsize, hd, _⟩ := hext (by rw [hMcard, hMenergy]; norm_num)
  rw [hMcard] at hsize
  refine ⟨c₁, C₁, C₂, M', hc₁, hC₁, hC₂, hsub, hne, ?_, hd⟩
  simpa using hsize

-- The iterated product bound at `k = l = 1` on a nonempty extracted witness.
private theorem mul_iterated : ∃ (c₁ C₁ C₂ : ℝ) (M' : Finset (Multiplicative (ZMod 7))),
    0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ M' ⊆ M ∧ M'.Nonempty ∧
    (((M' ^ 1) / (M' ^ 1)).card : ℝ) ≤ (C₂ * 2 ^ C₂) ^ (1 + 1) * (M'.card : ℝ) := by
  obtain ⟨c₁, C₁, C₂, hc₁, hC₁, hC₂, _, hmul⟩ := additive_energy_small_doubling_bridge.{0, 0}
  obtain ⟨_, _, hext⟩ := hmul (Multiplicative (ZMod 7)) M 2 hMnonempty (by norm_num)
  obtain ⟨M', hsub, hne, _, _, hiter⟩ := hext (by rw [hMcard, hMenergy]; norm_num)
  exact ⟨c₁, C₁, C₂, M', hc₁, hC₁, hC₂, hsub, hne, hiter 1 1⟩

end MathlibExtTest.Combinatorics.AdditiveEnergySmallDoubling
