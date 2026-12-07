/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.MotifCumulantResumming
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tests for motif-cumulant resummation

A two-unit network with one self-connection has nonzero chain and two-branch cumulants.
The positive and negative stable couplings exercise moment-series summability, the moment
expansion of the covariance, and the cumulant resummation with a positive baseline spectrum.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section II, Equations (1)–(4);
Section III, Equations (5)–(8) and Theorem III.1; Theorem V.1 for the explicit convergence
conditions; Appendix D for the cumulant recursions.
https://doi.org/10.48550/arXiv.1212.4239.
-/

@[expose] public section

namespace DomainsTest.Biology.MotifCumulantResumming

open WantedExt.Biology.MotifCumulantResummingWanted
open scoped BigOperators Matrix

private def adjacency : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i => if i = 0 then 1 else 0

private noncomputable def chain (n : ℕ) : ℝ := (1 / 4) ^ n

private noncomputable def branch (n m : ℕ) : ℝ := (1 / 4) ^ (n + m)

private theorem adjacency_pow (n : ℕ) : adjacency ^ (n + 1) = adjacency := by
  simp [adjacency, Matrix.diagonal_pow]

private theorem adjacency_transpose : adjacencyᵀ = adjacency := by simp [adjacency]

private theorem adjacency_mul : adjacency * adjacency = adjacency := by
  simpa [pow_two] using adjacency_pow 1

private theorem moment_chain (n : ℕ) : motifMoment adjacency (n + 1) 0 =
    1 / (2 : ℝ) ^ (n + 2) := by
  simp only [motifMoment, adjacency_pow, pow_zero, Matrix.mul_one]
  norm_num [adjacency, Matrix.diagonal_apply, Fin.sum_univ_two]

private theorem moment_branch (n m : ℕ) : motifMoment adjacency (n + 1) (m + 1) =
    1 / (2 : ℝ) ^ (n + 1 + (m + 1) + 1) := by
  simp only [motifMoment, adjacency_transpose, adjacency_pow, adjacency_mul]
  norm_num [adjacency, Matrix.diagonal_apply, Fin.sum_univ_two]

private theorem block_product (n : ℕ) (c : Composition n) :
    (c.blocks.map chain).prod = (1 / 4 : ℝ) ^ n := by
  rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, chain]
  rw [Finset.prod_pow_eq_pow_sum, c.sum_blocksFun]

private theorem chain_composition (n : ℕ) :
    (∑ c : Composition (n + 1), (c.blocks.map chain).prod) =
      1 / (2 : ℝ) ^ (n + 2) := by
  simp_rw [block_product]
  simp only [Finset.sum_const, Finset.card_univ, composition_card, Nat.add_sub_cancel,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ, ← mul_assoc, ← mul_pow, ← one_div_pow, pow_add]
  norm_num

private theorem cumulants : IsMotifCumulant adjacency chain branch := by
  constructor
  · intro n
    rw [moment_chain, chain_composition]
  · intro n m
    have he (c : Composition (n + 1)) (d : Composition (m + 1)) :
        (c.blocks.tail.map chain).prod *
          (branch (c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩)
            (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩) +
              chain (c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩) *
                chain (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩)) *
                  (d.blocks.tail.map chain).prod =
          2 * (c.blocks.map chain).prod * (d.blocks.map chain).prod := by
      rcases c with ⟨l, hc, hs⟩
      cases l with
      | nil => simp at hs
      | cons b l =>
        rcases d with ⟨k, hd, ht⟩
        cases k with
        | nil => simp at ht
        | cons e k =>
          change (l.map chain).prod * (branch b e + chain b * chain e) *
            (k.map chain).prod =
              2 * (chain b * (l.map chain).prod) * (chain e * (k.map chain).prod)
          simp only [branch, chain, pow_add]
          ring
    change motifMoment adjacency (n + 1) (m + 1) = _
    simp_rw [he, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, chain_composition, chain_composition, moment_branch]
    field_simp
    rw [← pow_add]
    have he : n + 2 + (m + 2) = n + 1 + (m + 1) + 1 + 1 := by omega
    rw [he, pow_succ]

private theorem chain_hasSum (g : ℝ) (hg : |g / 4| < 1) :
    HasSum (fun n : ℕ => g ^ (n + 1) * chain (n + 1)) ((g / 4) / (1 - g / 4)) := by
  have hs := (hasSum_geometric_of_abs_lt_one hg).mul_left (g / 4)
  refine hs.congr_fun fun n => ?_
  simp only [chain, div_eq_mul_inv, pow_succ]
  ring

private theorem branch_hasSum (g : ℝ) (hg : |g / 4| < 1) :
    HasSum (fun p : ℕ × ℕ => g ^ (p.1 + 1 + (p.2 + 1)) *
      branch (p.1 + 1) (p.2 + 1)) (((g / 4) / (1 - g / 4)) ^ 2) := by
  have hs := chain_hasSum g hg
  have hh := hs.mul hs (summable_mul_of_summable_norm hs.summable.norm hs.summable.norm)
  rw [← pow_two] at hh
  refine hh.congr_fun fun p => ?_
  simp only [branch, chain, pow_add]
  ring

private theorem stable (t : ℝ) (ht : |t| < 1) :
    spectralRadius ℂ ((t • adjacency).map Complex.ofReal) < 1 := by
  let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  have hn : ‖(t • adjacency).map Complex.ofReal‖₊ = ‖t‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    simp [adjacency, Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Finset.univ_fin2, Complex.nnNorm_real]
  refine (spectralRadius_le_nnNorm (𝕜 := ℂ) _).trans_lt ?_
  rw [hn]
  have he : ‖t‖ < 1 := by simpa only [Real.norm_eq_abs] using ht
  exact_mod_cast he

private noncomputable def covariance (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - t • adjacency)⁻¹ * ((3 : ℝ) • 1) * (1 - t • adjacencyᵀ)⁻¹

private theorem network_result (g : ℝ) (hstable : |g / 2| < 1)
    (hgeo : |g / 4| < 1) (hsmall : |(g / 4) / (1 - g / 4)| < 1) :
    Summable (fun p : ℕ × ℕ => g ^ (p.1 + p.2) * motifMoment adjacency p.1 p.2) ∧
    meanEntries (covariance (g / 2)) / 3 = (1 / 2 : ℝ) *
      (∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * motifMoment adjacency p.1 p.2) ∧
    meanEntries (covariance (g / 2)) / 3 = (1 / 2 : ℝ) *
      ((1 - (g / 4) / (1 - g / 4))⁻¹) ^ 2 *
        (1 + ((g / 4) / (1 - g / 4)) ^ 2) := by
  have hc := chain_hasSum g hgeo
  have hb := branch_hasSum g hgeo
  have h := meanCoherence_eq_motifCumulantResummation 2 (by omega) adjacency
    (covariance (g / 2)) (g / 2) 1 3 g chain branch
    (by
      intro i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i = 0 <;> simp [adjacency, hi]
      · simp [adjacency, hij])
    (by norm_num) (by norm_num; ring) (by simpa using stable (g / 2) hstable)
    (by simp [covariance]) cumulants hc.summable hb.summable (by rwa [hc.tsum_eq])
  simpa only [Nat.cast_ofNat, hc.tsum_eq, hb.tsum_eq] using h

example :
    Summable (fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ (p.1 + p.2) *
      motifMoment adjacency p.1 p.2) ∧
    (∑' p : ℕ × ℕ, (1 / 2 : ℝ) ^ (p.1 + p.2) * motifMoment adjacency p.1 p.2) =
      25 / 18 ∧ meanEntries (covariance (1 / 4)) / 3 = 25 / 36 := by
  have h := network_result (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨h.1, by linarith [h.2.1, h.2.2], h.2.2⟩

example :
    Summable (fun p : ℕ × ℕ => (-1 / 2 : ℝ) ^ (p.1 + p.2) *
      motifMoment adjacency p.1 p.2) ∧
    (∑' p : ℕ × ℕ, (-1 / 2 : ℝ) ^ (p.1 + p.2) * motifMoment adjacency p.1 p.2) =
      41 / 50 ∧ meanEntries (covariance (-1 / 4)) / 3 = 41 / 100 := by
  simp only [neg_div]
  have h := network_result (-1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨h.1, by linarith [h.2.1, h.2.2], h.2.2⟩

end DomainsTest.Biology.MotifCumulantResumming
