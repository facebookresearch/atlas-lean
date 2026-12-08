/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.MultilayerPageRank
import Mathlib.Analysis.Matrix.Normed

/-!
# Tests for multilayer PageRank centralities

Corollaries of `multicens_convergence` on a two-gene, two-tissue network with
within-layer matrix `(1 / 2) • 1`, no between-layer edges, and damping `1 / 2`:
each of the seven centrality equations is exercised — versatility, local,
per-layer local (second layer), global (from the local witness), layer-specific
(from the per-layer witness), local-set (for the query set `{0}`), and
query-set (for all query genes, from the local-set witness) — with the damping
constants computed, plus convergence of the versatility iteration from zero.

Source: T. Kumar, R. Sethuraman, S. Mitra, B. Ravindran, M. Narayanan,
"MultiCens: Multilayer network centrality measures to uncover molecular
mediators of tissue-tissue communication", PLoS Computational Biology (2023),
Methods Eqs. 1-10, Lemmas 1-4 and Theorem 1 (convergence),
https://doi.org/10.1371/journal.pcbi.1011022.
-/

namespace DomainsTest.Biology.MultilayerPageRank

open WantedExt.Biology.MultilayerPageRankWanted

open scoped Topology Matrix ENNReal NNReal

section TestSpectral

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private noncomputable def testA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1/2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)

private def testC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 0

private theorem testA_nonneg : ∀ x y : Fin 2 × Fin 2, 0 ≤ testA x y := by
  intro x y
  simp only [testA, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs with h
  · positivity
  · positivity

private theorem testC_nonneg : ∀ x y : Fin 2 × Fin 2, 0 ≤ testC x y := by
  intro x y
  simp [testC]

private theorem testA_block :
    ∀ x y : Fin 2 × Fin 2, x.2 ≠ y.2 → testA x y = 0 := by
  intro x y hne
  have hxy : x ≠ y := fun h => hne (congrArg Prod.snd h)
  simp only [testA, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs with h
  · exact absurd h hxy
  · norm_num

private theorem testC_block :
    ∀ x y : Fin 2 × Fin 2, x.2 = y.2 → testC x y = 0 := by
  intro x y _
  simp [testC]

private theorem test_spectral : matrixSpectralRadius (testA + testC) ≤ 1 := by
  simp only [testA, testC, add_zero]
  simp only [matrixSpectralRadius]
  have hmap : (((1/2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).map
        (algebraMap ℝ ℂ))
      = ((algebraMap ℝ ℂ) (1/2)
        • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs with h
    · simp
    · simp
  rw [hmap]
  have hc : ‖(algebraMap ℝ ℂ) (1/2)‖₊ = (1/2 : ℝ≥0) := by
    have e : (algebraMap ℝ ℂ) (1/2) = ((1/2 : ℝ) : ℂ) := rfl
    rw [e]
    have hnorm : ‖((1/2 : ℝ) : ℂ)‖ = |(1/2 : ℝ)| :=
      RCLike.norm_ofReal (1/2)
    apply Subtype.ext
    change ‖((1/2 : ℝ) : ℂ)‖ = ((1/2 : ℝ≥0) : ℝ)
    rw [hnorm]
    norm_num
  have hX : ‖((algebraMap ℝ ℂ) (1/2)
      • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))‖₊
      = (1/2 : ℝ≥0) := by
    rw [nnNorm_smul, nnNorm_one, mul_one]
    exact hc
  calc spectralRadius ℂ ((algebraMap ℝ ℂ) (1/2)
          • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        ≤ ‖((algebraMap ℝ ℂ) (1/2)
          • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))‖₊ :=
          spectralRadius_le_nnNorm _
      _ ≤ 1 := by
          rw [hX, ← ENNReal.coe_one]
          exact ENNReal.coe_le_coe.mpr (by norm_num)

private theorem main7 :
    (∃! x : Fin 2 × Fin 2 → ℝ,
      (x = (1/2 : ℝ) • ((testA + testC) *ᵥ x) +
        (((1 - 1/2) / ((2 * 2 : ℕ) : ℝ)) • allOnesVec 2 2)) ∧
      (∀ y0 : Fin 2 × Fin 2 → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => (1/2 : ℝ) • ((testA + testC) *ᵥ y) +
          (((1 - 1/2) / ((2 * 2 : ℕ) : ℝ)) • allOnesVec 2 2))^[k] y0)
        Filter.atTop (𝓝 x))) ∧
    (∃! l : Fin 2 × Fin 2 → ℝ,
      (l = (1/2 : ℝ) • (testA *ᵥ l) +
        (((1 - 1/2) / ((2 : ℕ) : ℝ)) • allOnesVec 2 2)) ∧
      (∀ y0 : Fin 2 × Fin 2 → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => (1/2 : ℝ) • (testA *ᵥ y) +
          (((1 - 1/2) / ((2 : ℕ) : ℝ)) • allOnesVec 2 2))^[k] y0)
        Filter.atTop (𝓝 l))) ∧
    (∀ i : Fin 2, ∃! li : Fin 2 × Fin 2 → ℝ,
      (li = (1/2 : ℝ) • ((colBlockZero 2 2 testA i) *ᵥ li) +
        (((1 - 1/2) / ((2 : ℕ) : ℝ)) • layerIndicator 2 2 i)) ∧
      (∀ y0 : Fin 2 × Fin 2 → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => (1/2 : ℝ) • ((colBlockZero 2 2 testA i) *ᵥ y) +
          (((1 - 1/2) / ((2 : ℕ) : ℝ)) • layerIndicator 2 2 i))^[k] y0)
        Filter.atTop (𝓝 li))) ∧
    (∀ l : Fin 2 × Fin 2 → ℝ,
      l = (1/2 : ℝ) • (testA *ᵥ l) +
        (((1 - 1/2) / ((2 : ℕ) : ℝ)) • allOnesVec 2 2) →
      ∃! g : Fin 2 × Fin 2 → ℝ,
        (g = (1/2 : ℝ) • (((testA + testC) *ᵥ g) + (testC *ᵥ l)) +
          (((1 - 1/2) / ((2 * 2 : ℕ) : ℝ)) • allOnesVec 2 2)) ∧
        (∀ y0 : Fin 2 × Fin 2 → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => (1/2 : ℝ) • (((testA + testC) *ᵥ y) +
            (testC *ᵥ l)) +
            (((1 - 1/2) / ((2 * 2 : ℕ) : ℝ)) • allOnesVec 2 2))^[k] y0)
          Filter.atTop (𝓝 g))) ∧
    (∀ (i : Fin 2) (li : Fin 2 × Fin 2 → ℝ),
      li = (1/2 : ℝ) • ((colBlockZero 2 2 testA i) *ᵥ li) +
        (((1 - 1/2) / ((2 : ℕ) : ℝ)) • layerIndicator 2 2 i) →
      ∃! gi : Fin 2 × Fin 2 → ℝ,
        (gi = (1/2 : ℝ) • (((testA + testC) *ᵥ gi) + (testC *ᵥ li)) +
          (((1 - 1/2) / ((2 * 2 : ℕ) : ℝ)) • layerIndicator 2 2 i)) ∧
        (∀ y0 : Fin 2 × Fin 2 → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => (1/2 : ℝ) • (((testA + testC) *ᵥ y) +
            (testC *ᵥ li)) +
            (((1 - 1/2) / ((2 * 2 : ℕ) : ℝ)) • layerIndicator 2 2 i))^[k] y0)
          Filter.atTop (𝓝 gi))) ∧
    (∀ (i : Fin 2) (Q : Finset (Fin 2)), ∃! s : Fin 2 × Fin 2 → ℝ,
      (s = (1/2 : ℝ) • ((colBlockZero 2 2 testA i) *ᵥ s) +
        (((1 - 1/2) / ((2 : ℕ) : ℝ)) • queryIndicator 2 2 i Q)) ∧
      (∀ y0 : Fin 2 × Fin 2 → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => (1/2 : ℝ) • ((colBlockZero 2 2 testA i) *ᵥ y) +
          (((1 - 1/2) / ((2 : ℕ) : ℝ)) • queryIndicator 2 2 i Q))^[k] y0)
        Filter.atTop (𝓝 s))) ∧
    (∀ (i : Fin 2) (Q : Finset (Fin 2)) (s : Fin 2 × Fin 2 → ℝ),
      s = (1/2 : ℝ) • ((colBlockZero 2 2 testA i) *ᵥ s) +
        (((1 - 1/2) / ((2 : ℕ) : ℝ)) • queryIndicator 2 2 i Q) →
      ∃! q : Fin 2 × Fin 2 → ℝ,
        (q = (1/2 : ℝ) • (((testA + testC) *ᵥ q) + (testC *ᵥ s)) +
          (((1 - 1/2) / ((2 * 2 : ℕ) : ℝ)) • queryIndicator 2 2 i Q)) ∧
        (∀ y0 : Fin 2 × Fin 2 → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => (1/2 : ℝ) • (((testA + testC) *ᵥ y) +
            (testC *ᵥ s)) +
            (((1 - 1/2) / ((2 * 2 : ℕ) : ℝ)) • queryIndicator 2 2 i Q))^[k] y0)
          Filter.atTop (𝓝 q))) :=
  multicens_convergence 2 2 (by norm_num) (by norm_num) testA testC
    testA_nonneg testC_nonneg testA_block testC_block test_spectral
    (1/2 : ℝ) (by norm_num) (by norm_num)

/-- Versatility on the two-gene two-tissue network: the damping constant is `1/8`. -/
example : ∃ x : Fin 2 × Fin 2 → ℝ,
    x = (1/2 : ℝ) • ((testA + testC) *ᵥ x)
      + ((1/8 : ℝ) • allOnesVec 2 2) := by
  obtain ⟨hvers, _, _, _, _, _, _⟩ := main7
  obtain ⟨x, ⟨hx, _⟩, _⟩ := hvers
  refine ⟨x, ?_⟩
  have hscalar : ((1 - 1/2) / (((2 * 2 : ℕ)) : ℝ)) = (1/8 : ℝ) := by norm_num
  rw [hscalar] at hx
  exact hx

/-- Local centrality on the two-gene two-tissue network: the constant is `1/4`. -/
example : ∃ l : Fin 2 × Fin 2 → ℝ,
    l = (1/2 : ℝ) • (testA *ᵥ l) + ((1/4 : ℝ) • allOnesVec 2 2) := by
  obtain ⟨_, hloc, _, _, _, _, _⟩ := main7
  obtain ⟨l, ⟨hl, _⟩, _⟩ := hloc
  refine ⟨l, ?_⟩
  have hscalar : ((1 - 1/2) / ((2 : ℕ) : ℝ)) = (1/4 : ℝ) := by norm_num
  rw [hscalar] at hl
  exact hl

/-- Per-layer local centrality for the second layer. -/
example : ∃ li : Fin 2 × Fin 2 → ℝ,
    li = (1/2 : ℝ) • ((colBlockZero 2 2 testA 1) *ᵥ li)
      + ((1/4 : ℝ) • layerIndicator 2 2 1) := by
  obtain ⟨_, _, hper, _, _, _, _⟩ := main7
  obtain ⟨li, ⟨hli, _⟩, _⟩ := hper 1
  refine ⟨li, ?_⟩
  have hscalar : ((1 - 1/2) / ((2 : ℕ) : ℝ)) = (1/4 : ℝ) := by norm_num
  rw [hscalar] at hli
  exact hli

/-- Global centrality, from the local-centrality witness. -/
example : ∃ (l g : Fin 2 × Fin 2 → ℝ),
    g = (1/2 : ℝ) • (((testA + testC) *ᵥ g) + (testC *ᵥ l))
      + ((1/8 : ℝ) • allOnesVec 2 2) := by
  obtain ⟨_, hloc, _, hglob, _, _, _⟩ := main7
  obtain ⟨l, ⟨hl, _⟩, _⟩ := hloc
  obtain ⟨g, ⟨hg, _⟩, _⟩ := hglob l hl
  refine ⟨l, g, ?_⟩
  have hscalar : ((1 - 1/2) / (((2 * 2 : ℕ)) : ℝ)) = (1/8 : ℝ) := by norm_num
  rw [hscalar] at hg
  exact hg

/-- Layer-specific centrality for the second layer, from the per-layer witness. -/
example : ∃ (li gi : Fin 2 × Fin 2 → ℝ),
    gi = (1/2 : ℝ) • (((testA + testC) *ᵥ gi) + (testC *ᵥ li))
      + ((1/8 : ℝ) • layerIndicator 2 2 1) := by
  obtain ⟨_, _, hper, _, hlayer, _, _⟩ := main7
  obtain ⟨li, ⟨hli, _⟩, _⟩ := hper 1
  obtain ⟨gi, ⟨hgi, _⟩, _⟩ := hlayer 1 li hli
  refine ⟨li, gi, ?_⟩
  have hscalar : ((1 - 1/2) / (((2 * 2 : ℕ)) : ℝ)) = (1/8 : ℝ) := by norm_num
  rw [hscalar] at hgi
  exact hgi

/-- Local-set centrality for the query set `{0}` in the first layer. -/
example : ∃ s : Fin 2 × Fin 2 → ℝ,
    s = (1/2 : ℝ) • ((colBlockZero 2 2 testA 0) *ᵥ s)
      + ((1/4 : ℝ) • queryIndicator 2 2 0 {0}) := by
  obtain ⟨_, _, _, _, _, hlocalset, _⟩ := main7
  obtain ⟨s, ⟨hs, _⟩, _⟩ := hlocalset 0 {0}
  refine ⟨s, ?_⟩
  have hscalar : ((1 - 1/2) / ((2 : ℕ) : ℝ)) = (1/4 : ℝ) := by norm_num
  rw [hscalar] at hs
  exact hs

/-- Query-set centrality for all query genes, from the local-set witness. -/
example : ∃ (s q : Fin 2 × Fin 2 → ℝ),
    q = (1/2 : ℝ) • (((testA + testC) *ᵥ q) + (testC *ᵥ s))
      + ((1/8 : ℝ) • queryIndicator 2 2 0 Finset.univ) := by
  obtain ⟨_, _, _, _, _, hlocalset, hquery⟩ := main7
  obtain ⟨s, ⟨hs, _⟩, _⟩ := hlocalset 0 Finset.univ
  obtain ⟨q, ⟨hq, _⟩, _⟩ := hquery 0 Finset.univ s hs
  refine ⟨s, q, ?_⟩
  have hscalar : ((1 - 1/2) / (((2 * 2 : ℕ)) : ℝ)) = (1/8 : ℝ) := by norm_num
  rw [hscalar] at hq
  exact hq

/-- The versatility iteration converges from the zero vector. -/
example : ∃ x : Fin 2 × Fin 2 → ℝ, Filter.Tendsto
    (fun k : ℕ => (fun y => (1/2 : ℝ) • ((testA + testC) *ᵥ y)
      + ((1/8 : ℝ) • allOnesVec 2 2))^[k] 0)
    Filter.atTop (𝓝 x) := by
  obtain ⟨hvers, _, _, _, _, _, _⟩ := main7
  obtain ⟨x, ⟨_, hxlim⟩, _⟩ := hvers
  refine ⟨x, ?_⟩
  have h := hxlim 0
  have hscalar : ((1 - 1/2) / (((2 * 2 : ℕ)) : ℝ)) = (1/8 : ℝ) := by norm_num
  rw [hscalar] at h
  exact h

end TestSpectral

end DomainsTest.Biology.MultilayerPageRank
