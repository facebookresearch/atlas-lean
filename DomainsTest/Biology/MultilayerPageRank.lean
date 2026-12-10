/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.MultilayerPageRank
import Mathlib.Analysis.Matrix.Normed

/-!
# Tests for multilayer PageRank centralities

Corollaries of `multicens_convergence` on a two-gene, two-tissue network with
weight `1 / 2` between distinct genes in each tissue and between tissues for
each gene, and damping `1 / 2`. The supra-adjacency matrix is row stochastic:
each of the seven centrality equations is exercised — versatility, local,
per-layer local (second layer), global (from the local witness), layer-specific
(from the per-layer witness), local-set (for the query set `{0}`), and
query-set (for `{0}`, from the local-set witness) — with the damping constants
computed. The global solution is identified as the constant vector `5 / 12`,
with convergence from every starting vector, and the versatility iteration
also converges from zero.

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
  fun x y => if x.2 = y.2 ∧ x.1 ≠ y.1 then 1/2 else 0

private noncomputable def testC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then 1/2 else 0

private theorem testA_nonneg : ∀ x y : Fin 2 × Fin 2, 0 ≤ testA x y := by
  intro x y
  simp only [testA]
  split_ifs <;> positivity

private theorem testC_nonneg : ∀ x y : Fin 2 × Fin 2, 0 ≤ testC x y := by
  intro x y
  simp only [testC]
  split_ifs <;> positivity

private theorem testA_block :
    ∀ x y : Fin 2 × Fin 2, x.2 ≠ y.2 → testA x y = 0 := by
  intro x y hne
  simp [testA, hne]

private theorem testC_block :
    ∀ x y : Fin 2 × Fin 2, x.2 = y.2 → testC x y = 0 := by
  intro x y heq
  simp [testC, heq]

private theorem test_spectral : matrixSpectralRadius (testA + testC) ≤ 1 := by
  have hrow : ∀ x : Fin 2 × Fin 2,
      ∑ y, ‖((testA + testC).map (algebraMap ℝ ℂ)) x y‖₊ = 1 := by
    intro ⟨g, t⟩
    fin_cases g <;> fin_cases t <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.add_apply, testA, testC]
  have hnorm : ‖(testA + testC).map (algebraMap ℝ ℂ)‖₊ = 1 := by
    rw [Matrix.linfty_opNNNorm_def]
    simp_rw [hrow]
    exact Finset.sup_const
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2 × Fin 2)).Nonempty) (1 : ℝ≥0)
  calc matrixSpectralRadius (testA + testC)
      ≤ ‖(testA + testC).map (algebraMap ℝ ℂ)‖₊ := spectralRadius_le_nnNorm _
    _ = 1 := by rw [hnorm, ENNReal.coe_one]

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

/-- Query-set centrality for `{0}`, from the local-set witness. -/
example : ∃ (s q : Fin 2 × Fin 2 → ℝ),
    q = (1/2 : ℝ) • (((testA + testC) *ᵥ q) + (testC *ᵥ s))
      + ((1/8 : ℝ) • queryIndicator 2 2 0 {0}) := by
  obtain ⟨_, _, _, _, _, hlocalset, hquery⟩ := main7
  obtain ⟨s, ⟨hs, _⟩, _⟩ := hlocalset 0 {0}
  obtain ⟨q, ⟨hq, _⟩, _⟩ := hquery 0 {0} s hs
  refine ⟨s, q, ?_⟩
  have hscalar : ((1 - 1/2) / (((2 * 2 : ℕ)) : ℝ)) = (1/8 : ℝ) := by norm_num
  rw [hscalar] at hq
  exact hq

/-- The global solution is `5/12` at every node, with convergence and uniqueness. -/
public theorem global_solution :
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      fun x y => if x.2 = y.2 ∧ x.1 ≠ y.1 then 1/2 else 0
    let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then 1/2 else 0
    (∀ y0 : Fin 2 × Fin 2 → ℝ, Filter.Tendsto
      (fun k : ℕ => (fun y => (1/2 : ℝ) • (((A + C) *ᵥ y) +
        (C *ᵥ (fun _ => (1/3 : ℝ)))) +
        ((1/8 : ℝ) • allOnesVec 2 2))^[k] y0)
      Filter.atTop (𝓝 (fun _ => (5/12 : ℝ)))) ∧
    (∀ g : Fin 2 × Fin 2 → ℝ,
      g = (1/2 : ℝ) • (((A + C) *ᵥ g) +
        (C *ᵥ (fun _ => (1/3 : ℝ)))) +
        ((1/8 : ℝ) • allOnesVec 2 2) → g = fun _ => (5/12 : ℝ)) := by
  dsimp only
  have hl : (fun _ : Fin 2 × Fin 2 => (1/3 : ℝ)) =
      (1/2 : ℝ) • (testA *ᵥ (fun _ => (1/3 : ℝ))) +
        (((1 - 1/2) / ((2 : ℕ) : ℝ)) • allOnesVec 2 2) := by
    ext ⟨g, t⟩
    fin_cases g <;> fin_cases t <;>
      norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, testA, allOnesVec]
  let F : (Fin 2 × Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) := fun y =>
    (1/2 : ℝ) • (((testA + testC) *ᵥ y) +
      (testC *ᵥ (fun _ => (1/3 : ℝ)))) + ((1/8 : ℝ) • allOnesVec 2 2)
  have hfix : F (fun _ => (5/12 : ℝ)) = fun _ => (5/12 : ℝ) := by
    ext ⟨g, t⟩
    fin_cases g <;> fin_cases t <;>
      norm_num [F, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.add_apply, testA, testC, allOnesVec]
  obtain ⟨_, _, _, hglob, _, _, _⟩ := main7
  obtain ⟨g, ⟨_, hlim⟩, _⟩ := hglob (fun _ => (1/3 : ℝ)) hl
  have hscalar : ((1 - 1/2) / (((2 * 2 : ℕ)) : ℝ)) = (1/8 : ℝ) := by norm_num
  rw [hscalar] at hlim
  change ∀ y0, Filter.Tendsto (fun k : ℕ => F^[k] y0) Filter.atTop (𝓝 g) at hlim
  have hconst : Filter.Tendsto (fun k : ℕ => F^[k] (fun _ => (5/12 : ℝ)))
      Filter.atTop (𝓝 (fun _ => (5/12 : ℝ))) := by
    simpa only [Function.iterate_fixed hfix] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ =>
        (fun _ : Fin 2 × Fin 2 => (5/12 : ℝ))) Filter.atTop
        (𝓝 (fun _ => (5/12 : ℝ))))
  have hg : g = fun _ => (5/12 : ℝ) := tendsto_nhds_unique (hlim _) hconst
  rw [hg] at hlim
  refine ⟨hlim, ?_⟩
  intro y hy
  have hyfix : F y = y := hy.symm
  have hyconst : Filter.Tendsto (fun k : ℕ => F^[k] y) Filter.atTop (𝓝 y) := by
    simpa only [Function.iterate_fixed hyfix] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => y) Filter.atTop (𝓝 y))
  exact tendsto_nhds_unique hyconst (hlim y)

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
