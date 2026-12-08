/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.EmpiricalBayesSites
import Mathlib.Tactic.NormNum

/-!
# Tests for empirical Bayes identification of positively selected sites

On a tree with one leaf every site likelihood is the frequency of the leaf's codon, whatever the
ratio `ω`, so the data carry no information about the classes:

* the NEB posterior class probabilities are the class proportions, and under M2a the NEB
  posterior probability of `ω > 1` is the proportion `1 - p₀ - p₁` of the positively selected
  class; under M1a it is `0`, as M1a has no such class (`nebSelectedProb_eq_zero`);
* every parameter vector of M2a is a maximum-likelihood estimate (`IsSiteModelMLE` is
  satisfiable);
* on a grid of two parameter vectors of M2a with equal prior weights the BEB weights are `1/2`
  each, and the BEB posterior probability of `ω > 1` and posterior mean of `ω` are the averages of
  the NEB values;
* the likelihood ratio test of M1a against M2a rejects at no level below `1`, so no site is
  identified, although its BEB posterior probability of `ω > 1` exceeds the cutoff `1/4`.
-/

namespace DomainsTest.Biology.Phylogenetics.EmpiricalBayesSites

open Finset
open Domains.Biology.Phylogenetics.EmpiricalBayesSites
open Domains.Biology.Phylogenetics.SiteModelLRT
open MathlibExt.Probability.Statistics.NestedMixtureLRT (mixtureLik mixtureLogLik)
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)

-- Two codon states, `AAA` and `AAG` (both lysine), of frequency `1/2`, on a tree with one leaf.
private noncomputable def leafData : CodonModelData Unit (Fin 2) ℕ :=
  ⟨.leaf (), fun _ => 1 / 2, ![![0, 0, 0], ![0, 0, 2]], fun _ => 0, 1⟩

-- On a tree with one leaf the codon site likelihood is the frequency of the leaf's codon.
private theorem siteLik_leaf (D : CodonModelData Unit (Fin 2) ℕ) (hD : D.tree = .leaf ())
    (ω : ℝ) (x : Unit → Fin 2) : D.siteLik ω x = D.freq (x ()) := by
  rw [CodonModelData.siteLik_eq_sum_prune, hD]
  simp [BranchLengthTree.toTree, Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning.prune,
    Pi.single_apply]

-- So the site likelihood of a site model is the sum of its proportions times that frequency.
private theorem siteModel_siteLik_leaf (M : SiteModel) (D : CodonModelData Unit (Fin 2) ℕ)
    (hD : D.tree = .leaf ()) (θ : Fin M.dim → ℝ) (x : Unit → Fin 2) :
    M.siteLik D θ x = (∑ k, M.prop θ k) * D.freq (x ()) := by
  simp only [SiteModel.siteLik, mixtureLik, siteLik_leaf D hD, sum_mul]

-- Under M2a the proportions sum to `1` for every parameter vector, so every site likelihood is
-- `1/2`.
private theorem m2a_siteLik (θ : Fin 4 → ℝ) (x : Unit → Fin 2) :
    m2a.siteLik leafData θ x = 1 / 2 := by
  rw [siteModel_siteLik_leaf m2a leafData rfl]
  simp [Fin.sum_univ_three, leafData]

private theorem m1a_siteLik (θ : Fin 2 → ℝ) (x : Unit → Fin 2) :
    m1a.siteLik leafData θ x = 1 / 2 := by
  rw [siteModel_siteLik_leaf m1a leafData rfl]
  simp [Fin.sum_univ_two, leafData]

-- The NEB posterior class probabilities of M2a on the tree with one leaf are its proportions.
private theorem nebPosterior_m2a (θ : Fin 4 → ℝ) (x : Unit → Fin 2) (k : Fin 3) :
    nebPosterior m2a leafData θ x k = m2a.prop θ k := by
  rw [nebPosterior, m2a_siteLik, siteLik_leaf leafData rfl]
  simp [leafData]

-- Under M2a, with `ω₀ ≤ 1` and `ω₂ > 1`, the NEB posterior probability of `ω > 1` is the
-- proportion `1 - p₀ - p₁` of the positively selected class.
private theorem nebSelectedProb_m2a {θ : Fin 4 → ℝ} (h2 : θ 2 ≤ 1) (h3 : 1 < θ 3)
    (x : Unit → Fin 2) : nebSelectedProb m2a leafData θ x = 1 - θ 0 - θ 1 := by
  have hf : (univ.filter fun k : Fin 3 => 1 < m2a.omega θ k) = {2} := by
    ext k
    fin_cases k <;> simp [not_lt.2 h2, h3]
  rw [nebSelectedProb, hf, sum_singleton, nebPosterior_m2a]
  rfl

-- A parameter vector of M2a: `p₀ = 1/5`, `p₁ = 3/10`, `ω₀ = 1/2`, `ω₂ = 2`.
private noncomputable def θ₁ : Fin 4 → ℝ := ![1 / 5, 3 / 10, 1 / 2, 2]

-- Another: `p₀ = 1/2`, `p₁ = 1/4`, `ω₀ = 1/2`, `ω₂ = 3`.
private noncomputable def θ₂ : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 2, 3]

/-! ### Naive empirical Bayes -/

-- The NEB posterior probability of `ω > 1` at `θ₁` is `1/2`.
example (x : Unit → Fin 2) : nebSelectedProb m2a leafData θ₁ x = 1 / 2 := by
  rw [nebSelectedProb_m2a (by norm_num [θ₁]) (by norm_num [θ₁])]
  norm_num [θ₁]

-- Under M1a, which has no positively selected class, it is `0`.
example (x : Unit → Fin 2) : nebSelectedProb m1a leafData ![1 / 2, 1 / 2] x = 0 := by
  have hθ : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ m1a.space := by norm_num [m1a]
  exact nebSelectedProb_eq_zero isAdmissible_m1a hθ (not_hasPositiveSelection_m1a hθ) _ _

-- Every parameter vector of M2a is a maximum-likelihood estimate on the tree with one leaf.
example {n : ℕ} (X : Fin n → Unit → Fin 2) : IsSiteModelMLE m2a leafData X θ₁ := by
  refine ⟨⟨trivial, fun _ => by norm_num [leafData], by simp [leafData], by norm_num [leafData]⟩,
    by norm_num [θ₁, m2a], fun h => by rw [m2a_siteLik]; norm_num, ?_⟩
  intro D' θ' _ hshape hfreq _ _ _ _
  have htree : D'.tree = .leaf () := by
    cases ht : D'.tree with
    | leaf l => rfl
    | node a l b r =>
      rw [ht] at hshape
      simp [leafData, treeShape] at hshape
  simp only [SiteModel.logLik, mixtureLogLik]
  refine le_of_eq (sum_congr rfl fun h _ => ?_)
  change Real.log (m2a.siteLik D' θ' (X h)) = Real.log (m2a.siteLik leafData θ₁ (X h))
  rw [siteModel_siteLik_leaf m2a D' htree, siteModel_siteLik_leaf m2a leafData rfl, hfreq]
  simp [Fin.sum_univ_three]

/-! ### Bayes empirical Bayes -/

-- The grid `θ₁, θ₂` with equal prior weights.
private noncomputable def grid : Fin 2 → Fin 4 → ℝ := ![θ₁, θ₂]

private theorem bebWeight_grid {n : ℕ} (X : Fin n → Unit → Fin 2) (g : Fin 2) :
    bebWeight m2a leafData grid (fun _ => 1 / 2) X g = 1 / 2 := by
  have hL : ∀ θ, alignLik m2a leafData θ X = (1 / 2) ^ n := fun θ => by
    simp [alignLik, m2a_siteLik]
  simp only [bebWeight, hL, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

-- The BEB posterior probability of `ω > 1` averages the NEB values `1/2` and `1/4`.
example {n : ℕ} (X : Fin n → Unit → Fin 2) (h : Fin n) :
    bebSelectedProb m2a leafData grid (fun _ => 1 / 2) X h = 3 / 8 := by
  simp only [bebSelectedProb, bebWeight_grid, Fin.sum_univ_two]
  rw [show grid 0 = θ₁ from rfl, show grid 1 = θ₂ from rfl,
    nebSelectedProb_m2a (by norm_num [θ₁]) (by norm_num [θ₁]),
    nebSelectedProb_m2a (by norm_num [θ₂]) (by norm_num [θ₂])]
  norm_num [θ₁, θ₂]

-- The BEB posterior mean of `ω` averages the NEB means `7/5` and `5/4`.
example {n : ℕ} (X : Fin n → Unit → Fin 2) (h : Fin n) :
    bebMeanOmega m2a leafData grid (fun _ => 1 / 2) X h = 53 / 40 := by
  simp only [bebMeanOmega, bebWeight_grid, Fin.sum_univ_two, nebPosterior_m2a,
    Fin.sum_univ_three]
  simp [grid, θ₁, θ₂]
  norm_num

-- The BEB posterior class probabilities of a site sum to `1`.
example {n : ℕ} (X : Fin n → Unit → Fin 2) (h : Fin n) :
    ∑ k, bebPosterior m2a leafData grid (fun _ => 1 / 2) X h k = 1 := by
  refine sum_bebPosterior _ _ _ _ X ?_ h
  simp [alignLik, m2a_siteLik]

/-! ### Identification after the likelihood ratio test -/

-- On the tree with one leaf the log-likelihoods of M1a and M2a do not depend on the parameters,
-- so the test of M1a against M2a rejects at no level below `1`, and no site is identified,
-- though the BEB posterior probability `3/8` of `ω > 1` exceeds the cutoff `1/4`.
example {n : ℕ} (X : Fin n → Unit → Fin 2) (h : Fin n) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ¬IsIdentifiedSite m1a m2a leafData grid (fun _ => 1 / 2) X a (1 / 4) h := by
  rintro ⟨hrej, -⟩
  have hl1 : (fun θ => m1a.logLik leafData θ X) = fun _ => ∑ _h : Fin n, Real.log (1 / 2) := by
    funext θ
    simp only [SiteModel.logLik, mixtureLogLik]
    refine sum_congr rfl fun h _ => ?_
    change Real.log (m1a.siteLik leafData θ (X h)) = _
    rw [m1a_siteLik]
  have hl2 : (fun θ => m2a.logLik leafData θ X) = fun _ => ∑ _h : Fin n, Real.log (1 / 2) := by
    funext θ
    simp only [SiteModel.logLik, mixtureLogLik]
    refine sum_congr rfl fun h _ => ?_
    change Real.log (m2a.siteLik leafData θ (X h)) = _
    rw [m2a_siteLik]
  have h1 : m1a.maxLogLik leafData X = ∑ _h : Fin n, Real.log (1 / 2) := by
    have hne : m1a.space.Nonempty := ⟨![1 / 2, 1 / 2], by norm_num [m1a]⟩
    rw [SiteModel.maxLogLik, hl1, hne.image_const, csSup_singleton]
  have h2 : m2a.maxLogLik leafData X = ∑ _h : Fin n, Real.log (1 / 2) := by
    have hne : m2a.space.Nonempty := ⟨θ₁, by norm_num [θ₁, m2a]⟩
    rw [SiteModel.maxLogLik, hl2, hne.image_const, csSup_singleton]
  rw [lrtRejects_m1a_m2a_iff leafData X ha, h1, h2, sub_self, Real.exp_zero] at hrej
  exact absurd ha.2 (not_lt.2 hrej.le)

end DomainsTest.Biology.Phylogenetics.EmpiricalBayesSites
