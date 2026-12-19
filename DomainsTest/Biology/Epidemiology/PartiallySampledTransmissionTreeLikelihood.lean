/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PartiallySampledTransmissionTreeLikelihood

/-!
# Tests for the likelihood of a partially sampled transmission tree

The tests apply `partiallySampledTransmissionTreeLikelihood` to geometric offspring
(`r = 1`, `p = 1/2`, mean `R = 1`):

* with sampling probability `π = 1/2`, the fixed-point equation gives the exclusion probability
  `ω = 1 - √2/2` exactly;
* the probability of no included offspring is `G(ω) = 2ω`;
* the likelihood of a two-case tree, an unsampled root with one sampled child, is computed node by
  node, using both sampling factors;
* with complete sampling no case is excluded, and the modified offspring function at `d = 2` is the
  geometric probability `1/8`.

Source: X. Didelot, C. Fraser, J. Gardy and C. Colijn, "Genomic infectious disease
epidemiology in partially sampled and ongoing outbreaks", Molecular Biology and Evolution
34 (2017), 997–1007, Eqs. (2)–(7), https://doi.org/10.1093/molbev/msw275.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.PartiallySampledTransmissionTreeLikelihood

open WantedExt.Biology.PartiallySampledTransmissionTreeLikelihood
open MathlibExt.Biology.Epidemiology.Superspreading

private theorem mean_eq : (1 : ℝ) * (1 / 2) / (1 - 1 / 2) = 1 := by norm_num

/-- With half of the cases sampled, the exclusion probability is `1 - √2 / 2`. -/
example : exclusionProbability 1 1 (1 / 2) = 1 - √2 / 2 := by
  have h := (partiallySampledTransmissionTreeLikelihood 1 (1 / 2) (1 / 2) one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  simp only [mean_eq] at h
  obtain ⟨⟨-, h1⟩, hfix⟩ := h
  set ω := exclusionProbability 1 1 (1 / 2)
  rw [nbPgf_one_dispersion] at hfix
  have hpos : 0 < 1 + 1 * (1 - ω) := by linarith
  have e : ω * (1 + 1 * (1 - ω)) = 1 / 2 := by
    nth_rewrite 1 [hfix]
    field_simp
    norm_num
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (1 - ω - √2 / 2) * (1 - ω + √2 / 2) = 0 := by
    linear_combination (-1 : ℝ) * e - hs / 4
  have hpos' : 0 < 1 - ω + √2 / 2 := by
    have := Real.sqrt_pos.2 (two_pos (α := ℝ))
    linarith
  rcases mul_eq_zero.1 hprod with h | h
  · linarith
  · linarith

/-- The probability that a case has no included offspring is `G(ω) = ω / (1 - π) = 2ω`. -/
example : includedOffspringProbability (nbOffspring 1 1) (exclusionProbability 1 1 (1 / 2)) 0 =
    2 * exclusionProbability 1 1 (1 / 2) := by
  have h := partiallySampledTransmissionTreeLikelihood 1 (1 / 2) (1 / 2) one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [mean_eq] at h
  obtain ⟨⟨hω, hfix⟩, hinc, -, -⟩ := h
  rw [hinc 0]
  simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one]
  rw [(hasSum_nbPmf_mul_pow one_pos zero_le_one hω).tsum_eq]
  linarith

/-- The nodes of the tree with a root and one child. -/
private def cherryNodes : Finset (List ℕ) := {[], [0]}

private theorem isPlaneTree_cherryNodes : IsPlaneTree cherryNodes := by
  refine ⟨by simp [cherryNodes], fun a ha b hb => ?_, fun a _ j k hjk hk => ?_⟩
  · simp only [cherryNodes, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · exact Or.inl (List.prefix_nil.1 hb)
    · rcases b with _ | ⟨c, b⟩
      · exact Or.inl rfl
      · obtain ⟨rfl, hb'⟩ := List.cons_prefix_cons.1 hb
        exact Or.inr (by rw [List.prefix_nil.1 hb'])
  · simp only [cherryNodes, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases a with _ | ⟨c, a⟩
    · simp only [List.nil_append, reduceCtorEq, false_or, List.cons.injEq, and_true] at hk
      omega
    · simp at hk

/-- An unsampled root infected at time `0` with one child, infected at time `1` and sampled at
time `3`. -/
private def cherryTree : IncludedTree where
  shape := ⟨cherryNodes, isPlaneTree_cherryNodes⟩
  infectionTime u := if u.val = [] then 0 else 1
  samplingTime u := if u.val = [] then none else some 3
  included u := ⟨⟨[0], by simp [cherryNodes]⟩, by
    obtain ⟨a, ha⟩ := u
    simp only [cherryNodes, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact List.nil_prefix
    · exact List.prefix_refl _, by simp⟩
  infection_after_parent u v hv := by
    classical
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [ite_eq_right hv.1]
    split_ifs <;> norm_num
  sampling_after_infection u t ht := by
    by_cases hu : u.val = []
    · simp [hu] at ht
    · simp only [hu, ↓reduceIte, Option.some.injEq] at ht
      rw [ite_eq_right hu, ← ht]
      norm_num

private def root : Node cherryTree.shape := ⟨[], by simp [cherryTree, cherryNodes]⟩

private def leaf : Node cherryTree.shape := ⟨[0], by simp [cherryTree, cherryNodes]⟩

private theorem node_cases (u : Node cherryTree.shape) : u = root ∨ u = leaf := by
  obtain ⟨a, ha⟩ := u
  change a ∈ cherryNodes at ha
  simp only [cherryNodes, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem root_ne_leaf : root ≠ leaf := by
  intro h
  simpa [root, leaf] using congrArg Subtype.val h

private theorem children_root : children cherryTree.shape root = {leaf} := by
  classical
  ext v
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases node_cases v with rfl | rfl
  · simp [root, leaf, Subtype.ext_iff]
  · simp [root, leaf]

private theorem children_leaf : children cherryTree.shape leaf = ∅ := by
  classical
  ext v
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_and]
  rcases node_cases v with rfl | rfl
  · simp [root]
  · simp [leaf]

/-- The likelihood of the two-case tree: the unsampled root contributes
`(1 - π) α*(1) γ(1 - 0)` and the child sampled two time units after infection contributes
`π σ(3 - 1) α*(0)`. -/
example (γ σ : ℝ → ℝ) (hγ : IsDelayDensity γ) (hσ : IsDelayDensity σ) :
    finishedTreeLikelihood 1 1 (1 / 2) γ σ cherryTree =
      (1 - 1 / 2) * modifiedOffspring 1 1 (exclusionProbability 1 1 (1 / 2)) 1 * γ 1 *
        (1 / 2 * σ 2 * modifiedOffspring 1 1 (exclusionProbability 1 1 (1 / 2)) 0) := by
  have h := partiallySampledTransmissionTreeLikelihood 1 (1 / 2) (1 / 2) one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [mean_eq] at h
  rw [h.2.2.1 γ σ hγ hσ cherryTree, Fintype.prod_eq_mul root leaf root_ne_leaf
    fun x hx => absurd (node_cases x) (by tauto), children_root, children_leaf,
    Finset.card_singleton, Finset.prod_singleton, Finset.card_empty, Finset.prod_empty]
  simp only [cherryTree, samplingFactor, root, leaf]
  norm_num

/-- With complete sampling no case is excluded, and the modified offspring function at `d = 2`
is the geometric probability `(1/2)^3`. -/
example : exclusionProbability 1 1 1 = 0 ∧
    modifiedOffspring 1 1 (exclusionProbability 1 1 1) 2 = 1 / 8 := by
  have h := (partiallySampledTransmissionTreeLikelihood 1 (1 / 2) 1 one_pos
    (by norm_num) (by norm_num) one_pos le_rfl).2.2.2 rfl
  simp only [mean_eq] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, nbPmf, show (1 : ℝ) + ((2 : ℕ) : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num,
    Ring.choose_natCast]
  norm_num

end DomainsTest.Biology.Epidemiology.PartiallySampledTransmissionTreeLikelihood
