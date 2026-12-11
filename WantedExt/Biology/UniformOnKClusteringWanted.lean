/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Probability.Distributions.Dirichlet

@[expose] public section

namespace WantedExt.Biology.UniformOnKClusteringWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Unlabeled partitions of the sequence indices into nonempty blocks. -/
abbrev Partition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

/-- An alignment of `n` sequences at `L` sites: to each sequence `i : Fin n` and site `j : Fin L`
it assigns one of the `r j + 1` variants of site `j` (writing `r j + 1` keeps every Dirichlet
parameter vector nonempty). -/
abbrev Alignment (n L : ℕ) (r : Fin L → ℕ) :=
  Fin n → (j : Fin L) → Fin (r j + 1)

def partitionsWith (n k : ℕ) : Finset (Partition n) :=
  Finset.univ.filter fun S ↦ S.parts.card = k

def variantCount {n L : ℕ} {r : Fin L → ℕ} (x : Alignment n L r)
    (c : Finset (Fin n)) (j : Fin L) (a : Fin (r j + 1)) : ℕ :=
  (c.filter fun i ↦ x i j = a).card

def siteCount {n L : ℕ} {r : Fin L → ℕ} (x : Alignment n L r)
    (c : Finset (Fin n)) (j : Fin L) : ℕ :=
  ∑ a, variantCount x c j a

noncomputable def partitionPrior {n : ℕ} (K : ℕ) (S : Partition n) : ℝ :=
  if 1 ≤ S.parts.card ∧ S.parts.card ≤ K then
    (K : ℝ)⁻¹ * (Nat.stirlingSecond n S.parts.card : ℝ)⁻¹
  else 0

abbrev Frequencies {n L : ℕ} (r : Fin L → ℕ) (S : Partition n) :=
  S.parts → (j : Fin L) → (Fin (r j + 1) → ℝ)

/-- Independent Dirichlet frequency vectors for every block and site. -/
noncomputable def frequencyPrior {n L : ℕ} {r : Fin L → ℕ}
    (α : (j : Fin L) → Fin (r j + 1) → ℝ) (S : Partition n) :
    Measure (Frequencies r S) :=
  Measure.pi fun _ : S.parts ↦ Measure.pi fun j ↦ dirichletMeasure (α j)

/-- Likelihood of the individual observations, conditional on the frequency vectors. -/
noncomputable def sequenceLikelihood {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (S : Partition n) (θ : Frequencies r S) : ℝ≥0∞ :=
  ∏ c : S.parts, ∏ j : Fin L, ∏ i ∈ c.val, ENNReal.ofReal (θ c j (x i j))

noncomputable def marginalLikelihood {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (S : Partition n) : ℝ≥0∞ :=
  ∫⁻ θ, sequenceLikelihood x S θ ∂frequencyPrior α S

noncomputable def gammaLikelihood {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (S : Partition n) : ℝ :=
  ∏ c : S.parts, ∏ j : Fin L,
    (Real.Gamma (∑ a, α j a) /
      Real.Gamma ((∑ a, α j a) + siteCount x c.val j)) *
      ∏ a, Real.Gamma (α j a + variantCount x c.val j a) / Real.Gamma (α j a)

noncomputable def posteriorWeight {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (K : ℕ) (S : Partition n) : ℝ :=
  (marginalLikelihood x α S).toReal * partitionPrior K S

noncomputable def evidence {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ) (K : ℕ) : ℝ :=
  ∑ S : Partition n, posteriorWeight x α K S

noncomputable def posterior {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (K : ℕ) (S : Partition n) : ℝ :=
  posteriorWeight x α K S / evidence x α K

noncomputable def polymorphicSites {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (c : Finset (Fin n)) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i ∈ c, ∃ i' ∈ c, x i j ≠ x i' j

/-- For positive Dirichlet parameters `α` and counts `q`,
`∫ ∏ₐ θₐ ^ qₐ dDir(α)(θ) = B(α + q) / B(α)`, where `B` is the multivariate Beta function
`multiBeta`. -/
theorem siteIntegral_eq_multiBeta {m : ℕ} (α : Fin (m + 1) → ℝ)
    (q : Fin (m + 1) → ℕ) (hα : ∀ a, 0 < α a) :
    (∫⁻ θ, ∏ a, ENNReal.ofReal (θ a) ^ q a ∂dirichletMeasure α) =
      ENNReal.ofReal (multiBeta (fun a ↦ α a + q a) / multiBeta α) := by
  have : IsProbabilityMeasure (dirichletMeasure (fun a ↦ α a + q a)) :=
    isProbabilityMeasure_dirichletMeasure (fun a ↦ by have := hα a; positivity)
  have h := congrArg (fun μ : Measure (Fin (m + 1) → ℝ) ↦ μ Set.univ)
    (withDensity_prod_pow_dirichletMeasure hα q)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_apply, measure_univ, smul_eq_mul, mul_one] using h

/-- The hierBAPS model for aligned sequences: the cluster count is uniform on `1,…,K`,
conditionally each unlabeled partition is uniform, and integrating independent Dirichlet
frequency vectors gives the displayed Gamma-product likelihood and a normalized posterior
proportional to likelihood times prior. Variant counts are derived from the observations;
the conditional likelihood is a product of individual categorical probabilities and contains
no multinomial count coefficients. The hypotheses require `1 ≤ K ≤ n`, nonempty site
alphabets (represented as `Fin (r j + 1)`), and strictly positive Dirichlet parameters.

The Stirling partition counts satisfy the alternating-sum formula and are strictly increasing
up to their least maximizer on `1,…,n`, then nonincreasing. Per-partition prior mass strictly
decreases with the number of blocks up to that least maximizer. Restricting to a first-stage block
cannot add polymorphic sites. The source describes improved resolution of nested lineages
and stochastic posterior maximization as biological and computational context; neither an
unconditional power improvement nor convergence of a search algorithm is asserted here.

Source: L. Cheng, T. R. Connor, J. Sirén, D. M. Aanensen, and J. Corander,
"Hierarchical and spatially explicit clustering of DNA sequences with BAPS software",
Molecular Biology and Evolution (2013), Materials and Methods and Results,
https://doi.org/10.1093/molbev/mst028. -/
public theorem_wanted uniformOnK_dirichlet_clustering (n L K : ℕ) (r : Fin L → ℕ)
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (hK : 1 ≤ K) (hKn : K ≤ n) (hα : ∀ j a, 0 < α j a) :
    (∀ k : ℕ, (partitionsWith n k).card = Nat.stirlingSecond n k ∧
      (Nat.stirlingSecond n k : ℝ) = (k.factorial : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) ^ n) ∧
    (∀ S : Partition n, 1 ≤ S.parts.card ∧ S.parts.card ≤ n) ∧
    (∀ (c : Finset (Fin n)) (j : Fin L), siteCount x c j = c.card) ∧
    ((∀ S : Partition n, 0 ≤ partitionPrior K S) ∧
      (∑ S : Partition n, partitionPrior K S) = 1) ∧
    (∀ k ∈ Finset.Icc 1 K,
      (∑ S ∈ partitionsWith n k, partitionPrior K S) = (K : ℝ)⁻¹ ∧
      ∀ S ∈ partitionsWith n k,
        partitionPrior K S / (K : ℝ)⁻¹ = (Nat.stirlingSecond n k : ℝ)⁻¹) ∧
    (∀ S : Partition n, S.parts.card ≤ K →
      partitionPrior K S = (K : ℝ)⁻¹ * (Nat.stirlingSecond n S.parts.card : ℝ)⁻¹) ∧
    (∀ (S : Partition n) (θ : Frequencies r S), sequenceLikelihood x S θ =
      ∏ c : S.parts, ∏ j : Fin L, ∏ a,
        ENNReal.ofReal (θ c j a) ^ variantCount x c.val j a) ∧
    (∀ S : Partition n, IsProbabilityMeasure (frequencyPrior α S)) ∧
    (∀ S : Partition n, marginalLikelihood x α S = ENNReal.ofReal (gammaLikelihood x α S)) ∧
    (0 < evidence x α K ∧
      (∀ S : Partition n, 0 ≤ posterior x α K S) ∧
      (∑ S : Partition n, posterior x α K S) = 1 ∧
      ∀ S : Partition n, posterior x α K S =
        (evidence x α K)⁻¹ * (marginalLikelihood x α S).toReal * partitionPrior K S) ∧
    (∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k ≤ Nat.stirlingSecond n m) ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k = Nat.stirlingSecond n m → m ≤ k) ∧
      StrictMonoOn (Nat.stirlingSecond n) (Set.Icc 1 m) ∧
      AntitoneOn (Nat.stirlingSecond n) (Set.Icc m n) ∧
      ∀ S T : Partition n, S.parts.card < T.parts.card → T.parts.card ≤ K →
        T.parts.card ≤ m → partitionPrior K T < partitionPrior K S) ∧
    (Nat.stirlingSecond n 1 = 1 ∧ Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1) ∧
    (∀ c : Finset (Fin n),
      polymorphicSites x c ⊆ polymorphicSites x Finset.univ ∧
      (polymorphicSites x c).card ≤ (polymorphicSites x Finset.univ).card)

end WantedExt.Biology.UniformOnKClusteringWanted
