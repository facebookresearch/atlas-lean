/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Order.Partition.Finpartition

/-! # Joint-cumulant coordinates for haplotype frequencies -/

@[expose] public section

namespace WantedExt.Biology.JointCumulantReparametrizationWanted

open Finset ProbabilityTheory

abbrev Haplotype (M : ℕ) := Fin M → Bool

/-- The allele count at a locus in a vector of haplotype-category counts. -/
def alleleCount {M : ℕ} (x : Haplotype M → ℕ) (i : Fin M) : ℕ :=
  ∑ h, x h * (h i).toNat

/-- The mixed allele moment under the haplotype frequency vector. -/
noncomputable def moment {M : ℕ} (θ : Haplotype M → ℝ) (s : Finset (Fin M)) : ℝ :=
  ∑ h, θ h * ∏ i ∈ s, (if h i then (1 : ℝ) else 0)

/-- Ordinary joint cumulants, with partitions of distinct locus indices. -/
noncomputable def cumulant {M : ℕ} (θ : Haplotype M → ℝ) (s : Finset (Fin M)) : ℝ :=
  ∑ p : Finpartition s,
    (-1 : ℝ) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : ℝ) *
      ∏ b ∈ p.parts, moment θ b

/-- For a function `δ` on locus sets and a locus set `s`, the partition polynomial: the sum,
over all partitions of `s` into nonempty blocks, of the product of `δ` over the blocks. -/
noncomputable def momentOfCumulants {M : ℕ} (δ : Finset (Fin M) → ℝ)
    (s : Finset (Fin M)) : ℝ :=
  ∑ p : Finpartition s, ∏ b ∈ p.parts, δ b

/-- For a function `δ` on locus sets and a haplotype `h`, the inclusion-exclusion sum, over the
subsets `t` of the loci where `h` carries the allele coded `false`, of $(-1)^{|t|}$ times
$\mathrm{momentOfCumulants}(\delta)$ at the union of `t` with the loci where `h` carries the allele
coded `true`. -/
noncomputable def frequencyOfCumulants {M : ℕ} (δ : Finset (Fin M) → ℝ)
    (h : Haplotype M) : ℝ :=
  ∑ t ∈ (univ.filter fun i => h i = false).powerset,
    (-1 : ℝ) ^ t.card * momentOfCumulants δ ((univ.filter fun i => h i = true) ∪ t)

/-- For a function `δ` on locus sets and a locus set `s`, the sum, over the partitions of `s`
into at least two nonempty blocks, of the product of `δ` over the blocks. -/
noncomputable def lowerOrderRemainder {M : ℕ} (δ : Finset (Fin M) → ℝ)
    (s : Finset (Fin M)) : ℝ :=
  ∑ p : Finpartition s with 1 < p.parts.card, ∏ b ∈ p.parts, δ b

/-- For positive normalized frequencies on the binary haplotypes of `M` loci, the joint
cumulants of all nonempty locus subsets reparametrize the frequencies: the partition
polynomial recovers every mixed moment and inclusion-exclusion recovers every frequency.
The one-trial multinomial law is on category counts; its one-hot masses are the haplotype
frequencies. Its allele-count moments therefore agree with the binary-coordinate moments.

The first three orders give allele frequency, pairwise LD (covariance), and third-order LD.
A cumulant vanishes if its indices split into two nonempty disjoint groups whose full
allele-count vectors are independent under this law. The remainder in the hierarchical
identity depends only on cumulants of nonempty proper subsets. These are algebraic
refinements of the reparametrization; likelihood optimization and standardized LD are
separate applications.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via
hierarchical linkage disequilibrium in haplotype association studies", Biometrical Journal
(2019), Lemma 1 and Equations (2)–(3), https://doi.org/10.1002/bimj.201800053. -/
public theorem_wanted cumulant_reparametrization (M : ℕ) (θ : Haplotype M → ℝ)
    (hθ : ∀ h, 0 < θ h ∧ θ h < 1) (hθsum : ∑ h, θ h = 1) :
    let law := multinomial 1 θ (fun h => (hθ h).1.le) hθsum
    (∀ h : Haplotype M, law (Pi.single h 1) = ENNReal.ofReal (θ h)) ∧
    (∀ s : Finset (Fin M),
      moment θ s = ∑ x ∈ piAntidiag (univ : Finset (Haplotype M)) 1,
        (law x).toReal * ∏ i ∈ s, (alleleCount x i : ℝ)) ∧
    (∀ s : Finset (Fin M), momentOfCumulants (cumulant θ) s = moment θ s) ∧
    (∀ h : Haplotype M, frequencyOfCumulants (cumulant θ) h = θ h) ∧
    (∀ i : Fin M, cumulant θ {i} = moment θ {i}) ∧
    (∀ i j : Fin M, i ≠ j →
      cumulant θ {i, j} = moment θ {i, j} - cumulant θ {i} * cumulant θ {j}) ∧
    (∀ i j k : Fin M, i ≠ j → i ≠ k → j ≠ k →
      cumulant θ {i, j, k} = moment θ {i, j, k} -
        cumulant θ {i} * moment θ {j, k} - cumulant θ {j} * moment θ {i, k} -
        cumulant θ {k} * moment θ {i, j} +
        2 * cumulant θ {i} * cumulant θ {j} * cumulant θ {k}) ∧
    (∀ u v : Finset (Fin M), u.Nonempty → v.Nonempty → Disjoint u v →
      IndepFun (fun x (i : u) => alleleCount x i)
        (fun x (i : v) => alleleCount x i) law.toMeasure →
      cumulant θ (u ∪ v) = 0) ∧
    (∀ s : Finset (Fin M), s.Nonempty →
      cumulant θ s = moment θ s - lowerOrderRemainder (cumulant θ) s) ∧
    (∀ (s : Finset (Fin M)) (δ ε : Finset (Fin M) → ℝ),
      (∀ t : Finset (Fin M), t.Nonempty → t ⊂ s → δ t = ε t) →
      lowerOrderRemainder δ s = lowerOrderRemainder ε s)

end WantedExt.Biology.JointCumulantReparametrizationWanted
