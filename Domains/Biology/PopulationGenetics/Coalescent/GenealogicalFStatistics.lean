/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.FStatistics
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Probability.HasLaw

import Mathlib.Algebra.Order.Chebyshev

/-!
# Genealogical interpretation of the f4 statistic

Fix the pedigree and ancestral recombination graph of a population and treat them as a fixed
object, recorded by which sampled chromosomes inherit from which ancestral chromosomes at which
sites: `inh x a ℓ` says that the sampled chromosome `x` inherits from the ancestral chromosome
`a` at site `ℓ`. The ancestral chromosomes form a finite type `A` (every copy of the chromosome
back to some fixed time in the past) and the genotyped sites a finite type `L`, with
`G = |L|`. The only randomness is the mutation process: mutation counts `N(a, ℓ)` on the pairs
(ancestral chromosome, site) that are independent and Poisson with mean `μ(ℓ)`, the mutation rate
per generation at `ℓ`, i.e. a Poisson process on `A × L` with intensity `μ(ℓ)` at `(a, ℓ)`
(`HasLaw N (Measure.pi fun i => poissonMeasure (μ i.2)) P`). Following Ralph (2019),
statistics linear in allele frequencies are integrals against the point measure of the mutations
(`mutationMeasure`), whose mean and variance are given by Campbell's formulas
(`integral_integral_mutationMeasure`, `variance_integral_mutationMeasure`).

## The f4 statistic under infinite sites

For sets `X, Y, U, V` of sampled chromosomes let `F_X(a, ℓ)` be the proportion of `X` that
inherits from `a` at `ℓ` (`inheritedFraction`). A mutation on `a` at `ℓ` is carried by exactly
the samples that inherit from `a` at `ℓ`, so it raises the alternate-allele frequency `p_X(ℓ)`
by `F_X(a, ℓ)` (`alleleFreq_eq_sum`). Under the infinite-sites model every mutation falls at a
site of its own, so the product in
`f4(X, Y; U, V) = (1/G) ∑_ℓ (p_X(ℓ) - p_Y(ℓ)) (p_U(ℓ) - p_V(ℓ))` only collects pairs of
contributions from the same mutation: `f4` is Patterson's `f4`
(`MathlibExt.Biology.PopulationGenetics.FStatistics.f4`) of the frequencies `F` against the
mutation measure scaled by `1/G`, that is `(1/G) ∑` over the mutations of
`(F_X - F_Y) (F_U - F_V)` (`infiniteSitesF4`, `infiniteSitesF4_eq_sum`). When at most one
mutation falls at each site, this is literally the per-site formula
(`infiniteSitesF4_eq_sum_alleleFreq`).

## Main results

* `integral_infiniteSitesF4`: **(I)**
  `E[f4] = (1/G) ∑_ℓ ∑_a μ(ℓ) (F_X - F_Y)(a, ℓ) (F_U - F_V)(a, ℓ)`.
* `integral_infiniteSitesF4_eq_internalBranchLength`: **(II)** for nonempty sample sets,
  `E[f4] = (1 / (n_X n_Y n_U n_V)) ∑_{x, y, u, v} (1/G) ∑_ℓ μ(ℓ) (S_{xu|yv}(ℓ) - S_{xv|yu}(ℓ))`,
  where `S_{xu|yv}(ℓ)` (`internalBranchLength`) counts the ancestral chromosomes on the branches
  separating `x, u` from `y, v` at `ℓ`: in a tree, the length in generations of the internal
  branch if the tree of `x, y, u, v` has topology `xu|yv`, and `0` otherwise. With tree-like
  inheritance at most one of two discordant topologies has positive length
  (`internalBranchLength_eq_zero_or`).
* `variance_infiniteSitesF4_le`: **(II)**
  `Var[f4] ≤ (1 / (n_X n_Y n_U n_V)) ∑_{x, y, u, v} (1/G²) ∑_ℓ μ(ℓ) (S_{xu|yv}(ℓ) + S_{xv|yu}(ℓ))`,
  from the exact variance `variance_infiniteSitesF4`.
* `genealogical_interpretation_infiniteSitesF4`: the three statements together (Ralph 2019,
  Theorem 1); `integral_infiniteSitesF4_eq_zero`: `E[f4] = 0` when the two discordant
  topologies have equal mutation-weighted internal length for every quadruple of samples.

No population model is assumed: the inheritance relation is arbitrary, and the tree structure is
used only to read `S_{xu|yv}(ℓ)` as a branch length.

## References

* P. L. Ralph, *An empirical approach to demographic inference with genomic data*, Theoretical
  Population Biology 127 (2019), 91–101, https://doi.org/10.1016/j.tpb.2019.03.005; preprint
  arXiv:1505.05816 (Theorem 1; Lemma 2, "Mean and covariance").
* N. Patterson, P. Moorjani, Y. Luo, S. Mallick, N. Rohland, Y. Zhan, T. Genschoreck,
  T. Webster, D. Reich, *Ancient admixture in human history*, Genetics 192 (2012), 1065–1093.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.GenealogicalFStatistics

variable {S A L : Type*}

/-! ### Inheritance on a fixed genealogy -/

section Genealogy

variable (inh : S → A → L → Prop) [∀ x a ℓ, Decidable (inh x a ℓ)]

/-- The proportion `F_X(a, ℓ)` of the sampled chromosomes in `X` that inherit from the ancestral
chromosome `a` at site `ℓ`, where `inh x a ℓ` says that the sampled chromosome `x` inherits from
`a` at `ℓ`. It is `0` when `X` is empty. -/
def inheritedFraction (X : Finset S) (a : A) (ℓ : L) : ℝ :=
  (#{x ∈ X | inh x a ℓ} : ℝ) / #X

/-- The indicator that `x` inherits from `a` at `ℓ`. -/
private def ind (x : S) (a : A) (ℓ : L) : ℝ :=
  if inh x a ℓ then 1 else 0

variable {inh}

private lemma inheritedFraction_eq (X : Finset S) (a : A) (ℓ : L) :
    inheritedFraction inh X a ℓ = (#X : ℝ)⁻¹ * ∑ x ∈ X, ind inh x a ℓ := by
  rw [inheritedFraction, natCast_card_filter, div_eq_inv_mul]
  rfl

/-- `F_X - F_Y` is the average over pairs `(x, y) ∈ X × Y` of `1_x - 1_y`. -/
private lemma inheritedFraction_sub {X Y : Finset S} (hX : X.Nonempty) (hY : Y.Nonempty)
    (a : A) (ℓ : L) :
    inheritedFraction inh X a ℓ - inheritedFraction inh Y a ℓ =
      ((#X : ℝ) * #Y)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, (ind inh x a ℓ - ind inh y a ℓ) := by
  have hX' : (#X : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  have hY' : (#Y : ℝ) ≠ 0 := by exact_mod_cast hY.card_pos.ne'
  simp_rw [inheritedFraction_eq, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  field_simp

/-- `(F_X - F_Y)(F_U - F_V)` is the average over quadruples of `(1_x - 1_y)(1_u - 1_v)`. -/
private lemma sub_mul_sub_inheritedFraction {X Y U V : Finset S} (hX : X.Nonempty)
    (hY : Y.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty) (a : A) (ℓ : L) :
    (inheritedFraction inh X a ℓ - inheritedFraction inh Y a ℓ) *
        (inheritedFraction inh U a ℓ - inheritedFraction inh V a ℓ) =
      ((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V,
        (ind inh x a ℓ - ind inh y a ℓ) * (ind inh u a ℓ - ind inh v a ℓ) := by
  have hc : ((#X : ℝ) * #Y * #U * #V)⁻¹ = ((#X : ℝ) * #Y)⁻¹ * ((#U : ℝ) * #V)⁻¹ := by
    rw [← mul_inv, mul_assoc (_ * _)]
  rw [inheritedFraction_sub hX hY, inheritedFraction_sub hU hV, hc, mul_mul_mul_comm]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]

variable (inh) [Fintype A]

/-- `S_{xu|yv}(ℓ)`: the number of ancestral chromosomes from which, at site `ℓ`, both `x` and
`u` inherit but neither `y` nor `v`, or both `y` and `v` but neither `x` nor `u`. Each ancestral
chromosome is one generation of a lineage, so in the tree of `x, y, u, v` at `ℓ` this is the
length in generations of the branches between the most recent common ancestor of `x` and `u` and
any ancestor of `y` or `v`, or between that of `y` and `v` and any ancestor of `x` or `u`: the
internal branch of the unrooted tree if it has topology `xu|yv`, and `0` otherwise. In particular,
when the inheritance at `ℓ` is tree-like, at most one of the two discordant lengths is positive
(`internalBranchLength_eq_zero_or`). -/
def internalBranchLength (x u y v : S) (ℓ : L) : ℕ :=
  #{a | inh x a ℓ ∧ inh u a ℓ ∧ ¬inh y a ℓ ∧ ¬inh v a ℓ} +
    #{a | inh y a ℓ ∧ inh v a ℓ ∧ ¬inh x a ℓ ∧ ¬inh u a ℓ}

/-- The frequency `p_X(ℓ)` in `X` of the alternate allele at site `ℓ`, for the mutation counts
`n`: the mean over `x ∈ X` of the number of mutations at `ℓ` on the ancestral chromosomes from
which `x` inherits at `ℓ`, as a mutation is carried by exactly the samples that inherit from the
chromosome it falls on. When at most one mutation falls at `ℓ`, as under infinite sites, this is
the proportion of `X` carrying the mutant allele, taken as the alternate one (swapping the two
alleles of a site changes the sign of every frequency difference there, so `f4` does not depend
on this choice). It is `0` when `X` is empty. -/
def alleleFreq (n : A × L → ℕ) (X : Finset S) (ℓ : L) : ℝ :=
  (∑ x ∈ X, ∑ a with inh x a ℓ, (n (a, ℓ) : ℝ)) / #X

variable {inh}

/-- `∑_a (1_x - 1_y)(1_u - 1_v) = S_{xu|yv} - S_{xv|yu}`. -/
private lemma sum_sub_mul_sub_eq_internalBranchLength (x y u v : S) (ℓ : L) :
    ∑ a, (ind inh x a ℓ - ind inh y a ℓ) * (ind inh u a ℓ - ind inh v a ℓ) =
      (internalBranchLength inh x u y v ℓ : ℝ) - internalBranchLength inh x v y u ℓ := by
  simp only [internalBranchLength, Nat.cast_add, natCast_card_filter, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hx : inh x a ℓ <;> by_cases hy : inh y a ℓ <;> by_cases hu : inh u a ℓ <;>
    by_cases hv : inh v a ℓ <;> simp [ind, hx, hy, hu, hv]

/-- `∑_a ((1_x - 1_y)(1_u - 1_v))² = S_{xu|yv} + S_{xv|yu}`. -/
private lemma sum_sub_mul_sub_sq_eq_internalBranchLength (x y u v : S) (ℓ : L) :
    ∑ a, ((ind inh x a ℓ - ind inh y a ℓ) * (ind inh u a ℓ - ind inh v a ℓ)) ^ 2 =
      (internalBranchLength inh x u y v ℓ : ℝ) + internalBranchLength inh x v y u ℓ := by
  simp only [internalBranchLength, Nat.cast_add, natCast_card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hx : inh x a ℓ <;> by_cases hy : inh y a ℓ <;> by_cases hu : inh u a ℓ <;>
    by_cases hv : inh v a ℓ <;> simp [ind, hx, hy, hu, hv]

/-- If the inheritance at site `ℓ` is that of a tree, i.e. the sets of samples inheriting from
two ancestral chromosomes are nested or disjoint, then at most one of the two discordant
topologies `xu|yv` and `xv|yu` has an internal branch of positive length. -/
theorem internalBranchLength_eq_zero_or (ℓ : L)
    (hℓ : ∀ a b, (∀ x, inh x a ℓ → inh x b ℓ) ∨ (∀ x, inh x b ℓ → inh x a ℓ) ∨
      ∀ x, inh x a ℓ → ¬inh x b ℓ)
    (x y u v : S) :
    internalBranchLength inh x u y v ℓ = 0 ∨ internalBranchLength inh x v y u ℓ = 0 := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  simp only [internalBranchLength, ne_eq, Nat.add_eq_zero_iff, not_and_or, card_eq_zero,
    filter_eq_empty_iff, mem_univ, true_implies, not_forall, not_not] at h1 h2
  rcases h1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases h2 with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    rcases hℓ a b with hab | hab | hab <;> grind

/-- A mutation on `a` at `ℓ` raises `p_X(ℓ)` by `F_X(a, ℓ)`:
`p_X(ℓ) = ∑_a n(a, ℓ) F_X(a, ℓ)`. -/
theorem alleleFreq_eq_sum (n : A × L → ℕ) (X : Finset S) (ℓ : L) :
    alleleFreq inh n X ℓ = ∑ a, (n (a, ℓ) : ℝ) * inheritedFraction inh X a ℓ := by
  simp_rw [alleleFreq, sum_filter, inheritedFraction, natCast_card_filter]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- With at most one point in total, the product of two sums against the counts `k` only pairs
each point with itself. -/
private lemma sum_mul_sum_of_sum_le_one {ι : Type*} [Fintype ι] (k : ι → ℕ)
    (hk : ∑ i, k i ≤ 1) (d e : ι → ℝ) :
    (∑ i, (k i : ℝ) * d i) * (∑ i, (k i : ℝ) * e i) = ∑ i, (k i : ℝ) * (d i * e i) := by
  classical
  by_cases h : ∀ i, k i = 0
  · simp [h]
  obtain ⟨i₀, hi₀⟩ := not_forall.1 h
  have hle : ∀ j, j ≠ i₀ → k j = 0 := by
    intro j hj
    have : k j + k i₀ ≤ ∑ i, k i := by
      rw [← Finset.sum_pair hj]
      exact Finset.sum_le_sum_of_subset (subset_univ _)
    omega
  have h1 : k i₀ = 1 := by
    have : k i₀ ≤ ∑ i, k i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    omega
  rw [Fintype.sum_eq_single i₀ fun j hj => by simp [hle j hj],
    Fintype.sum_eq_single i₀ fun j hj => by simp [hle j hj],
    Fintype.sum_eq_single i₀ fun j hj => by simp [hle j hj]]
  simp [h1]

end Genealogy

/-! ### The Poisson mutation process and Campbell's formulas -/

section Mutation

variable [Fintype A] [Fintype L]

/-- The point measure `M = ∑_{(a, ℓ)} n(a, ℓ) δ_{(a, ℓ)}` of the mutation counts `n` on the
pairs (ancestral chromosome, site), on the discrete σ-algebra: it has a unit mass at each
mutation, so `M(B)` counts the mutations in `B` and `∫ φ dM` sums `φ` over the mutations
(`integral_mutationMeasure`). -/
def mutationMeasure (n : A × L → ℕ) : @Measure (A × L) ⊤ :=
  ∑ i, (n i : ℝ≥0) • @Measure.dirac (A × L) ⊤ i

/-- `∫ φ dM = ∑_ℓ ∑_a n(a, ℓ) φ(a, ℓ)`: the integral against the mutation measure sums the test
function over the mutations. -/
theorem integral_mutationMeasure (n : A × L → ℕ) (φ : A × L → ℝ) :
    ∫ z, φ z ∂mutationMeasure n = ∑ ℓ, ∑ a, (n (a, ℓ) : ℝ) * φ (a, ℓ) := by
  let : MeasurableSpace (A × L) := ⊤
  have : DiscreteMeasurableSpace (A × L) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  rw [mutationMeasure, integral_finsetSum_measure fun i _ => Integrable.of_finite,
    Fintype.sum_prod_type_right]
  simp [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → A × L → ℕ}
  {μ : L → ℝ≥0}

private lemma measurable_sum_mul (φ : A × L → ℝ) :
    Measurable fun n : A × L → ℕ => ∑ ℓ, ∑ a, (n (a, ℓ) : ℝ) * φ (a, ℓ) := by
  fun_prop

private lemma integral_eval (i : A × L) :
    ∫ n, (n i : ℝ) ∂(Measure.pi fun i : A × L => poissonMeasure (μ i.2)) = μ i.2 := by
  rw [← integral_natCast_poissonMeasure (μ i.2),
    ← (measurePreserving_eval (fun i : A × L => poissonMeasure (μ i.2)) i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]

private lemma memLp_natCast_mul (r : ℝ≥0) (c : ℝ) :
    MemLp (fun k : ℕ => (k : ℝ) * c) 2 (poissonMeasure r) :=
  ((memLp_two_iff_integrable_sq (by fun_prop)).2
    (integrable_natCast_sq_poissonMeasure r)).mul_const c

/-- **Campbell's formula** for the mean (Ralph 2019, Lemma 2): if the mutation counts `N` are
independent and Poisson with mean `μ(ℓ)` at `(a, ℓ)`, then
`E[∫ φ dM] = ∑_ℓ ∑_a μ(ℓ) φ(a, ℓ)` for every test function `φ`. -/
theorem integral_integral_mutationMeasure
    (hN : HasLaw N (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) P) (φ : A × L → ℝ) :
    ∫ ω, ∫ z, φ z ∂mutationMeasure (N ω) ∂P = ∑ ℓ, ∑ a, (μ ℓ : ℝ) * φ (a, ℓ) := by
  simp_rw [integral_mutationMeasure]
  refine (hN.integral_comp (f := fun n : A × L → ℕ => ∑ ℓ, ∑ a, (n (a, ℓ) : ℝ) * φ (a, ℓ))
    (measurable_sum_mul φ).aestronglyMeasurable).trans ?_
  have hint : ∀ i : A × L, Integrable (fun n : A × L → ℕ => (n i : ℝ))
      (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) := fun i =>
    ((measurePreserving_eval _ i).integrable_comp (by fun_prop)).2
      (integrable_natCast_poissonMeasure (μ i.2))
  rw [integral_finsetSum _ fun ℓ _ => integrable_finsetSum _ fun a _ =>
    (hint (a, ℓ)).mul_const _]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [integral_finsetSum _ fun a _ => (hint (a, ℓ)).mul_const _]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_mul_const, integral_eval]

/-- **Campbell's formula** for the variance (Ralph 2019, Lemma 2): if the mutation counts `N`
are independent and Poisson with mean `μ(ℓ)` at `(a, ℓ)`, then
`Var[∫ φ dM] = ∑_ℓ ∑_a μ(ℓ) φ(a, ℓ)²` for every test function `φ`. -/
theorem variance_integral_mutationMeasure
    (hN : HasLaw N (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) P) (φ : A × L → ℝ) :
    Var[fun ω => ∫ z, φ z ∂mutationMeasure (N ω); P] = ∑ ℓ, ∑ a, (μ ℓ : ℝ) * φ (a, ℓ) ^ 2 := by
  simp_rw [integral_mutationMeasure]
  change Var[(fun n : A × L → ℕ => ∑ ℓ, ∑ a, (n (a, ℓ) : ℝ) * φ (a, ℓ)) ∘ N; P] = _
  rw [← variance_map (measurable_sum_mul φ).aemeasurable hN.aemeasurable, hN.map_eq]
  have hfun : (fun n : A × L → ℕ => ∑ ℓ, ∑ a, (n (a, ℓ) : ℝ) * φ (a, ℓ)) =
      ∑ i : A × L, fun n : A × L → ℕ => (fun k : ℕ => (k : ℝ) * φ i) (n i) := by
    funext n
    rw [Finset.sum_apply, Fintype.sum_prod_type_right]
  rw [hfun, variance_sum_pi fun i => memLp_natCast_mul _ _, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun ℓ _ => sum_congr rfl fun a _ => ?_
  rw [variance_mul_const, variance_natCast_poissonMeasure]

end Mutation

/-! ### The f4 statistic -/

section Statistic

variable (inh : S → A → L → Prop) [∀ x a ℓ, Decidable (inh x a ℓ)] [Fintype A] [Fintype L]

/-- The statistic `f4(X, Y; U, V)` of the sample sets `X, Y, U, V` genotyped at the `G = |L|`
sites, for the mutation counts `n`, under the infinite-sites model. A mutation on `a` at `ℓ` is
carried by exactly the samples that inherit from `a` at `ℓ`, so it is a segregating site at which
the alternate allele has frequency `F_X(a, ℓ)` in `X`. Under infinite sites every mutation is a
site of its own and the other genotyped sites are monomorphic, contributing `0`; so
`f4 = (1/G) ∑_ℓ (p_X(ℓ) - p_Y(ℓ)) (p_U(ℓ) - p_V(ℓ))` is Patterson's `f4` of the frequencies `F`
against the mutation measure scaled by `1/G`, that is `(1/G) ∑` over the mutations of
`(F_X - F_Y) (F_U - F_V)` (`infiniteSitesF4_eq_sum`). When at most one mutation falls at each
site this is literally the per-site formula (`infiniteSitesF4_eq_sum_alleleFreq`). -/
def infiniteSitesF4 (n : A × L → ℕ) (X Y U V : Finset S) : ℝ :=
  MathlibExt.Biology.PopulationGenetics.FStatistics.f4
    ((Fintype.card L : ℝ≥0)⁻¹ • mutationMeasure n)
    (fun Z i => inheritedFraction inh Z i.1 i.2) X Y U V

variable {inh}

/-- `f4 = (1/G) ∫ (F_X - F_Y)(F_U - F_V) dM`. -/
theorem infiniteSitesF4_eq_integral (n : A × L → ℕ) (X Y U V : Finset S) :
    infiniteSitesF4 inh n X Y U V = (Fintype.card L : ℝ)⁻¹ *
      ∫ z, (inheritedFraction inh X z.1 z.2 - inheritedFraction inh Y z.1 z.2) *
        (inheritedFraction inh U z.1 z.2 - inheritedFraction inh V z.1 z.2)
        ∂mutationMeasure n := by
  rw [infiniteSitesF4, MathlibExt.Biology.PopulationGenetics.FStatistics.f4,
    integral_smul_nnreal_measure, NNReal.smul_def]
  simp

/-- Under infinite sites, `f4 = (1/G) ∑_ℓ ∑_a n(a, ℓ) (F_X - F_Y)(a, ℓ) (F_U - F_V)(a, ℓ)`: each
mutation contributes the product of the frequency differences it creates. -/
theorem infiniteSitesF4_eq_sum (n : A × L → ℕ) (X Y U V : Finset S) :
    infiniteSitesF4 inh n X Y U V = (Fintype.card L : ℝ)⁻¹ * ∑ ℓ, ∑ a, (n (a, ℓ) : ℝ) *
      ((inheritedFraction inh X a ℓ - inheritedFraction inh Y a ℓ) *
        (inheritedFraction inh U a ℓ - inheritedFraction inh V a ℓ)) := by
  rw [infiniteSitesF4_eq_integral, integral_mutationMeasure]

/-- If at most one mutation falls at each site, the infinite-sites `f4` is the per-site formula
`f4(X, Y; U, V) = (1/G) ∑_ℓ (p_X(ℓ) - p_Y(ℓ)) (p_U(ℓ) - p_V(ℓ))` in the alternate-allele
frequencies `p`. -/
theorem infiniteSitesF4_eq_sum_alleleFreq (n : A × L → ℕ) (hn : ∀ ℓ, ∑ a, n (a, ℓ) ≤ 1)
    (X Y U V : Finset S) :
    infiniteSitesF4 inh n X Y U V = (Fintype.card L : ℝ)⁻¹ * ∑ ℓ,
      (alleleFreq inh n X ℓ - alleleFreq inh n Y ℓ) *
        (alleleFreq inh n U ℓ - alleleFreq inh n V ℓ) := by
  rw [infiniteSitesF4_eq_sum]
  congr 1
  refine sum_congr rfl fun ℓ _ => ?_
  simp_rw [alleleFreq_eq_sum, ← sum_sub_distrib, ← mul_sub]
  exact (sum_mul_sum_of_sum_le_one (fun a => n (a, ℓ)) (hn ℓ) _ _).symm

private lemma sum_comm_four {ι : Type*} (s : Finset ι) (X Y U V : Finset S)
    (F : ι → S → S → S → S → ℝ) :
    ∑ i ∈ s, ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V, F i x y u v =
      ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ s, F i x y u v := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]

/-- Jensen's inequality for the average over quadruples. -/
private lemma sq_mean_le {X Y U V : Finset S} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hU : U.Nonempty) (hV : V.Nonempty) (g : S → S → S → S → ℝ) :
    (((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V, g x y u v) ^ 2 ≤
      ((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V, g x y u v ^ 2 := by
  set Q := X ×ˢ (Y ×ˢ (U ×ˢ V))
  have hsum : ∀ h : S → S → S → S → ℝ, ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V, h x y u v =
      ∑ q ∈ Q, h q.1 q.2.1 q.2.2.1 q.2.2.2 := fun h => by
    simp only [Q, sum_product]
  have hcard : ((#X : ℝ) * #Y * #U * #V) = #Q := by
    simp only [Q, card_product]
    push_cast
    ring
  have hQ : (0 : ℝ) < #Q := by
    rw [← hcard]
    have := hX.card_pos
    have := hY.card_pos
    have := hU.card_pos
    have := hV.card_pos
    positivity
  rw [hsum, hsum (fun x y u v => g x y u v ^ 2), hcard, mul_pow]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Q) (f := fun q => g q.1 q.2.1 q.2.2.1 q.2.2.2)
  calc ((#Q : ℝ)⁻¹) ^ 2 * (∑ q ∈ Q, g q.1 q.2.1 q.2.2.1 q.2.2.2) ^ 2
      ≤ ((#Q : ℝ)⁻¹) ^ 2 * (#Q * ∑ q ∈ Q, g q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2) := by gcongr
    _ = (#Q : ℝ)⁻¹ * ∑ q ∈ Q, g q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2 := by
      field_simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → A × L → ℕ}
  {μ : L → ℝ≥0}

/-- **Genealogical interpretation of `f4`, (I)** (Ralph 2019, Theorem 1): if the mutation counts
`N` are independent and Poisson with mean `μ(ℓ)` at `(a, ℓ)`, then under infinite sites
`E[f4(X, Y; U, V)] = (1/G) ∑_ℓ ∑_a μ(ℓ) (F_X - F_Y)(a, ℓ) (F_U - F_V)(a, ℓ)`, the sum running over
all ancestral chromosomes. -/
theorem integral_infiniteSitesF4
    (hN : HasLaw N (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) P) (X Y U V : Finset S) :
    ∫ ω, infiniteSitesF4 inh (N ω) X Y U V ∂P =
      (Fintype.card L : ℝ)⁻¹ * ∑ ℓ, ∑ a, (μ ℓ : ℝ) *
        ((inheritedFraction inh X a ℓ - inheritedFraction inh Y a ℓ) *
          (inheritedFraction inh U a ℓ - inheritedFraction inh V a ℓ)) := by
  simp_rw [infiniteSitesF4_eq_integral]
  rw [integral_const_mul, integral_integral_mutationMeasure hN]

/-- **Genealogical interpretation of `f4`, (II), mean** (Ralph 2019, Theorem 1): if the mutation
counts `N` are independent and Poisson with mean `μ(ℓ)` at `(a, ℓ)` and the sample sets are
nonempty, then under infinite sites
`E[f4(X, Y; U, V)] = (1 / (n_X n_Y n_U n_V)) ∑_{x, y, u, v} (1/G) ∑_ℓ μ(ℓ)
(S_{xu|yv}(ℓ) - S_{xv|yu}(ℓ))`, summing over `x ∈ X`, `y ∈ Y`, `u ∈ U`, `v ∈ V`. -/
theorem integral_infiniteSitesF4_eq_internalBranchLength
    (hN : HasLaw N (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) P) {X Y U V : Finset S}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty) :
    ∫ ω, infiniteSitesF4 inh (N ω) X Y U V ∂P =
      ((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V,
        (Fintype.card L : ℝ)⁻¹ * ∑ ℓ, (μ ℓ : ℝ) *
          ((internalBranchLength inh x u y v ℓ : ℝ) - internalBranchLength inh x v y u ℓ) := by
  rw [integral_infiniteSitesF4 hN]
  simp_rw [sub_mul_sub_inheritedFraction hX hY hU hV, ← sum_sub_mul_sub_eq_internalBranchLength,
    mul_sum]
  rw [sum_congr rfl fun ℓ _ => sum_comm_four _ _ _ _ _ _, sum_comm_four]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun v _ => sum_congr rfl fun ℓ _ => sum_congr rfl fun a _ => by ring

/-- The variance of the infinite-sites `f4`: if the mutation counts `N` are independent and
Poisson with mean `μ(ℓ)` at `(a, ℓ)`, then
`Var[f4(X, Y; U, V)] = (1/G²) ∑_ℓ ∑_a μ(ℓ) ((F_X - F_Y)(a, ℓ) (F_U - F_V)(a, ℓ))²`. -/
theorem variance_infiniteSitesF4
    (hN : HasLaw N (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) P) (X Y U V : Finset S) :
    Var[fun ω => infiniteSitesF4 inh (N ω) X Y U V; P] =
      ((Fintype.card L : ℝ) ^ 2)⁻¹ * ∑ ℓ, ∑ a, (μ ℓ : ℝ) *
        ((inheritedFraction inh X a ℓ - inheritedFraction inh Y a ℓ) *
          (inheritedFraction inh U a ℓ - inheritedFraction inh V a ℓ)) ^ 2 := by
  simp_rw [infiniteSitesF4_eq_integral]
  rw [variance_const_mul, variance_integral_mutationMeasure hN, inv_pow]

/-- **Genealogical interpretation of `f4`, (II), variance** (Ralph 2019, Theorem 1): if the
mutation counts `N` are independent and Poisson with mean `μ(ℓ)` at `(a, ℓ)` and the sample sets
are nonempty, then under infinite sites
`Var[f4(X, Y; U, V)] ≤ (1 / (n_X n_Y n_U n_V)) ∑_{x, y, u, v} (1/G²) ∑_ℓ μ(ℓ)
(S_{xu|yv}(ℓ) + S_{xv|yu}(ℓ))`. -/
theorem variance_infiniteSitesF4_le
    (hN : HasLaw N (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) P) {X Y U V : Finset S}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty) :
    Var[fun ω => infiniteSitesF4 inh (N ω) X Y U V; P] ≤
      ((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V,
        ((Fintype.card L : ℝ) ^ 2)⁻¹ * ∑ ℓ, (μ ℓ : ℝ) *
          ((internalBranchLength inh x u y v ℓ : ℝ) + internalBranchLength inh x v y u ℓ) := by
  rw [variance_infiniteSitesF4 hN]
  simp_rw [sub_mul_sub_inheritedFraction hX hY hU hV,
    ← sum_sub_mul_sub_sq_eq_internalBranchLength]
  calc ((Fintype.card L : ℝ) ^ 2)⁻¹ * ∑ ℓ, ∑ a, (μ ℓ : ℝ) *
        (((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V,
          (ind inh x a ℓ - ind inh y a ℓ) * (ind inh u a ℓ - ind inh v a ℓ)) ^ 2
      ≤ ((Fintype.card L : ℝ) ^ 2)⁻¹ * ∑ ℓ, ∑ a, (μ ℓ : ℝ) *
        (((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V,
          ((ind inh x a ℓ - ind inh y a ℓ) * (ind inh u a ℓ - ind inh v a ℓ)) ^ 2) := by
        gcongr with ℓ _ a _
        exact sq_mean_le hX hY hU hV _
    _ = _ := by
        simp_rw [mul_sum]
        rw [sum_congr rfl fun ℓ _ => sum_comm_four _ _ _ _ _ _, sum_comm_four]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ =>
          sum_congr rfl fun v _ => sum_congr rfl fun ℓ _ => sum_congr rfl fun a _ => by ring

/-- **Genealogical interpretation of the `f4` statistic** (Ralph 2019, Theorem 1). Fix the
inheritance `inh` of a pedigree and ancestral recombination graph, and let the mutation counts
`N` on the pairs (ancestral chromosome `a`, site `ℓ`) be independent and Poisson with mean `μ(ℓ)`.
Then, under infinite sites and for nonempty sample sets `X, Y, U, V`,

* (I) `E[f4(X, Y; U, V)] = (1/G) ∑_ℓ ∑_a μ(ℓ) (F_X - F_Y)(a, ℓ) (F_U - F_V)(a, ℓ)`;
* (II) `E[f4(X, Y; U, V)] = (1 / (n_X n_Y n_U n_V)) ∑_{x, y, u, v} (1/G) ∑_ℓ μ(ℓ)
  (S_{xu|yv}(ℓ) - S_{xv|yu}(ℓ))` and `Var[f4(X, Y; U, V)] ≤ (1 / (n_X n_Y n_U n_V))
  ∑_{x, y, u, v} (1/G²) ∑_ℓ μ(ℓ) (S_{xu|yv}(ℓ) + S_{xv|yu}(ℓ))`. -/
theorem genealogical_interpretation_infiniteSitesF4
    (hN : HasLaw N (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) P) {X Y U V : Finset S}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty) :
    ∫ ω, infiniteSitesF4 inh (N ω) X Y U V ∂P =
        (Fintype.card L : ℝ)⁻¹ * ∑ ℓ, ∑ a, (μ ℓ : ℝ) *
          ((inheritedFraction inh X a ℓ - inheritedFraction inh Y a ℓ) *
            (inheritedFraction inh U a ℓ - inheritedFraction inh V a ℓ)) ∧
      ∫ ω, infiniteSitesF4 inh (N ω) X Y U V ∂P =
        ((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V,
          (Fintype.card L : ℝ)⁻¹ * ∑ ℓ, (μ ℓ : ℝ) *
            ((internalBranchLength inh x u y v ℓ : ℝ) - internalBranchLength inh x v y u ℓ) ∧
      Var[fun ω => infiniteSitesF4 inh (N ω) X Y U V; P] ≤
        ((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V,
          ((Fintype.card L : ℝ) ^ 2)⁻¹ * ∑ ℓ, (μ ℓ : ℝ) *
            ((internalBranchLength inh x u y v ℓ : ℝ) + internalBranchLength inh x v y u ℓ) :=
  ⟨integral_infiniteSitesF4 hN X Y U V,
    integral_infiniteSitesF4_eq_internalBranchLength hN hX hY hU hV,
    variance_infiniteSitesF4_le hN hX hY hU hV⟩

/-- `f4` vanishes in expectation when, for every quadruple of samples, the two discordant
topologies `xu|yv` and `xv|yu` have equal mutation-weighted total internal length
`∑_ℓ μ(ℓ) S(ℓ)`. -/
theorem integral_infiniteSitesF4_eq_zero
    (hN : HasLaw N (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) P) {X Y U V : Finset S}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ u ∈ U, ∀ v ∈ V,
      ∑ ℓ, (μ ℓ : ℝ) * internalBranchLength inh x u y v ℓ =
        ∑ ℓ, (μ ℓ : ℝ) * internalBranchLength inh x v y u ℓ) :
    ∫ ω, infiniteSitesF4 inh (N ω) X Y U V ∂P = 0 := by
  rw [integral_infiniteSitesF4_eq_internalBranchLength hN hX hY hU hV]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
    sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_)
  simp_rw [mul_sub, sum_sub_distrib, h x hx y hy u hu v hv, sub_self, mul_zero]

end Statistic

end Domains.Biology.PopulationGenetics.Coalescent.GenealogicalFStatistics
