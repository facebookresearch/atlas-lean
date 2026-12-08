/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CoordinationReplicator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Domains.Biology.PopulationGenetics.DiploidSelection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Bases

/-!
# Two-locus haploid selection with uniform mutation: a potential function

A haploid population carries alleles `i ∈ A` at a first locus and `j ∈ A` at a second, `A` a
finite set of `n` alleles, and stays in linkage equilibrium, so that its state is a pair
`z = (x, y)` of allele-frequency vectors. With positive haplotype fitnesses `W`, one generation of
selection followed by mutation of each allele to each other allele of its locus with probability
`τ` maps `z` to `mutationMap W τ z = (x', y')`,

  `x'ᵢ = (1 - nτ) xᵢ (W y)ᵢ / xᵀ W y + τ`,   `y'ⱼ = (1 - nτ) yⱼ (xᵀ W)ⱼ / xᵀ W y + τ`.

Without mutation this is the discrete replicator dynamics of the coordination game `(W, W)`
(`MathlibExt.GameTheory.CoordinationReplicator.replicatorMap`), whose mean fitness `xᵀ W y`
increases. With mutation the mean fitness can decrease, but for `0 ≤ τ ≤ 1/n` the potential
`P(x, y) = (xᵀ W y)^(1 - nτ) ∏ᵢ xᵢ^τ ∏ⱼ yⱼ^τ` strictly increases away from fixed points and every
orbit approaches the fixed points; for `0 < τ < 1/n` the fixed points are the solutions of explicit
equations (`potential_mutationMap`, after Mehta, Panageas, Piliouras, Tetali and Vazirani).

## Main definitions

* `mutationMap W τ`: one generation of selection and uniform mutation.
* `potential W τ`: the potential `P`.

## Main results

* `potential_mutationMap`: invariance of the simplices, strict increase of `P`, convergence to the
  fixed points, the equilibrium equations for `0 < τ < 1/n`, and the increase of the mean fitness
  or of the product of the allele frequencies at each step.

## Implementation notes

* At `τ = 0`, `P` is the mean fitness. The halves `(x/2, y/2)` form one vector of allele
  frequencies on `A ⊕ A`. With genotype fitness `W i j` between a first-locus allele `i` and a
  second-locus allele `j`, and `0` between alleles of the same locus, main's diploid viability
  selection `MathlibExt.Biology.PopulationGenetics.Selection.diploidSelect` maps it to the halves
  of the replicator step, with mean fitness `xᵀ W y / 2`. The strict Baum–Eagon inequality for
  diploid selection, `Selection.diploidMeanFitness_lt_diploidMeanFitness_diploidSelect`, then
  gives the strict increase.
* For `τ > 0`, `P` vanishes on the boundary of the simplices, while every frequency after one step
  is at least `τ`. At points with positive frequencies, Jensen's inequality for `log` under the
  haplotype weights `xᵢ Wᵢⱼ yⱼ / xᵀ W y` gives the Baum–Eagon inequality
  `log P(z') - log P(z) ≥ ∑ x'ᵢ log (x'ᵢ / xᵢ) + ∑ y'ⱼ log (y'ⱼ / yⱼ)`, whose right side is
  positive unless `z' = z` (Gibbs' inequality). The source applies the Baum–Eagon theorem to a
  power of `P` for rational `τ` instead.
* Convergence is the source's argument: `P` increases along an orbit and is continuous on the
  compact simplices, so it takes one value at all cluster points, which are therefore fixed.
* The equilibrium equations are read with `x/0` as `0`, but any solution has positive frequencies:
  summing `pᵢ (1 - τ / pᵢ)` over the alleles counts those present.

## References

* R. Mehta, I. Panageas, G. Piliouras, P. Tetali and V. V. Vazirani, *Mutation, sexual
  reproduction and survival in dynamic environments*, 8th Innovations in Theoretical Computer
  Science Conference (ITCS 2017), LIPIcs 67 (2017), 16:1–16:29 (the version read): §3.1,
  Theorem 20, Corollary 21 and Appendices C.7 and C.8; arXiv:1511.01409v3, Theorem 7.2 and
  Corollary 7.3.
* L. E. Baum and J. A. Eagon, *An inequality with applications to statistical estimation for
  probabilistic functions of Markov processes and to a model for ecology*, Bull. Amer. Math. Soc.
  73 (1967), 360–363.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.HaploidTwoLocusMutation

open Finset Filter Topology
open scoped Matrix
open MathlibExt.GameTheory.CoordinationReplicator

variable {A : Type*} [Fintype A]

/-- **Two-locus haploid selection with uniform mutation.** Let `A` be a finite set of `n`
alleles, carried at each of the two loci of a haploid population, `W` an `A × A` matrix of
haplotype fitnesses and `τ` a real number. For a pair `z = (x, y)` of allele-frequency vectors of
the two loci, `mutationMap W τ z = (x', y')` with
`x'ᵢ = (1 - nτ) xᵢ (W y)ᵢ / xᵀ W y + τ` and `y'ⱼ = (1 - nτ) yⱼ (xᵀ W)ⱼ / xᵀ W y + τ`,
with `x/0` read as `0`. The quotients are one generation of selection in linkage equilibrium, the
discrete replicator map `MathlibExt.GameTheory.CoordinationReplicator.replicatorMap W` of the
coordination game `(W, W)`. When `0 ≤ τ ≤ 1/n`, the affine part is mutation of each allele to each
other allele of its locus with probability `τ`: for selected frequencies `x̂` that sum to `1`,
`(1 - (n - 1)τ) x̂ᵢ + τ (1 - x̂ᵢ) = (1 - nτ) x̂ᵢ + τ`.

Source: introduced here, for the dynamics with mutation, equation (2) of §3.1, of R. Mehta,
I. Panageas, G. Piliouras, P. Tetali and V. V. Vazirani, *Mutation, sexual reproduction and
survival in dynamic environments*, 8th Innovations in Theoretical Computer Science Conference
(ITCS 2017), LIPIcs 67 (2017), 16:1–16:29 (the version read), derived there in Appendix C.8 from
mutation to each other allele with probability `τ`, which is stated there for a positive fitness
matrix and `0 ≤ τ ≤ 1/n`. -/
noncomputable def mutationMap (W : Matrix A A ℝ) (τ : ℝ) (z : (A → ℝ) × (A → ℝ)) :
    (A → ℝ) × (A → ℝ) :=
  (fun i => (1 - (Fintype.card A : ℝ) * τ) * (replicatorMap W z).1 i + τ,
    fun j => (1 - (Fintype.card A : ℝ) * τ) * (replicatorMap W z).2 j + τ)

/-- **Potential of two-locus selection with uniform mutation.** For an `A × A` matrix `W`, with
`n` the number of elements of `A`, a real number `τ` and a pair `z = (x, y)` of vectors,
`potential W τ z = (xᵀ W y)^(1 - nτ) · ∏ᵢ xᵢ^τ · ∏ⱼ yⱼ^τ`, with real powers: for a positive base
`a`, `a^b = exp (b log a)`; `a^0 = 1` for every `a`, and `0^b = 0` for `b ≠ 0`. On pairs of
allele-frequency vectors with positive mean fitness every base is nonnegative.

Source: introduced here, for the potential function of Theorem 20 of R. Mehta, I. Panageas,
G. Piliouras, P. Tetali and V. V. Vazirani, *Mutation, sexual reproduction and survival in dynamic
environments*, 8th Innovations in Theoretical Computer Science Conference (ITCS 2017), LIPIcs 67
(2017), 16:1–16:29 (the version read; Theorem 7.2 of arXiv:1511.01409v3), which is stated there on
pairs of allele-frequency vectors for `τ ≤ 1/n`. -/
noncomputable def potential (W : Matrix A A ℝ) (τ : ℝ) (z : (A → ℝ) × (A → ℝ)) : ℝ :=
  payoff W z ^ (1 - (Fintype.card A : ℝ) * τ) * ((∏ i, z.1 i ^ τ) * ∏ j, z.2 j ^ τ)

/-! ### The simplices -/

section Basics

variable {W : Matrix A A ℝ} {τ : ℝ} {z : (A → ℝ) × (A → ℝ)}

private lemma mulVec_pos' (hW : ∀ i j, 0 < W i j) {y : A → ℝ} (hy0 : ∀ j, 0 ≤ y j)
    (hy1 : ∑ j, y j = 1) (i : A) : 0 < (W *ᵥ y) i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy1.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hW i k).le (hy0 k))
    ⟨j, mem_univ j, mul_pos (hW i j) ((hy0 j).lt_of_ne' hj)⟩

private lemma vecMul_pos' (hW : ∀ i j, 0 < W i j) {x : A → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) (j : A) : 0 < (x ᵥ* W) j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx1.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hx0 k) (hW k j).le)
    ⟨i, mem_univ i, mul_pos ((hx0 i).lt_of_ne' hi) (hW i j)⟩

private lemma payoff_pos' (hW : ∀ i j, 0 < W i j)
    (hz : z ∈ Set.range (profileVec (M := A) (N := A))) : 0 < payoff W z := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := mem_range_profileVec_iff.1 hz
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx1.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hx0 k) (mulVec_pos' hW hy0 hy1 k).le)
    ⟨i, mem_univ i, mul_pos ((hx0 i).lt_of_ne' hi) (mulVec_pos' hW hy0 hy1 i)⟩

private lemma replicator_mem (hW : ∀ i j, 0 < W i j)
    (hz : z ∈ Set.range (profileVec (M := A) (N := A))) :
    replicatorMap W z ∈ Set.range (profileVec (M := A) (N := A)) := by
  obtain ⟨w, rfl⟩ := hz
  exact replicatorMap_mem_range hW w

private lemma card_mul_le (hz : z ∈ Set.range (profileVec (M := A) (N := A)))
    (hτ1 : τ ≤ 1 / Fintype.card A) : (Fintype.card A : ℝ) * τ ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card A := by
    obtain ⟨-, hx1, -, -⟩ := mem_range_profileVec_iff.1 hz
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx1.trans_ne one_ne_zero)
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  rw [le_div_iff₀ hn] at hτ1
  linarith

private lemma mutationMap_mem (hW : ∀ i j, 0 < W i j) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1 / Fintype.card A) (hz : z ∈ Set.range (profileVec (M := A) (N := A))) :
    mutationMap W τ z ∈ Set.range (profileVec (M := A) (N := A)) := by
  have hc : 0 ≤ 1 - (Fintype.card A : ℝ) * τ := by linarith [card_mul_le hz hτ1]
  obtain ⟨hr0, hr1, hs0, hs1⟩ := mem_range_profileVec_iff.1 (replicator_mem hW hz)
  rw [mem_range_profileVec_iff]
  refine ⟨fun i => add_nonneg (mul_nonneg hc (hr0 i)) hτ0, ?_,
    fun j => add_nonneg (mul_nonneg hc (hs0 j)) hτ0, ?_⟩
  · simp only [mutationMap]
    rw [sum_add_distrib, ← mul_sum, hr1, sum_const, card_univ, nsmul_eq_mul]
    ring
  · simp only [mutationMap]
    rw [sum_add_distrib, ← mul_sum, hs1, sum_const, card_univ, nsmul_eq_mul]
    ring

private lemma potential_zero_tau (W : Matrix A A ℝ) (z : (A → ℝ) × (A → ℝ)) :
    potential W 0 z = payoff W z := by
  simp [potential]

private lemma mutationMap_zero_tau (W : Matrix A A ℝ) (z : (A → ℝ) × (A → ℝ)) :
    mutationMap W 0 z = replicatorMap W z := by
  ext i <;> simp [mutationMap]

end Basics

/-! ### Without mutation: the diploid embedding -/

section Diploid

open MathlibExt.Biology.PopulationGenetics.Selection (diploidMeanFitness diploidSelect
  marginalFitness diploidMeanFitness_lt_diploidMeanFitness_diploidSelect)

variable {W : Matrix A A ℝ} {z : (A → ℝ) × (A → ℝ)}

-- The frequencies `(x/2, y/2)` of the alleles of both loci, as one allele set `A ⊕ A`.
private noncomputable def embed (z : (A → ℝ) × (A → ℝ)) : A ⊕ A → ℝ :=
  Sum.elim (fun i => z.1 i / 2) fun j => z.2 j / 2

-- The block genotype fitnesses: `W i j` for a first-locus allele `i` with a second-locus allele
-- `j`, in either order, and `0` for two alleles of the same locus.
private def blockFitness (W : Matrix A A ℝ) : A ⊕ A → A ⊕ A → ℝ
  | Sum.inl i, Sum.inr j => W i j
  | Sum.inr j, Sum.inl i => W i j
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0

private lemma diploidMeanFitness_embed (W : Matrix A A ℝ) (z : (A → ℝ) × (A → ℝ)) :
    diploidMeanFitness (embed z) (blockFitness W) = payoff W z / 2 := by
  simp only [diploidMeanFitness, Fintype.sum_sum_type, embed, Sum.elim_inl, Sum.elim_inr,
    blockFitness, mul_zero, sum_const_zero, zero_add, add_zero]
  have h2 : ∑ j, ∑ i, z.2 j / 2 * (z.1 i / 2) * W i j =
      ∑ i, ∑ j, z.1 i / 2 * (z.2 j / 2) * W i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h2]
  simp only [payoff, Matrix.mulVec, dotProduct, mul_sum, sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private lemma marginalFitness_inl (W : Matrix A A ℝ) (z : (A → ℝ) × (A → ℝ)) (i : A) :
    marginalFitness (embed z) (blockFitness W) (Sum.inl i) = (W *ᵥ z.2) i / 2 := by
  simp only [marginalFitness, Fintype.sum_sum_type, embed, Sum.elim_inl, Sum.elim_inr,
    blockFitness, add_zero, zero_div, zero_mul, sum_const_zero, zero_add, Matrix.mulVec,
    dotProduct, sum_div]
  exact sum_congr rfl fun j _ => by ring

private lemma marginalFitness_inr (W : Matrix A A ℝ) (z : (A → ℝ) × (A → ℝ)) (j : A) :
    marginalFitness (embed z) (blockFitness W) (Sum.inr j) = (z.1 ᵥ* W) j / 2 := by
  simp only [marginalFitness, Fintype.sum_sum_type, embed, Sum.elim_inl, Sum.elim_inr,
    blockFitness, add_zero, zero_div, zero_mul, sum_const_zero, add_zero, Matrix.vecMul,
    dotProduct, sum_div]
  exact sum_congr rfl fun i _ => by ring

-- One generation of diploid selection on the embedded frequencies is the embedded replicator
-- step.
private lemma diploidSelect_embed (hS : payoff W z ≠ 0) :
    diploidSelect (embed z) (blockFitness W) = embed (replicatorMap W z) := by
  funext a
  rcases a with i | j
  · rw [diploidSelect, marginalFitness_inl, diploidMeanFitness_embed]
    simp only [embed, Sum.elim_inl, replicatorMap]
    field_simp
  · rw [diploidSelect, marginalFitness_inr, diploidMeanFitness_embed]
    simp only [embed, Sum.elim_inr, replicatorMap]
    field_simp

omit [Fintype A] in
private lemma embed_injective : Function.Injective (embed (A := A)) := by
  intro z z' h
  have h1 : ∀ i, z.1 i = z'.1 i := fun i => by
    have := congrFun h (Sum.inl i)
    simp only [embed, Sum.elim_inl] at this
    linarith
  have h2 : ∀ j, z.2 j = z'.2 j := fun j => by
    have := congrFun h (Sum.inr j)
    simp only [embed, Sum.elim_inr] at this
    linarith
  exact Prod.ext (funext h1) (funext h2)

-- Without mutation, the mean fitness `xᵀ W y` strictly increases away from fixed points: the
-- strict Baum–Eagon inequality for diploid selection, on the embedded frequencies.
private lemma payoff_lt_payoff_replicatorMap (hW : ∀ i j, 0 < W i j)
    (hz : z ∈ Set.range (profileVec (M := A) (N := A))) (hne : replicatorMap W z ≠ z) :
    payoff W z < payoff W (replicatorMap W z) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := mem_range_profileVec_iff.1 hz
  have hS := payoff_pos' hW hz
  have hp0 : ∀ a, 0 ≤ embed z a := by
    rintro (i | j)
    · exact div_nonneg (hx0 i) zero_le_two
    · exact div_nonneg (hy0 j) zero_le_two
  have hp1 : ∑ a, embed z a = 1 := by
    simp only [Fintype.sum_sum_type, embed, Sum.elim_inl, Sum.elim_inr, ← sum_div, hx1, hy1]
    norm_num
  have hw0 : ∀ a b, 0 ≤ blockFitness W a b := by
    rintro (i | i) (j | j)
    · exact le_rfl
    · exact (hW i j).le
    · exact (hW j i).le
    · exact le_rfl
  have hpos : 0 < diploidMeanFitness (embed z) (blockFitness W) := by
    rw [diploidMeanFitness_embed]
    positivity
  have hne' : diploidSelect (embed z) (blockFitness W) ≠ embed z := by
    rw [diploidSelect_embed hS.ne']
    exact fun h => hne (embed_injective h)
  have h := diploidMeanFitness_lt_diploidMeanFitness_diploidSelect hp0 hp1 hw0 hpos hne'
  rw [diploidSelect_embed hS.ne', diploidMeanFitness_embed, diploidMeanFitness_embed] at h
  linarith

end Diploid

/-! ### With mutation: the Baum–Eagon argument -/

section Mutation

variable {W : Matrix A A ℝ} {τ : ℝ} {z : (A → ℝ) × (A → ℝ)}

-- Gibbs' inequality for positive vectors of equal total mass: `∑ aᵢ log (aᵢ / bᵢ) ≥ 0`, with
-- equality only for `a = b`.
private lemma relEntropy_nonneg_and_pos {a b : A → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hab : ∑ i, a i = ∑ i, b i) :
    0 ≤ ∑ i, a i * Real.log (a i / b i) ∧ (a ≠ b → 0 < ∑ i, a i * Real.log (a i / b i)) := by
  have hlog : ∀ i, Real.log (a i / b i) = -Real.log (b i / a i) := fun i => by
    rw [← Real.log_inv, inv_div]
  have hmul : ∀ i, a i * (b i / a i - 1) = b i - a i := fun i => by
    field_simp [(ha i).ne']
  have key : ∀ i, a i - b i ≤ a i * Real.log (a i / b i) := by
    intro i
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hb i) (ha i)))
      (ha i).le
    rw [hlog, mul_neg]
    linarith [hmul i]
  have hsum : ∑ i, (a i - b i) = 0 := by rw [sum_sub_distrib, hab, sub_self]
  refine ⟨hsum.symm.le.trans (sum_le_sum fun i _ => key i), fun hne => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hk1 : b k / a k ≠ 1 := fun h1 => hk ((div_eq_one_iff_eq (ha k).ne').1 h1).symm
  have hstrict : a k - b k < a k * Real.log (a k / b k) := by
    have h := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos (hb k) (ha k)) hk1) (ha k)
    rw [hlog, mul_neg]
    linarith [hmul k]
  calc (0 : ℝ) = ∑ i, (a i - b i) := hsum.symm
    _ < ∑ i, a i * Real.log (a i / b i) :=
      sum_lt_sum (fun i _ => key i) ⟨k, mem_univ k, hstrict⟩

private lemma potential_pos (hS : 0 < payoff W z) (hx : ∀ i, 0 < z.1 i) (hy : ∀ j, 0 < z.2 j) :
    0 < potential W τ z :=
  mul_pos (Real.rpow_pos_of_pos hS _) (mul_pos (prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) τ)
    (prod_pos fun j _ => Real.rpow_pos_of_pos (hy j) τ))

private lemma log_potential (hS : 0 < payoff W z) (hx : ∀ i, 0 < z.1 i) (hy : ∀ j, 0 < z.2 j) :
    Real.log (potential W τ z) = (1 - (Fintype.card A : ℝ) * τ) * Real.log (payoff W z) +
      τ * ∑ i, Real.log (z.1 i) + τ * ∑ j, Real.log (z.2 j) := by
  have h1 : ∀ i ∈ univ, z.1 i ^ τ ≠ 0 := fun i _ => (Real.rpow_pos_of_pos (hx i) τ).ne'
  have h2 : ∀ j ∈ univ, z.2 j ^ τ ≠ 0 := fun j _ => (Real.rpow_pos_of_pos (hy j) τ).ne'
  rw [potential, Real.log_mul (Real.rpow_pos_of_pos hS _).ne'
    (mul_ne_zero (prod_ne_zero_iff.2 h1) (prod_ne_zero_iff.2 h2)),
    Real.log_mul (prod_ne_zero_iff.2 h1) (prod_ne_zero_iff.2 h2), Real.log_rpow hS,
    Real.log_prod h1, Real.log_prod h2,
    sum_congr rfl fun i _ => Real.log_rpow (hx i) τ,
    sum_congr rfl fun j _ => Real.log_rpow (hy j) τ, ← mul_sum, ← mul_sum]
  ring

private lemma potential_eq_zero (hτ : 0 < τ) (h : (∃ i, z.1 i = 0) ∨ ∃ j, z.2 j = 0) :
    potential W τ z = 0 := by
  rcases h with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [potential, prod_eq_zero (mem_univ i) (by rw [hi, Real.zero_rpow hτ.ne']), zero_mul,
      mul_zero]
  · rw [potential, prod_eq_zero (f := fun j => z.2 j ^ τ) (mem_univ j)
      (by rw [hj, Real.zero_rpow hτ.ne']), mul_zero, mul_zero]

-- The Baum–Eagon inequality for the potential at a point with positive frequencies:
-- `log P(z') - log P(z) ≥ ∑ x'ᵢ log (x'ᵢ / xᵢ) + ∑ y'ⱼ log (y'ⱼ / yⱼ)`, from Jensen's inequality
-- for `log` under the haplotype weights `xᵢ Wᵢⱼ yⱼ / xᵀ W y`.
private lemma core (hW : ∀ i j, 0 < W i j) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / Fintype.card A)
    (hz : z ∈ Set.range (profileVec (M := A) (N := A))) (hx : ∀ i, 0 < z.1 i)
    (hy : ∀ j, 0 < z.2 j) :
    (∀ i, 0 < (mutationMap W τ z).1 i) ∧ (∀ j, 0 < (mutationMap W τ z).2 j) ∧
      ∑ i, (mutationMap W τ z).1 i * Real.log ((mutationMap W τ z).1 i / z.1 i) +
          ∑ j, (mutationMap W τ z).2 j * Real.log ((mutationMap W τ z).2 j / z.2 j) ≤
        Real.log (potential W τ (mutationMap W τ z)) - Real.log (potential W τ z) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := mem_range_profileVec_iff.1 hz
  have hS := payoff_pos' hW hz
  have hc : 0 ≤ 1 - (Fintype.card A : ℝ) * τ := by linarith [card_mul_le hz hτ1]
  have hz'K := mutationMap_mem hW hτ0 hτ1 hz
  have hS' := payoff_pos' hW hz'K
  set S := payoff W z with hSdef
  set c := 1 - (Fintype.card A : ℝ) * τ with hcdef
  set z' := mutationMap W τ z with hz'def
  -- the selected frequencies
  set r : A → ℝ := fun i => z.1 i * (W *ᵥ z.2) i / S with hr
  set s : A → ℝ := fun j => z.2 j * (z.1 ᵥ* W) j / S with hs
  have hr0 : ∀ i, 0 < r i := fun i => div_pos (mul_pos (hx i) (mulVec_pos' hW hy0 hy1 i)) hS
  have hs0 : ∀ j, 0 < s j := fun j => div_pos (mul_pos (hy j) (vecMul_pos' hW hx0 hx1 j)) hS
  have hx' : ∀ i, z'.1 i = c * r i + τ := fun i => rfl
  have hy' : ∀ j, z'.2 j = c * s j + τ := fun j => rfl
  have hpos_aux : ∀ t : ℝ, 0 < t → 0 < c * t + τ := by
    intro t ht
    rcases hc.eq_or_lt with h | h
    · have hτ : 0 < τ := by
        rcases hτ0.eq_or_lt with h0 | h0
        · rw [hcdef, ← h0, mul_zero, sub_zero] at h
          norm_num at h
        · exact h0
      rw [← h, zero_mul, zero_add]
      exact hτ
    · have := mul_pos h ht
      linarith
  have hx'0 : ∀ i, 0 < z'.1 i := fun i => by rw [hx']; exact hpos_aux _ (hr0 i)
  have hy'0 : ∀ j, 0 < z'.2 j := fun j => by rw [hy']; exact hpos_aux _ (hs0 j)
  refine ⟨hx'0, hy'0, ?_⟩
  -- the haplotype weights
  have hpayoff : ∀ w : (A → ℝ) × (A → ℝ),
      payoff W w = ∑ p : A × A, w.1 p.1 * W p.1 p.2 * w.2 p.2 := by
    intro w
    rw [Fintype.sum_prod_type]
    simp only [payoff, dotProduct, Matrix.mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  set π : A × A → ℝ := fun p => z.1 p.1 * W p.1 p.2 * z.2 p.2 / S with hπ
  have hπ0 : ∀ p, 0 < π p := fun p => div_pos (mul_pos (mul_pos (hx _) (hW _ _)) (hy _)) hS
  have hπ1 : ∑ p, π p = 1 := by
    rw [hπ]
    simp only
    rw [← sum_div, ← hpayoff]
    exact div_self hS.ne'
  have hrow : ∀ i, ∑ j, π (i, j) = r i := by
    intro i
    simp only [hπ, hr, ← sum_div, Matrix.mulVec, dotProduct, mul_sum]
    exact congrArg (· / S) (sum_congr rfl fun j _ => by ring)
  have hcol : ∀ j, ∑ i, π (i, j) = s j := by
    intro j
    simp only [hπ, hs, ← sum_div, Matrix.vecMul, dotProduct, mul_sum]
    exact congrArg (· / S) (sum_congr rfl fun i _ => by ring)
  -- the ratios
  set ρ : A × A → ℝ := fun p => z'.1 p.1 / z.1 p.1 * (z'.2 p.2 / z.2 p.2) with hρ
  have hρ0 : ∀ p, 0 < ρ p := fun p =>
    mul_pos (div_pos (hx'0 _) (hx _)) (div_pos (hy'0 _) (hy _))
  have hratio : ∑ p, π p * ρ p = payoff W z' / S := by
    rw [hpayoff z', sum_div]
    refine sum_congr rfl fun p _ => ?_
    simp only [hπ, hρ]
    field_simp [(hx p.1).ne', (hy p.2).ne']
  have hjensen : ∑ p, π p * Real.log (ρ p) ≤ Real.log (∑ p, π p * ρ p) := by
    have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := π) (p := ρ)
      (fun p _ => (hπ0 p).le) hπ1 fun p _ => Set.mem_Ioi.2 (hρ0 p)
    simpa only [smul_eq_mul] using this
  have hsplit : ∑ p, π p * Real.log (ρ p) =
      ∑ i, r i * Real.log (z'.1 i / z.1 i) + ∑ j, s j * Real.log (z'.2 j / z.2 j) := by
    have h1 : ∀ p : A × A, π p * Real.log (ρ p) =
        π p * Real.log (z'.1 p.1 / z.1 p.1) + π p * Real.log (z'.2 p.2 / z.2 p.2) := by
      intro p
      rw [hρ]
      simp only
      rw [Real.log_mul (div_pos (hx'0 _) (hx _)).ne' (div_pos (hy'0 _) (hy _)).ne', mul_add]
    rw [sum_congr rfl fun p _ => h1 p, sum_add_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type, sum_comm (f := fun i j => π (i, j) * Real.log (z'.2 j / z.2 j))]
    simp only [← sum_mul, hrow, hcol]
  rw [hratio, Real.log_div hS'.ne' hS.ne', hsplit] at hjensen
  -- the potentials
  rw [log_potential hS' hx'0 hy'0, log_potential hS hx hy]
  have hL : ∀ i, z'.1 i * Real.log (z'.1 i / z.1 i) =
      c * (r i * Real.log (z'.1 i / z.1 i)) + τ * (Real.log (z'.1 i) - Real.log (z.1 i)) := by
    intro i
    rw [← Real.log_div (hx'0 i).ne' (hx i).ne', show z'.1 i * Real.log (z'.1 i / z.1 i) =
      (c * r i + τ) * Real.log (z'.1 i / z.1 i) by rw [← hx' i]]
    ring
  have hM : ∀ j, z'.2 j * Real.log (z'.2 j / z.2 j) =
      c * (s j * Real.log (z'.2 j / z.2 j)) + τ * (Real.log (z'.2 j) - Real.log (z.2 j)) := by
    intro j
    rw [← Real.log_div (hy'0 j).ne' (hy j).ne', show z'.2 j * Real.log (z'.2 j / z.2 j) =
      (c * s j + τ) * Real.log (z'.2 j / z.2 j) by rw [← hy' j]]
    ring
  rw [sum_congr rfl fun i _ => hL i, sum_congr rfl fun j _ => hM j, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib,
    sum_sub_distrib]
  have hJ := mul_le_mul_of_nonneg_left hjensen hc
  rw [mul_add, mul_sub] at hJ
  linarith

-- The potential strictly increases away from fixed points.
private lemma potential_lt (hW : ∀ i j, 0 < W i j) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1 / Fintype.card A) (hz : z ∈ Set.range (profileVec (M := A) (N := A)))
    (hne : mutationMap W τ z ≠ z) : potential W τ z < potential W τ (mutationMap W τ z) := by
  rcases hτ0.eq_or_lt with h0 | hτ
  · subst h0
    rw [mutationMap_zero_tau] at hne ⊢
    rw [potential_zero_tau, potential_zero_tau]
    exact payoff_lt_payoff_replicatorMap hW hz hne
  · obtain ⟨hx0, hx1, hy0, hy1⟩ := mem_range_profileVec_iff.1 hz
    have hz'K := mutationMap_mem hW hτ0 hτ1 hz
    obtain ⟨-, hx'1, -, hy'1⟩ := mem_range_profileVec_iff.1 hz'K
    have hc : 0 ≤ 1 - (Fintype.card A : ℝ) * τ := by linarith [card_mul_le hz hτ1]
    have hrep := mem_range_profileVec_iff.1 (replicator_mem hW hz)
    have hx'0 : ∀ i, 0 < (mutationMap W τ z).1 i := fun i =>
      add_pos_of_nonneg_of_pos (mul_nonneg hc (hrep.1 i)) hτ
    have hy'0 : ∀ j, 0 < (mutationMap W τ z).2 j := fun j =>
      add_pos_of_nonneg_of_pos (mul_nonneg hc (hrep.2.2.1 j)) hτ
    have hP' := potential_pos (τ := τ) (payoff_pos' hW hz'K) hx'0 hy'0
    by_cases hint : (∀ i, 0 < z.1 i) ∧ ∀ j, 0 < z.2 j
    · obtain ⟨hx, hy⟩ := hint
      obtain ⟨-, -, hcore⟩ := core hW hτ0 hτ1 hz hx hy
      have hP := potential_pos (τ := τ) (payoff_pos' hW hz) hx hy
      obtain ⟨g1, g1'⟩ := relEntropy_nonneg_and_pos hx'0 hx (by rw [hx'1, hx1])
      obtain ⟨g2, g2'⟩ := relEntropy_nonneg_and_pos hy'0 hy (by rw [hy'1, hy1])
      have hKL : 0 < ∑ i, (mutationMap W τ z).1 i * Real.log ((mutationMap W τ z).1 i / z.1 i) +
          ∑ j, (mutationMap W τ z).2 j * Real.log ((mutationMap W τ z).2 j / z.2 j) := by
        by_cases h1 : (mutationMap W τ z).1 = z.1
        · have h2 : (mutationMap W τ z).2 ≠ z.2 := fun h2 => hne (Prod.ext h1 h2)
          linarith [g2' h2]
        · linarith [g1' h1]
      rw [← Real.log_lt_log_iff hP hP']
      linarith
    · have h0 : potential W τ z = 0 := by
        apply potential_eq_zero hτ
        by_contra hcon
        push Not at hcon
        exact hint ⟨fun i => (hx0 i).lt_of_ne (hcon.1 i).symm,
          fun j => (hy0 j).lt_of_ne (hcon.2 j).symm⟩
      rw [h0]
      exact hP'

end Mutation

/-! ### Convergence -/

section Convergence

variable {W : Matrix A A ℝ} {τ : ℝ}

private lemma continuous_payoff (W : Matrix A A ℝ) : Continuous (payoff W) := by
  have : payoff W = fun z : (A → ℝ) × (A → ℝ) => ∑ i, z.1 i * ∑ j, W i j * z.2 j := rfl
  rw [this]
  fun_prop

private lemma continuous_potential (W : Matrix A A ℝ) (hτ0 : 0 ≤ τ)
    (hc : 0 ≤ 1 - (Fintype.card A : ℝ) * τ) : Continuous (potential W τ) :=
  ((Real.continuous_rpow_const hc).comp (continuous_payoff W)).mul
    ((continuous_finsetProd _ fun i _ =>
      (Real.continuous_rpow_const hτ0).comp ((continuous_apply i).comp continuous_fst)).mul
    (continuous_finsetProd _ fun j _ =>
      (Real.continuous_rpow_const hτ0).comp ((continuous_apply j).comp continuous_snd)))

private lemma continuousOn_mutationMap (hW : ∀ i j, 0 < W i j) :
    ContinuousOn (mutationMap W τ) (Set.range (profileVec (M := A) (N := A))) := by
  have hrep : ContinuousOn (replicatorMap W) (Set.range (profileVec (M := A) (N := A))) :=
    (contDiffOn_replicatorMap W).continuousOn.mono fun z hz => (payoff_pos' hW hz).ne'
  have hlin : Continuous fun r : (A → ℝ) × (A → ℝ) =>
      ((fun i => (1 - (Fintype.card A : ℝ) * τ) * r.1 i + τ),
        fun j => (1 - (Fintype.card A : ℝ) * τ) * r.2 j + τ) := by
    fun_prop
  exact hlin.comp_continuousOn hrep

private lemma isCompact_simplexPair : IsCompact {z : (A → ℝ) × (A → ℝ) |
    (∀ i, 0 ≤ z.1 i) ∧ ∑ i, z.1 i = 1 ∧ (∀ j, 0 ≤ z.2 j) ∧ ∑ j, z.2 j = 1} := by
  have hbox : IsCompact ((Set.univ.pi fun _ : A => Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : A => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hclosed : IsClosed {z : (A → ℝ) × (A → ℝ) |
      (∀ i, 0 ≤ z.1 i) ∧ ∑ i, z.1 i = 1 ∧ (∀ j, 0 ≤ z.2 j) ∧ ∑ j, z.2 j = 1} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_eq (by fun_prop) continuous_const)))
  refine hbox.of_isClosed_subset hclosed fun z hz => ?_
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hz
  refine ⟨fun i _ => ⟨hx0 i, ?_⟩, fun j _ => ⟨hy0 j, ?_⟩⟩
  · rw [← hx1]
    exact single_le_sum (fun k _ => hx0 k) (mem_univ i)
  · rw [← hy1]
    exact single_le_sum (fun k _ => hy0 k) (mem_univ j)

-- Every orbit has a cluster point, every cluster point is a fixed point, and the orbit
-- approaches the set of fixed points.
private lemma convergence (hW : ∀ i j, 0 < W i j) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1 / Fintype.card A) {z : (A → ℝ) × (A → ℝ)}
    (hz : z ∈ Set.range (profileVec (M := A) (N := A))) :
    (∃ w, MapClusterPt w atTop fun t => (mutationMap W τ)^[t] z) ∧
      (∀ w, MapClusterPt w atTop (fun t => (mutationMap W τ)^[t] z) →
        w ∈ Set.range profileVec ∧ mutationMap W τ w = w) ∧
      Tendsto (fun t => Metric.infDist ((mutationMap W τ)^[t] z)
        {w | w ∈ Set.range profileVec ∧ mutationMap W τ w = w}) atTop (𝓝 0) := by
  set K := Set.range (profileVec (M := A) (N := A)) with hKdef
  set f := mutationMap W τ with hfdef
  set u : ℕ → (A → ℝ) × (A → ℝ) := fun t => f^[t] z with hu
  have hc : 0 ≤ 1 - (Fintype.card A : ℝ) * τ := by linarith [card_mul_le hz hτ1]
  have hsucc : ∀ t, u (t + 1) = f (u t) := fun t => Function.iterate_succ_apply' f t z
  have huK : ∀ t, u t ∈ K := by
    intro t
    induction t with
    | zero => exact hz
    | succ t ih => rw [hsucc]; exact mutationMap_mem hW hτ0 hτ1 ih
  have hPc := continuous_potential W hτ0 hc
  have hfc : ContinuousOn f K := continuousOn_mutationMap hW
  have hKc : IsCompact K := by
    rw [hKdef, show Set.range (profileVec (M := A) (N := A)) = {z : (A → ℝ) × (A → ℝ) |
        (∀ i, 0 ≤ z.1 i) ∧ ∑ i, z.1 i = 1 ∧ (∀ j, 0 ≤ z.2 j) ∧ ∑ j, z.2 j = 1} from
      Set.ext fun z => mem_range_profileVec_iff]
    exact isCompact_simplexPair
  have hle : ∀ w ∈ K, potential W τ w ≤ potential W τ (f w) := by
    intro w hw
    by_cases h : f w = w
    · rw [h]
    · exact (potential_lt hW hτ0 hτ1 hw h).le
  have hmono : Monotone fun t => potential W τ (u t) :=
    monotone_nat_of_le_succ fun t => by rw [hsucc]; exact hle _ (huK t)
  have hbdd : BddAbove (Set.range fun t => potential W τ (u t)) := by
    obtain ⟨M, hM⟩ := hKc.bddAbove_image hPc.continuousOn
    exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨u t, huK t, rfl⟩⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ t, potential W τ (u t)
  have hclus : ∀ w, MapClusterPt w atTop u → w ∈ K ∧ f w = w := by
    intro w hw
    have hwK : w ∈ K := hKc.isClosed.mem_of_mapClusterPt hw (Eventually.of_forall huK)
    obtain ⟨ψ, hψ, hψt⟩ := hw.tendsto_subseq
    have hPw : potential W τ w = L :=
      tendsto_nhds_unique ((hPc.tendsto w).comp hψt) (hlim.comp hψ.tendsto_atTop)
    have hψ1 : Tendsto (fun k => ψ k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_succ (ψ k)) hψ.tendsto_atTop
    have h3 : Tendsto (fun k => u (ψ k + 1)) atTop (𝓝 (f w)) := by
      simp only [hsucc]
      exact (hfc w hwK).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hψt, Eventually.of_forall fun k => huK _⟩)
    have hPfw : potential W τ (f w) = L :=
      tendsto_nhds_unique ((hPc.tendsto _).comp h3) (hlim.comp hψ1)
    refine ⟨hwK, by_contra fun hne => ?_⟩
    have := potential_lt hW hτ0 hτ1 hwK hne
    linarith
  refine ⟨?_, hclus, ?_⟩
  · obtain ⟨w, -, hw⟩ := hKc.exists_mapClusterPt (f := atTop) (u := u)
      (tendsto_principal.2 (Eventually.of_forall huK))
    exact ⟨w, hw⟩
  · set F := {w | w ∈ K ∧ f w = w}
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t =>
      ha.trans_le Metric.infDist_nonneg, fun ε hε => ?_⟩
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    simp only [not_lt] at hcon
    have : NeBot (atTop ⊓ 𝓟 {t | ε ≤ Metric.infDist (u t) F}) :=
      Filter.frequently_iff_neBot.1 hcon
    obtain ⟨w, -, hw⟩ := hKc.exists_mapClusterPt
      (f := atTop ⊓ 𝓟 {t | ε ≤ Metric.infDist (u t) F}) (u := u)
      (tendsto_principal.2 ((Eventually.of_forall huK).filter_mono inf_le_left))
    have hwF : w ∈ F := hclus w (ClusterPt.mono hw (map_mono inf_le_left))
    have hC : IsClosed {v : (A → ℝ) × (A → ℝ) | ε ≤ Metric.infDist v F} :=
      isClosed_le continuous_const (Metric.continuous_infDist_pt F)
    have hwC : w ∈ {v : (A → ℝ) × (A → ℝ) | ε ≤ Metric.infDist v F} :=
      hC.mem_of_mapClusterPt hw (mem_inf_of_right (mem_principal_self _))
    simp only [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hwF] at hwC
    linarith

end Convergence

/-! ### Equilibria and the corollary -/

section Equilibria

variable {W : Matrix A A ℝ} {τ : ℝ} {z : (A → ℝ) × (A → ℝ)}

-- One locus: with `c = 1 - nτ > 0` and `τ > 0`, the frequencies `p` are fixed by
-- `pᵢ ↦ c pᵢ aᵢ / S + τ` exactly when `aᵢ / (1 - τ / pᵢ) = S / c` for every `i`. The equations
-- force every `pᵢ` to be positive: summing `pᵢ (1 - τ / pᵢ) = c pᵢ aᵢ / S` counts the alleles
-- present.
private lemma fixed_iff_aux {p a : A → ℝ} {S c : ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ha : ∀ i, 0 < a i) (hpa : ∑ i, p i * a i = S) (hS : 0 < S) (hτ : 0 < τ)
    (hc : c = 1 - (Fintype.card A : ℝ) * τ) (hc0 : 0 < c) :
    (fun i => c * (p i * a i / S) + τ) = p ↔ ∀ i, a i / (1 - τ / p i) = S / c := by
  constructor
  · intro h i
    have hi : c * (p i * a i / S) + τ = p i := congrFun h i
    have hpi : 0 < p i := by
      have : 0 ≤ c * (p i * a i / S) :=
        mul_nonneg hc0.le (div_nonneg (mul_nonneg (hp0 i) (ha i).le) hS.le)
      linarith
    have hi' : c * (p i * a i) = (p i - τ) * S := by
      have h1 : c * (p i * a i / S) = p i - τ := by linarith
      rw [← h1]
      field_simp
    have e : 1 - τ / p i = c * a i / S := by
      field_simp
      linear_combination -hi'
    rw [e]
    field_simp [(ha i).ne']
  · intro h
    have hE : ∀ i, c * a i = S * (1 - τ / p i) := by
      intro i
      have hne : 1 - τ / p i ≠ 0 := by
        intro h0
        have := h i
        rw [h0, div_zero] at this
        exact (div_pos hS hc0).ne' this.symm
      have := h i
      rw [div_eq_div_iff hne hc0.ne'] at this
      linarith
    have hcount : ∑ i, p i * (τ / p i) = τ * (univ.filter fun i => p i ≠ 0).card := by
      rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hpi : p i = 0
      · simp [hpi]
      · simp only [ne_eq, hpi, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
        field_simp
    have hsum : c * S = S * (1 - τ * (univ.filter fun i => p i ≠ 0).card) := by
      have h1 : ∑ i, p i * (c * a i) = ∑ i, p i * (S * (1 - τ / p i)) :=
        sum_congr rfl fun i _ => by rw [hE i]
      have h2 : ∑ i, p i * (c * a i) = c * S := by
        rw [← hpa, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      have h3 : ∑ i, p i * (S * (1 - τ / p i)) = S * (1 - ∑ i, p i * (τ / p i)) := by
        have h4 : ∀ i, p i * (S * (1 - τ / p i)) = S * p i - S * (p i * (τ / p i)) :=
          fun i => by ring
        rw [sum_congr rfl fun i _ => h4 i, sum_sub_distrib, ← mul_sum, ← mul_sum, hp1]
        ring
      rw [← h2, h1, h3, hcount]
    have hcard : ((univ.filter fun i => p i ≠ 0).card : ℝ) = Fintype.card A := by
      have h1 : c = 1 - τ * (univ.filter fun i => p i ≠ 0).card := by
        have := mul_right_cancel₀ hS.ne' (show c * S = (1 - τ *
          (univ.filter fun i => p i ≠ 0).card) * S by rw [hsum]; ring)
        exact this
      rw [hc] at h1
      have h2 : τ * (Fintype.card A : ℝ) = τ * (univ.filter fun i => p i ≠ 0).card := by
        linarith
      exact (mul_left_cancel₀ hτ.ne' h2).symm
    have hall : ∀ i, p i ≠ 0 := by
      have hc' : (univ.filter fun i => p i ≠ 0).card = Fintype.card A := by exact_mod_cast hcard
      have huniv := Finset.eq_univ_of_card _ hc'
      intro i
      have : i ∈ univ.filter fun i => p i ≠ 0 := by rw [huniv]; exact mem_univ i
      exact (mem_filter.1 this).2
    funext i
    have hpi : 0 < p i := (hp0 i).lt_of_ne' (hall i)
    have := hE i
    field_simp at this ⊢
    nlinarith [this]

-- With `0 < τ < 1/n`, the fixed points are the solutions of the equilibrium equations.
private lemma mutationMap_eq_self_iff (hW : ∀ i j, 0 < W i j) (hτ0 : 0 < τ)
    (hτ1 : τ < 1 / Fintype.card A) (hz : z ∈ Set.range (profileVec (M := A) (N := A))) :
    mutationMap W τ z = z ↔
      (∀ i, (W *ᵥ z.2) i / (1 - τ / z.1 i) =
        payoff W z / (1 - (Fintype.card A : ℝ) * τ)) ∧
      ∀ j, (z.1 ᵥ* W) j / (1 - τ / z.2 j) = payoff W z / (1 - (Fintype.card A : ℝ) * τ) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := mem_range_profileVec_iff.1 hz
  have hS := payoff_pos' hW hz
  have hn : (0 : ℝ) < Fintype.card A := by
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx1.trans_ne one_ne_zero)
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hc0 : 0 < 1 - (Fintype.card A : ℝ) * τ := by
    rw [lt_div_iff₀ hn] at hτ1
    linarith
  have hpa : ∑ i, z.1 i * (W *ᵥ z.2) i = payoff W z := rfl
  have hqa : ∑ j, z.2 j * (z.1 ᵥ* W) j = payoff W z := by
    rw [payoff_eq_vecMul_dotProduct, dotProduct_comm]
    rfl
  rw [Prod.ext_iff]
  exact Iff.and (fixed_iff_aux hx0 hx1 (mulVec_pos' hW hy0 hy1) hpa hS hτ0 rfl hc0)
    (fixed_iff_aux hy0 hy1 (vecMul_pos' hW hx0 hx1) hqa hS hτ0 rfl hc0)

-- Along every step from a non-fixed point, the mean fitness or the product of the allele
-- frequencies strictly increases.
private lemma payoff_lt_or_prod_lt (hW : ∀ i j, 0 < W i j) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1 / Fintype.card A) (hz : z ∈ Set.range (profileVec (M := A) (N := A)))
    (hne : mutationMap W τ z ≠ z) :
    payoff W z < payoff W (mutationMap W τ z) ∨
      (∏ i, z.1 i) * ∏ j, z.2 j <
        (∏ i, (mutationMap W τ z).1 i) * ∏ j, (mutationMap W τ z).2 j := by
  have hc : 0 ≤ 1 - (Fintype.card A : ℝ) * τ := by linarith [card_mul_le hz hτ1]
  have hz'K := mutationMap_mem hW hτ0 hτ1 hz
  have hform : ∀ w ∈ Set.range (profileVec (M := A) (N := A)), potential W τ w =
      payoff W w ^ (1 - (Fintype.card A : ℝ) * τ) * ((∏ i, w.1 i) * ∏ j, w.2 j) ^ τ := by
    intro w hw
    obtain ⟨hx0, -, hy0, -⟩ := mem_range_profileVec_iff.1 hw
    rw [potential, Real.finsetProd_rpow _ _ (fun i _ => hx0 i),
      Real.finsetProd_rpow _ _ (fun j _ => hy0 j),
      Real.mul_rpow (prod_nonneg fun i _ => hx0 i) (prod_nonneg fun j _ => hy0 j)]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hlt := potential_lt hW hτ0 hτ1 hz hne
  rw [hform z hz, hform _ hz'K] at hlt
  obtain ⟨hx'0, -, hy'0, -⟩ := mem_range_profileVec_iff.1 hz'K
  have hprod' : 0 ≤ (∏ i, (mutationMap W τ z).1 i) * ∏ j, (mutationMap W τ z).2 j :=
    mul_nonneg (prod_nonneg fun i _ => hx'0 i) (prod_nonneg fun j _ => hy'0 j)
  have := mul_le_mul (Real.rpow_le_rpow (payoff_pos' hW hz'K).le h1 hc)
    (Real.rpow_le_rpow hprod' h2 hτ0) (Real.rpow_nonneg hprod' _)
    (Real.rpow_nonneg (payoff_pos' hW hz).le _)
  linarith

end Equilibria

/-! ### The theorem -/

/-- **Potential function for two-locus haploid selection with uniform mutation.** Let `A` be a
finite set of `n` alleles at each of two loci, `W` an `A × A` matrix of positive haplotype
fitnesses, and `0 ≤ τ ≤ 1/n`. Write `Δ` for the pairs `z = (x, y)` of allele-frequency vectors,
nonnegative and each summing to `1` (`Set.range CoordinationReplicator.profileVec`), `f` for one
generation of selection followed by uniform mutation (`mutationMap W τ`), and
`P(x, y) = (xᵀ W y)^(1 - nτ) ∏ᵢ xᵢ^τ ∏ⱼ yⱼ^τ` (`potential W τ`).
1. `f` maps `Δ` into itself.
2. For every `z ∈ Δ` with `f z ≠ z`, `P(z) < P(f z)`.
3. For every `z ∈ Δ`, the orbit `t ↦ fᵗ z` has a cluster point, every cluster point is a fixed
   point of `f` in `Δ`, and the distance from `fᵗ z` to the set of fixed points of `f` in `Δ`
   tends to `0`.
4. If moreover `0 < τ < 1/n`, a point `z = (p, q) ∈ Δ` is a fixed point of `f` exactly when
   `(W q)ᵢ / (1 - τ / pᵢ) = pᵀ W q / (1 - nτ)` for every `i` and
   `(pᵀ W)ⱼ / (1 - τ / qⱼ) = pᵀ W q / (1 - nτ)` for every `j`, with `x/0` read as `0`.
5. For every `z = (x, y) ∈ Δ` with `f z ≠ z`, the mean fitness `xᵀ W y` or the product
   `∏ᵢ xᵢ ∏ⱼ yⱼ` of the allele frequencies strictly increases from `z` to `f z`.

Source's version: the source states the characterization of the equilibria in item 4 for every
`τ ≤ 1/n`.

Source: R. Mehta, I. Panageas, G. Piliouras, P. Tetali and V. V. Vazirani, *Mutation, sexual
reproduction and survival in dynamic environments*, 8th Innovations in Theoretical Computer
Science Conference (ITCS 2017), LIPIcs 67 (2017), 16:1–16:29 (the version read): Theorem 20 and
its proof in Appendix C.7 (items 2 to 4), Corollary 21 (item 5) and §3.1, where the dynamics is a
map of `Δ` to itself (item 1); arXiv:1511.01409v3 numbers the theorem and the corollary 7.2 and
7.3. -/
theorem potential_mutationMap {W : Matrix A A ℝ} (hW : ∀ i j, 0 < W i j) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / Fintype.card A) :
    (∀ z ∈ Set.range (profileVec (M := A) (N := A)),
      mutationMap W τ z ∈ Set.range profileVec) ∧
    (∀ z ∈ Set.range (profileVec (M := A) (N := A)), mutationMap W τ z ≠ z →
      potential W τ z < potential W τ (mutationMap W τ z)) ∧
    (∀ z ∈ Set.range (profileVec (M := A) (N := A)),
      (∃ w, MapClusterPt w atTop fun t => (mutationMap W τ)^[t] z) ∧
      (∀ w, MapClusterPt w atTop (fun t => (mutationMap W τ)^[t] z) →
        w ∈ Set.range profileVec ∧ mutationMap W τ w = w) ∧
      Tendsto (fun t => Metric.infDist ((mutationMap W τ)^[t] z)
        {w | w ∈ Set.range profileVec ∧ mutationMap W τ w = w}) atTop (𝓝 0)) ∧
    (0 < τ → τ < 1 / Fintype.card A → ∀ z ∈ Set.range (profileVec (M := A) (N := A)),
      (mutationMap W τ z = z ↔
        (∀ i, (W *ᵥ z.2) i / (1 - τ / z.1 i) =
          payoff W z / (1 - (Fintype.card A : ℝ) * τ)) ∧
        ∀ j, (z.1 ᵥ* W) j / (1 - τ / z.2 j) =
          payoff W z / (1 - (Fintype.card A : ℝ) * τ))) ∧
    ∀ z ∈ Set.range (profileVec (M := A) (N := A)), mutationMap W τ z ≠ z →
      payoff W z < payoff W (mutationMap W τ z) ∨
        (∏ i, z.1 i) * ∏ j, z.2 j <
          (∏ i, (mutationMap W τ z).1 i) * ∏ j, (mutationMap W τ z).2 j :=
  ⟨fun _ hz => mutationMap_mem hW hτ0 hτ1 hz,
    fun _ hz hne => potential_lt hW hτ0 hτ1 hz hne,
    fun _ hz => convergence hW hτ0 hτ1 hz,
    fun hτ hτ' _ hz => mutationMap_eq_self_iff hW hτ hτ' hz,
    fun _ hz hne => payoff_lt_or_prod_lt hW hτ0 hτ1 hz hne⟩

end Domains.Biology.PopulationGenetics.HaploidTwoLocusMutation
