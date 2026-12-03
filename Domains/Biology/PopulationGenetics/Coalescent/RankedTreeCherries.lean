/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.FMatrix
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The cherry count of an unordered ranked binary tree

An internal vertex is a cherry if its two children are leaves. In a ranked history it creates
exactly one block of size two. The block may persist for several ranks: we count distinct
blocks, not the number of partitions in which they occur. Relabeling leaves preserves the
count, so it descends to the existing quotient of histories by leaf permutations.

Disanto and Wiehe, *Exact enumeration of cherries and pitchforks in ranked trees under the
coalescent model*, §2.1 and Proposition 2, [arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3).
-/

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Finset

namespace Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

open scoped Pointwise

/-- All distinct blocks with `k` leaves occurring at any rank, counted once across ranks. -/
def blocksOfCard (k : ℕ) {n : ℕ} (L : List (Finset (Finset (Fin n)))) : Finset (Finset (Fin n)) :=
  (L.toFinset.biUnion id).filter fun B => B.card = k

/-- Relabeling the leaves permutes the selected blocks and preserves their cardinality. -/
theorem blocksOfCard_relabel (k : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (L : List (Finset (Finset (Fin n)))) :
    blocksOfCard k (L.map (σ • ·)) = σ • blocksOfCard k L := by
  ext B
  simp only [blocksOfCard, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
    id_eq, Finset.mem_smul_finset]
  constructor
  · rintro ⟨⟨_, ⟨S, hS, rfl⟩, hB⟩, hc⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_smul_finset.mp hB
    exact ⟨A, ⟨⟨S, hS, hA⟩, (Finset.card_smul_finset σ A).symm.trans hc⟩, rfl⟩
  · rintro ⟨A, ⟨⟨S, hS, hA⟩, hc⟩, rfl⟩
    exact ⟨⟨σ • S, ⟨S, hS, rfl⟩, Finset.smul_mem_smul_finset_iff σ |>.mpr hA⟩,
      (Finset.card_smul_finset σ A).trans hc⟩

/-- The number of distinct `k`-leaf blocks of a ranked shape with one sampling event. -/
def shapeBlockCount (k : ℕ) {n : ℕ} (t : RankedTreeShape n 1) : ℕ :=
  Quotient.lift (fun h : LabeledRankedHistory n 1 => (blocksOfCard k h.lineages).card)
    (by
      rintro h h' ⟨σ, e⟩
      rw [← e, blocksOfCard_relabel, Finset.card_smul_finset]) t

/-- The number of distinct `k`-leaf blocks in the partitions of a labeled ranked history. -/
def historyBlockCount (k : ℕ) {n : ℕ} (h : RankedHistory n) : ℕ :=
  (blocksOfCard k (partitionsOf h)).card

/-- Projecting a labeled history to its shape preserves the count of `k`-leaf blocks. -/
theorem shapeBlockCount_rankedTreeShape (k : ℕ) {m : ℕ} (h : RankedHistory (m + 1)) :
    shapeBlockCount k h.rankedTreeShape = historyBlockCount k h := rfl

end Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

namespace MathlibExt.Biology.PopulationGenetics.Coalescent

open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

/-- For an unordered ranked shape $t$, let $U$ be the union of the partitions of any labeled
representative: its elements are the distinct leaf blocks seen at some rank. The cherry count is
$c(t)=|\{B\in U: |B|=2\}|$. Each such block represents an internal vertex with two leaf children;
relabeling leaves preserves the count. -/
def RankedTreeShape.cherries {n : ℕ} (t : RankedTreeShape n 1) : ℕ :=
  shapeBlockCount 2 t

/-- For a labeled history $h$, let $U$ be the union of its ancestral partitions. Its cherry count
is $c(h)=|\{B\in U: |B|=2\}|$: each two-leaf block is counted once, even if it persists for
several ranks. -/
def RankedHistory.cherries {n : ℕ} (h : RankedHistory n) : ℕ :=
  historyBlockCount 2 h

@[simp] theorem RankedHistory.cherries_rankedTreeShape {m : ℕ} (h : RankedHistory (m + 1)) :
    h.rankedTreeShape.cherries = h.cherries := shapeBlockCount_rankedTreeShape 2 h

end MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

/-- Let $H_n$ be the set of ranked labeled histories on $n$ leaves, and let $c(h)$ be the
cherry count. Under random joining, the mass at $k$ is $|\{h\in H_n:c(h)=k\}|/|H_n|$.
The denominator counts histories, not unlabeled shapes. -/
def mass (n k : ℕ) : ℚ :=
  ((Finset.univ.filter (fun h : RankedHistory n => h.cherries = k)).card : ℚ) /
    Fintype.card (RankedHistory n)

/-- Each fiber has exactly its counted mass under the random-joining measure. -/
theorem randomJoining_cherries (n k : ℕ) :
    ((randomJoining n) {h | RankedHistory.cherries h = k}).toReal = (mass n k : ℝ) := by
  let s := Finset.univ.filter (fun h : RankedHistory n => h.cherries = k)
  have hs : (s : Set (RankedHistory n)) = {h | RankedHistory.cherries h = k} := by
    ext h
    simp [s]
  rw [← hs, ← MeasureTheory.sum_measure_singleton]
  simp_rw [randomJoining_singleton_eq_inv, ← card_rankedHistory]
  simp [mass, s, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- The cherry probability generating polynomial at leaf size $n$ is

$$
G_n(x)=\frac{1}{|H_n|}\sum_{h\in H_n}x^{c(h)}.
$$

Here $H_n$ is the set of equiprobable ranked labeled histories under random joining and $c(h)$
counts the cherries of $h$. Thus the coefficient of $x^k$ is the probability of $k$ cherries. -/
noncomputable def pgf (n : ℕ) : Polynomial ℚ :=
  ∑ h : RankedHistory n, Polynomial.monomial h.cherries (1 / (Fintype.card (RankedHistory n) : ℚ))

/-- Coefficient extraction from the fixed-size polynomial recovers the cherry-count marginal. -/
theorem coeff_pgf (n k : ℕ) : (pgf n).coeff k = mass n k := by
  simp only [pgf, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  simp [mass, Finset.sum_ite, div_eq_mul_inv]

/-- Substituting one for the cherry marker gives total mass one at each leaf size. -/
theorem pgf_eval_one (n : ℕ) : (pgf n).eval 1 = 1 := by
  classical
  let : Nonempty (RankedHistory n) := ⟨fun _ => Classical.ofNonempty⟩
  have hc : (Fintype.card (RankedHistory n) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [pgf, Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ hc

/-- The weighted ordinary generating function for cherries and leaf size is
$F(x,z)=\sum_{n\ge 2}G_n(x)z^n$, where $G_n$ is the cherry probability generating polynomial
under random joining on $n$ leaves. The coefficients of $z^0$ and $z^1$ are zero. -/
noncomputable def series : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => if 2 ≤ n then pgf n else 0

/-- For `n ≥ 2`, the bivariate coefficient counts cherries under random joining. -/
theorem coeff_series (n k : ℕ) (hn : 2 ≤ n) :
    ((PowerSeries.coeff n series).coeff k : ℝ) =
      ((randomJoining n) {h | RankedHistory.cherries h = k}).toReal := by
  rw [series, PowerSeries.coeff_mk, ite_eq_left hn, coeff_pgf, randomJoining_cherries]

/-- Let $H_n$ be the set of ranked labeled histories on $n$ leaves and $M(h)$ the full F matrix
of $h$. The coincidence probability is

$$
p_n=\frac{|\{(h,g)\in H_n^2:M(h)=M(g)\}|}{|H_n|^2}.
$$

The ordered pair represents two independent uniform draws. Equality of their matrices compares
ranked shapes, not just cherry counts. -/
def coincidence (n : ℕ) : ℚ :=
  let pairs := Finset.univ.filter (fun p : RankedHistory n × RankedHistory n =>
    p.1.fMatrix = p.2.fMatrix)
  (pairs.card : ℚ) / (Fintype.card (RankedHistory n) : ℚ) ^ 2

/-- The finite pair count for positive sizes is the probability that the two quotient shapes
coincide under independent random joining. -/
theorem randomJoining_coincidence (m : ℕ) :
    (((randomJoining (m + 1)).prod (randomJoining (m + 1)))
      {p : RankedHistory (m + 1) × RankedHistory (m + 1) |
        p.1.rankedTreeShape = p.2.rankedTreeShape}).toReal = (coincidence (m + 1) : ℝ) := by
  let s := Finset.univ.filter (fun p : RankedHistory (m + 1) × RankedHistory (m + 1) =>
    p.1.fMatrix = p.2.fMatrix)
  have hs : (s : Set (RankedHistory (m + 1) × RankedHistory (m + 1))) =
      {p | p.1.rankedTreeShape = p.2.rankedTreeShape} := by
    ext p
    simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (RankedHistory.fMatrix_eq_fMatrix_iff p.1 p.2).trans
      (RankedHistory.rankedTreeShape_eq_iff p.1 p.2).symm
  rw [← hs, ← MeasureTheory.sum_measure_singleton]
  have hpair (p : RankedHistory (m + 1) × RankedHistory (m + 1)) :
      ((randomJoining (m + 1)).prod (randomJoining (m + 1))) {p} =
        ((Fintype.card (RankedHistory (m + 1)) : ENNReal)⁻¹) ^ 2 := by
    obtain ⟨a, b⟩ := p
    rw [← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod,
      randomJoining_singleton_eq_inv, randomJoining_singleton_eq_inv, ← card_rankedHistory, pow_two]
  simp_rw [hpair]
  simp [coincidence, s, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]

open Classical in
/-- The probability of identical independent draws is the sum of **squared shape masses**
(Disanto and Wiehe, proof of Proposition 1). The finite image removes duplicate representatives
before summing. -/
theorem coincidence_eq_sum_sq (m : ℕ) :
    ENNReal.ofReal (coincidence (m + 1) : ℝ) =
      ∑ t ∈ (Finset.univ.image fun h : RankedHistory (m + 1) => h.rankedTreeShape :
        Finset (RankedTreeShape (m + 1) 1)),
        ((randomJoining (m + 1)) {h : RankedHistory (m + 1) | h.rankedTreeShape = t}) ^ 2 := by
  classical
  let S := Finset.univ.image (fun h : RankedHistory (m + 1) => h.rankedTreeShape)
  let fiber (t : RankedTreeShape (m + 1) 1) := {h : RankedHistory (m + 1) | h.rankedTreeShape = t}
  have he : {p : RankedHistory (m + 1) × RankedHistory (m + 1) |
      p.1.rankedTreeShape = p.2.rankedTreeShape} = ⋃ t ∈ S, fiber t ×ˢ fiber t := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop, fiber]
    constructor
    · intro h
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p.1), rfl, h.symm⟩
    · rintro ⟨t, -, ht, ht'⟩
      exact ht.trans ht'.symm
  have hd : (S : Set _).PairwiseDisjoint (fun t => fiber t ×ˢ fiber t) := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun p ha hb => hab ?_
    exact ha.1.symm.trans hb.1
  rw [← randomJoining_coincidence, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _),
    he, MeasureTheory.measure_biUnion_finset hd (fun _ _ => (Set.toFinite _).measurableSet)]
  simp only [MeasureTheory.Measure.prod_prod, pow_two, fiber, S]

end Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
