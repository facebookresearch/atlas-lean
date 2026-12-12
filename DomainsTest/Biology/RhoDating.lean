/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.RhoDating

/-!
# Tests for rho statistic dating and its two-region refinement

A three-sample lineage on three singleton links, each of unit duration, with the first
sample typed in a second region at twice the mutation rate. The singleton links form a
star phylogeny with all path sums equal to one, and the single typed sample exercises the
strict variance improvement for `m ≤ 2` as well as the star-phylogeny optimality of the
pooled estimate among convex combinations. A second configuration has two samples under a
shared internal link of duration one half and a third sample on its own link, with both
of the first two samples typed. It exercises strict improvement at `m = 2` on a non-star
phylogeny whose squared descendant-duration sum exceeds the sample count.

Source: D. M. Behar et al., "Counting the founders: the matrilineal genetic ancestry of the
Jewish Diaspora", PLoS ONE 3 (2008), e2062, Materials and Methods, coalescence estimates
and Theorem 1, https://doi.org/10.1371/journal.pone.0002062.
-/

public section

namespace DomainsTest.Biology.RhoDating

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.RhoDatingWanted
open MathlibExt.Probability.Statistics.EstimationRisk
open scoped BigOperators NNReal

private def Dlink : Fin 3 → Finset (Fin 3) := fun i => {i}

private def Ddur : Fin 3 → ℝ≥0 := fun _ => 1

private def typedSet : Finset (Fin 3) := {0}

private def counts : Fin 3 → ℕ
  | 0 => 2
  | 1 => 0
  | 2 => 1

private lemma hDesc : ∀ i, (Dlink i).Nonempty :=
  fun i => Finset.singleton_nonempty i

private lemma hTree : ∀ i j, Dlink i ⊆ Dlink j ∨ Dlink j ⊆ Dlink i ∨
    Disjoint (Dlink i) (Dlink j) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    exact Or.inl Finset.Subset.rfl
  · exact Or.inr (Or.inr (Finset.disjoint_singleton.mpr hij))

private lemma hRoot : ∀ i, Dlink i ≠ Finset.univ := by
  intro i h
  have hc := congrArg Finset.card h
  simp only [Dlink, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
    at hc
  omega

private lemma hPaths : ∀ a : Fin 3,
    (∑ i, if a ∈ Dlink i then Ddur i else 0) = 1 := by
  intro a
  have hterm : ∀ i : Fin 3, (if a ∈ Dlink i then Ddur i else (0 : ℝ≥0))
      = (if a = i then 1 else 0) := by
    intro i
    simp only [Dlink, Ddur, Finset.mem_singleton]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq Finset.univ a (fun _ => (1 : ℝ≥0))]
  simp [Finset.mem_univ]

private lemma hm : typedSet.card = 1 := by decide

private example : weightedMutations (fun _ => 1) counts = 3 := by
  simp [weightedMutations, Fin.sum_univ_three, counts]
  norm_num

private example : rho 3 (fun _ => 1) counts = 1 := by
  simp [rho, weightedMutations, Fin.sum_univ_three, counts]
  norm_num

private example : regionTime 3 1 (fun _ => 1) counts = 1 := by
  simp [regionTime, rho, weightedMutations, Fin.sum_univ_three, counts]
  norm_num

private example : pooledTime 3 1 1 2 (fun _ => 1)
    (fun i => (Dlink i ∩ typedSet).card) counts counts = 1 := by
  simp [pooledTime, weightedMutations, Fin.sum_univ_three, counts, Dlink, typedSet]
  norm_num

private theorem three_link_unbiased {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin 3 × Bool) → Ω → ℕ)
    (hPoisson : ∀ (t : ℝ≥0) (i : Fin 3) (b : Bool),
      ∃ N : ℝ≥0 → Ω → ℕ,
        IsPoissonProcess N (if b then 2 else 1) (P t : Measure Ω) ∧
          X (i, b) =ᵐ[(P t : Measure Ω)] N (t * Ddur i))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω)) :
    IsUnbiased (fun ω => regionTime 3 1 (fun i => (Dlink i).card)
      (fun i => X (i, false) ω)) P (fun t => (t : ℝ))
    ∧ IsUnbiased (fun ω => regionTime 1 2 (fun i => (Dlink i ∩ typedSet).card)
      (fun i => X (i, true) ω)) P (fun t => (t : ℝ))
    ∧ IsUnbiased (fun ω => pooledTime 3 1 1 2 (fun i => (Dlink i).card)
      (fun i => (Dlink i ∩ typedSet).card) (fun i => X (i, false) ω)
      (fun i => X (i, true) ω)) P (fun t => (t : ℝ)) := by
  have h := rho_dating_two_region_refinement 3 1 3 Dlink Ddur typedSet 1 2 P X
    hDesc hTree hRoot hPaths hm (by decide) (by decide) (by norm_num)
    (by norm_num) hPoisson hIndep
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem three_link_strict {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin 3 × Bool) → Ω → ℕ)
    (hPoisson : ∀ (t : ℝ≥0) (i : Fin 3) (b : Bool),
      ∃ N : ℝ≥0 → Ω → ℕ,
        IsPoissonProcess N (if b then 2 else 1) (P t : Measure Ω) ∧
          X (i, b) =ᵐ[(P t : Measure Ω)] N (t * Ddur i))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω))
    (t : ℝ≥0) (ht : 0 < t) :
    variance (fun ω => pooledTime 3 1 1 2 (fun i => (Dlink i).card)
      (fun i => (Dlink i ∩ typedSet).card) (fun i => X (i, false) ω)
      (fun i => X (i, true) ω)) (P t : Measure Ω)
    < variance (fun ω => regionTime 3 1 (fun i => (Dlink i).card)
      (fun i => X (i, false) ω)) (P t : Measure Ω) := by
  have h := rho_dating_two_region_refinement 3 1 3 Dlink Ddur typedSet 1 2 P X
    hDesc hTree hRoot hPaths hm (by decide) (by decide) (by norm_num)
    (by norm_num) hPoisson hIndep
  exact h.2.2.2.2.1 (by decide) t ht

private theorem three_link_star {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin 3 × Bool) → Ω → ℕ)
    (hPoisson : ∀ (t : ℝ≥0) (i : Fin 3) (b : Bool),
      ∃ N : ℝ≥0 → Ω → ℕ,
        IsPoissonProcess N (if b then 2 else 1) (P t : Measure Ω) ∧
          X (i, b) =ᵐ[(P t : Measure Ω)] N (t * Ddur i))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : ℝ≥0) :
    IsUnbiased (fun ω => a * regionTime 3 1 (fun i => (Dlink i).card)
      (fun i => X (i, false) ω)
      + (1 - a) * regionTime 1 2 (fun i => (Dlink i ∩ typedSet).card)
        (fun i => X (i, true) ω)) P (fun t => (t : ℝ))
    ∧ variance (fun ω => pooledTime 3 1 1 2 (fun i => (Dlink i).card)
      (fun i => (Dlink i ∩ typedSet).card) (fun i => X (i, false) ω)
      (fun i => X (i, true) ω)) (P t : Measure Ω)
    ≤ variance (fun ω => a * regionTime 3 1 (fun i => (Dlink i).card)
      (fun i => X (i, false) ω)
      + (1 - a) * regionTime 1 2 (fun i => (Dlink i ∩ typedSet).card)
        (fun i => X (i, true) ω)) (P t : Measure Ω) := by
  have hStar : ∀ i, 0 < Ddur i → (Dlink i).card = 1 :=
    fun i _ => Finset.card_singleton i
  have h := rho_dating_two_region_refinement 3 1 3 Dlink Ddur typedSet 1 2 P X
    hDesc hTree hRoot hPaths hm (by decide) (by decide) (by norm_num)
    (by norm_num) hPoisson hIndep
  have h6 := h.2.2.2.2.2 hStar a ha0 ha1
  exact ⟨h6.1, h6.2 t⟩

private def nonStarLinks : Fin 4 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {0}
  | 2 => {1}
  | 3 => {2}

private noncomputable def nonStarDur : Fin 4 → ℝ≥0
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 1

private def nonStarTyped : Finset (Fin 3) := {0, 1}

private lemma nonStarDesc : ∀ i, (nonStarLinks i).Nonempty := by decide

private lemma nonStarTree : ∀ i j,
    nonStarLinks i ⊆ nonStarLinks j ∨ nonStarLinks j ⊆ nonStarLinks i ∨
      Disjoint (nonStarLinks i) (nonStarLinks j) := by decide

private lemma nonStarRoot : ∀ i, nonStarLinks i ≠ Finset.univ := by decide

private lemma nonStarPaths : ∀ a : Fin 3,
    (∑ i, if a ∈ nonStarLinks i then nonStarDur i else 0) = 1 := by
  intro a
  fin_cases a <;> norm_num [Fin.sum_univ_succ, nonStarLinks, nonStarDur]

private example : (∑ i, ((nonStarLinks i).card : ℝ) ^ 2 * (nonStarDur i : ℝ))
    = 4 := by
  norm_num [Fin.sum_univ_succ, nonStarLinks, nonStarDur]

private theorem four_link_strict {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin 4 × Bool) → Ω → ℕ)
    (hPoisson : ∀ (t : ℝ≥0) (i : Fin 4) (b : Bool),
      ∃ N : ℝ≥0 → Ω → ℕ,
        IsPoissonProcess N (if b then 2 else 1) (P t : Measure Ω) ∧
          X (i, b) =ᵐ[(P t : Measure Ω)] N (t * nonStarDur i))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω))
    (t : ℝ≥0) (ht : 0 < t) :
    variance (fun ω => pooledTime 3 2 1 2 (fun i => (nonStarLinks i).card)
      (fun i => (nonStarLinks i ∩ nonStarTyped).card) (fun i => X (i, false) ω)
      (fun i => X (i, true) ω)) (P t : Measure Ω)
    < variance (fun ω => regionTime 3 1 (fun i => (nonStarLinks i).card)
      (fun i => X (i, false) ω)) (P t : Measure Ω) := by
  have h := rho_dating_two_region_refinement 3 2 4 nonStarLinks nonStarDur nonStarTyped
    1 2 P X nonStarDesc nonStarTree nonStarRoot nonStarPaths (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) hPoisson hIndep
  exact h.2.2.2.2.1 (by decide) t ht

end DomainsTest.Biology.RhoDating
