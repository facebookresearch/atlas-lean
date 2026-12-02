/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Powerset

/-!
# Hu's independent-set formula for the coprimality density

The independent-set and edge-subset formulas agree prime by prime by weighted
inclusion–exclusion.

## References

* László Tóth, *On the Asymptotic Density of k-tuples of Positive Integers with Pairwise
  Non-Coprime Components*, Journal of Integer Sequences 27 (2024), Article 24.8.5, pp. 1–23,
  Theorem 1 and Theorem 7. <https://cs.uwaterloo.ca/journals/JIS/VOL27/Toth/toth27.pdf>
-/

open Finset

namespace MetaMathlibExt

namespace CoprimalityDensityIndependentSet

/-- **Weights with prescribed vertices.** Over a finite type, sum the weight of each subset,
using `z i` on the subset and `1 - z i` on its complement. If the subset must contain `A`
and avoid a disjoint set `B`, the sum is the product of the weights prescribed on `A` and `B`. -/
public lemma sum_weight_with_prescribed_vertices {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A B : Finset ι) (hAB : Disjoint A B) (z : ι → R) :
    (∑ S ∈ univ.filter (fun S : Finset ι => A ⊆ S ∧ Disjoint S B),
        (∏ i ∈ S, z i) * ∏ i ∈ univ \ S, (1 - z i)) =
      (∏ i ∈ A, z i) * ∏ i ∈ B, (1 - z i) := by
  classical
  let a (i : ι) := if i ∉ B then z i else 0
  let b (i : ι) := if i ∉ A then 1 - z i else 0
  have hprod : (∏ i, (a i + b i)) = (∏ i ∈ A, z i) * ∏ i ∈ B, (1 - z i) := by
    rw [← Fintype.prod_ite_mem A z, ← Fintype.prod_ite_mem B (fun i => 1 - z i),
      ← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases ha : i ∈ A
    · have hb : i ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
      simp [a, b, ha, hb]
    · by_cases hb : i ∈ B <;> simp [a, b, ha, hb]
  rw [← hprod, Finset.prod_add, powerset_univ, sum_filter]
  apply sum_congr rfl
  intro S _
  have hsub : (∀ i ∈ univ \ S, i ∉ A) ↔ A ⊆ S := by
    simp only [mem_sdiff, mem_univ, true_and, subset_iff]
    exact forall_congr' fun _ => not_imp_not
  have hdisj : (∀ i ∈ S, i ∉ B) ↔ Disjoint S B := by
    simp only [Finset.disjoint_left]
  simp only [a, b, Finset.prod_ite_zero, hsub, hdisj]
  by_cases hA : A ⊆ S <;> by_cases hB : Disjoint S B <;> simp [hA, hB]

/-- **Weighted edge inclusion–exclusion.** The sum over edge subsets with sign `(-1)^|F|`
and weight the product of `z i` over endpoints of `F` equals the independent-set sum,
weighted by `z i` inside each set and `1 - z i` outside. -/
public lemma sum_edges_eq_sum_independent_weighted {k : ℕ} {R : Type*} [CommRing R]
    (E : Finset (Fin k × Fin k)) (z : Fin k → R) :
    (∑ F ∈ E.powerset, (-1 : R) ^ F.card *
      ∏ i ∈ univ.filter (fun i => ∃ e ∈ F, e.1 = i ∨ e.2 = i), z i) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)),
        (∏ i ∈ S, z i) * ∏ i ∈ univ \ S, (1 - z i) := by
  classical
  let bad (e : Fin k × Fin k) := univ.filter fun S : Finset (Fin k) => e.1 ∈ S ∧ e.2 ∈ S
  let weight (S : Finset (Fin k)) := (∏ i ∈ S, z i) * ∏ i ∈ univ \ S, (1 - z i)
  have mem_inf (F : Finset (Fin k × Fin k)) (A : Fin k × Fin k → Finset (Finset (Fin k)))
      (S : Finset (Fin k)) : S ∈ F.inf A ↔ ∀ e ∈ F, S ∈ A e := by
    rw [← compl_compl (F.inf A), Finset.compl_inf]
    simp only [mem_compl, mem_sup, not_exists, not_and, not_not]
  have independent : (E.inf fun e => (bad e)ᶜ) =
      univ.filter (fun S : Finset (Fin k) => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)) := by
    ext S
    simp only [mem_inf, mem_compl, bad, mem_filter, mem_univ, true_and]
  have allBad (F : Finset (Fin k × Fin k)) :
      F.inf bad = univ.filter
        ((univ.filter fun i => ∃ e ∈ F, e.1 = i ∨ e.2 = i) ⊆ ·) := by
    ext S
    simp only [mem_inf, bad, mem_filter, mem_univ, true_and, subset_iff]
    constructor
    · rintro h i ⟨e, he, rfl | rfl⟩
      · exact (h e he).1
      · exact (h e he).2
    · intro h e he
      exact ⟨h ⟨e, he, Or.inl rfl⟩, h ⟨e, he, Or.inr rfl⟩⟩
  rw [← independent]
  change _ = ∑ S ∈ E.inf (fun e => (bad e)ᶜ), weight S
  rw [inclusion_exclusion_sum_inf_compl]
  apply sum_congr rfl
  intro F _
  rw [allBad]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have h := sum_weight_with_prescribed_vertices
    (univ.filter (fun i => ∃ e ∈ F, e.1 = i ∨ e.2 = i)) ∅ (by simp) z
  simp only [Finset.disjoint_empty_right, and_true, prod_empty, mul_one] at h
  rw [show (∑ S ∈ univ.filter _, weight S) = _ from h]

private lemma sum_edges_eq_sum_independent {k : ℕ} (E : Finset (Fin k × Fin k)) (x : ℝ) :
    (∑ F ∈ E.powerset,
      (-1 : ℝ) ^ F.card * x ^ (univ.filter fun i => ∃ e ∈ F, e.1 = i ∨ e.2 = i).card) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)),
        x ^ S.card * (1 - x) ^ (k - S.card) := by
  simpa only [prod_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] using
    sum_edges_eq_sum_independent_weighted E (fun _ => x)

private lemma sum_independent_by_card {k : ℕ} (E : Finset (Fin k × Fin k)) (x : ℝ) :
    (∑ S ∈ univ.filter (fun S : Finset (Fin k) => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)),
        x ^ S.card * (1 - x) ^ (k - S.card)) =
      ∑ m ∈ range (k + 1),
        ((univ.filter fun S : Finset (Fin k) =>
            S.card = m ∧ ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)).card : ℝ) *
          x ^ m * (1 - x) ^ (k - m) := by
  classical
  let independent := univ.filter (fun S : Finset (Fin k) => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S))
  have hcard (S : Finset (Fin k)) (_ : S ∈ independent) : S.card ∈ range (k + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ S))
  change (∑ S ∈ independent, x ^ S.card * (1 - x) ^ (k - S.card)) = _
  rw [← sum_fiberwise_of_maps_to' hcard (fun m => x ^ m * (1 - x) ^ (k - m))]
  apply sum_congr rfl
  intro m _
  simp only [independent, filter_filter, and_comm (b := _ = _), sum_const, nsmul_eq_mul, mul_assoc]

end CoprimalityDensityIndependentSet

-- The factor identity holds for every finite set of ordered pairs.
set_option linter.unusedVariables false in
/-- **Hu's independent-set formula for the coprimality density.** Let $k$ be a natural number, let
$E$ be a set of pairs $(a, b)$ with $1 \le a < b \le k$, let $G$ be the graph on $\{1, \dots, k\}$
with edge set $E$, and let $A_G$ be its coprimality density. For $0 \le m \le k$, let $i_m(G)$ be
the number of independent sets of $G$ of size $m$, that is, of sets $S \subseteq \{1, \dots, k\}$
with $|S| = m$ such that no edge of $E$ has both endpoints in $S$. Then
$$A_G = \prod_p \sum_{m=0}^{k} \frac{i_m(G)}{p^m} \left(1 - \frac{1}{p}\right)^{k-m},$$
the product running over all primes $p$.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 1 (`jis-2024-24.8.5-thm-1`). -/
public theorem coprimalityDensity_eq_independent_set_product {k : ℕ}
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) :
    coprimalityDensity E =
      ∏' p : Nat.Primes, ∑ m ∈ range (k + 1),
        ((univ.filter fun S : Finset (Fin k) =>
            S.card = m ∧ ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)).card : ℝ) /
          ((p : ℕ) : ℝ) ^ m * (1 - 1 / ((p : ℕ) : ℝ)) ^ (k - m) := by
  unfold coprimalityDensity
  apply tprod_congr
  intro p
  have h := (CoprimalityDensityIndependentSet.sum_edges_eq_sum_independent E
    (1 / ((p : ℕ) : ℝ))).trans
    (CoprimalityDensityIndependentSet.sum_independent_by_card E (1 / ((p : ℕ) : ℝ)))
  simpa only [one_div_pow, mul_one_div] using h

/-- **Euler product over independent subsets.** For a graph whose edges are oriented from the
smaller to the larger endpoint, its coprimality density is the product over primes `p` of the
sum over independent subsets. Each included vertex contributes `1 / p` and each excluded
vertex contributes `1 - 1 / p`. -/
public theorem coprimalityDensity_eq_independent_subset_product {k : ℕ}
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) :
    coprimalityDensity E =
      ∏' p : Nat.Primes,
        ∑ S ∈ univ.filter (fun S : Finset (Fin k) => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)),
          (1 / ((p : ℕ) : ℝ)) ^ S.card * (1 - 1 / ((p : ℕ) : ℝ)) ^ (k - S.card) := by
  rw [coprimalityDensity_eq_independent_set_product E hE]
  apply tprod_congr
  intro p
  symm
  simpa only [one_div_pow, mul_one_div] using
    CoprimalityDensityIndependentSet.sum_independent_by_card E (1 / ((p : ℕ) : ℝ))

end MetaMathlibExt
