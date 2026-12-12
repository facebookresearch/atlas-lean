/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import MathlibExt.Combinatorics.Ramsey

/-!
# Splitting sets with bounded representation counts (Erdős Problem 328)

`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.sumRepCount`
counts ordered additive representations, and
[`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.boundedRepresentationPartition`](https://www.erdosproblems.com/328)
states the proposed uniform partition property for integer bounds at least three.

The private encodings are
`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.edgeDigits`,
`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.edgeValue`, and
`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.edgeSet`.
`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.edgeValue_injective`
and
`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.edge_subset_of_sum_eq`
control collisions, and
`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.edgeSet_bound`
bounds all representation counts.
`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.edgeValue_complement`
and
`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.monochromatic_count`
turn a monochromatic four-vertex set into six representations.

## Main results

* [`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.boundedRepresentationPartition_refuted`](https://www.erdosproblems.com/328)
  refutes that property using the bound six. Two-element vertex subsets are encoded in base
  three. Each sum has at most six representations, whereas Ramsey's theorem forces the six
  edges on four vertices into one part.

Source: T. F. Bloom, Erdős Problems, Problem #328, https://www.erdosproblems.com/328 (page last
edited 6 April 2026; read 9 December 2026 from a copy crawled 28 November 2026; the live page
returned errors). UnsolvedMath record UM-30006825 (`EP-328`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
J. Nešetřil and V. Rödl, Two proofs in combinatorial number theory, Proc. Amer. Math. Soc.
(1985), 185–188. P. Erdős, Some applications of Ramsey's theorem to additive number theory,
European J. Combin. (1980), 43–46.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted

open Classical in
/-- `1_A ∗ 1_A (n)`: the number of ordered pairs `(a, b) ∈ A × A` with `a + b = n`, counted by
the first entry `a ∈ [0, n]`. -/
noncomputable def sumRepCount (A : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card

/-
`1_A ∗ 1_A(n)` counts ordered pairs. `C` ranges over integers `C ≥ 3`: for non-integer `C` the
single part `A` already works, and for `C = 1, 2` the claim fails for trivial reasons (a singleton,
resp. an infinite Sidon set), which would make the refutation vacuous; the record says Erdős had
shown the answer is no for `C = 3, 4` and infinitely many other values of `C`. formal-conjectures
`ErdosProblems/328.lean` quantifies over all `C > 0`, so its refutation is witnessed by `C = 1` (no
code imported).
-/

/-- Erdős Problem 328 (Erdős-Newman) for integers `C ≥ 3`: there is `t = t(C)` such that every
`A ⊆ ℕ` with `1_A ∗ 1_A ≤ C` is a disjoint union of `t` sets `A_i` with
`1_{A_i} ∗ 1_{A_i} < C`. -/
def boundedRepresentationPartition : Prop :=
  ∀ C : ℕ, 3 ≤ C → ∃ t : ℕ, ∀ A : Set ℕ, (∀ n, sumRepCount A n ≤ C) →
    ∃ P : Fin t → Set ℕ, (⋃ i, P i) = A ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      ∀ i n, sumRepCount (P i) n < C

private def edgeDigits {N : ℕ} (s : Finset (Fin N)) : Fin N → ℕ :=
  fun i => if i ∈ s then 1 else 0

private noncomputable def edgeValue {N : ℕ} (s : Finset (Fin N)) : ℕ :=
  Behrend.map 3 (edgeDigits s)

private theorem edgeValue_injective {N : ℕ} :
    Function.Injective (edgeValue : Finset (Fin N) → ℕ) := by
  intro s t h
  have hd := Behrend.map_injOn (d := 3)
    (x₁ := edgeDigits s) (x₂ := edgeDigits t)
    (by intro i; simp [edgeDigits]; split <;> omega)
    (by intro i; simp [edgeDigits]; split <;> omega) h
  ext i
  have hi := congrFun hd i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [edgeDigits]

private theorem edge_subset_of_sum_eq {N : ℕ} (s t u v : Finset (Fin N))
    (h : edgeValue s + edgeValue t = edgeValue u + edgeValue v) : s ⊆ u ∪ v := by
  have hd := Behrend.map_injOn (d := 3)
    (x₁ := edgeDigits s + edgeDigits t) (x₂ := edgeDigits u + edgeDigits v)
    (by intro i; simp only [Pi.add_apply, edgeDigits]; split <;> split <;> omega)
    (by intro i; simp only [Pi.add_apply, edgeDigits]; split <;> split <;> omega)
    (by simpa only [map_add, edgeValue] using h)
  intro i hi
  have he := congrFun hd i
  by_contra hn
  have hu : i ∉ u := fun hu => hn (Finset.mem_union.mpr (Or.inl hu))
  have hv : i ∉ v := fun hv => hn (Finset.mem_union.mpr (Or.inr hv))
  simp [edgeDigits, hi, hu, hv] at he

private def edgeSet (N : ℕ) : Set ℕ :=
  {a | ∃ s : Finset (Fin N), s.card = 2 ∧ edgeValue s = a}

private theorem edgeSet_bound (N n : ℕ) : sumRepCount (edgeSet N) n ≤ 6 := by
  classical
  let R := (Finset.range (n + 1)).filter fun a => a ∈ edgeSet N ∧ n - a ∈ edgeSet N
  change R.card ≤ 6
  by_cases hR : R.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hR
    obtain ⟨ha₀n, ⟨s₀, hs₀, hvs₀⟩, t₀, ht₀, hvt₀⟩ := Finset.mem_filter.mp ha₀
    have hn₀ : edgeValue s₀ + edgeValue t₀ = n := by
      have := Finset.mem_range.mp ha₀n
      omega
    have repr (a : ℕ) (ha : a ∈ R) :
        ∃ s : Finset (Fin N), s.card = 2 ∧ edgeValue s = a ∧ s ⊆ s₀ ∪ t₀ := by
      obtain ⟨han, ⟨s, hs, hvs⟩, t, ht, hvt⟩ := Finset.mem_filter.mp ha
      refine ⟨s, hs, hvs, edge_subset_of_sum_eq s t s₀ t₀ ?_⟩
      have := Finset.mem_range.mp han
      omega
    let f (a : ℕ) : Finset (Fin N) := if ha : a ∈ R then (repr a ha).choose else ∅
    have hf (a : ℕ) (ha : a ∈ R) :
        (f a).card = 2 ∧ edgeValue (f a) = a ∧ f a ⊆ s₀ ∪ t₀ := by
      simpa only [f, dite_eq_left ha] using (repr a ha).choose_spec
    calc
      R.card ≤ ((s₀ ∪ t₀).powersetCard 2).card := by
        apply Finset.card_le_card_of_injOn f
        · intro a ha
          exact Finset.mem_powersetCard.mpr ⟨(hf a ha).2.2, (hf a ha).1⟩
        · intro a ha b hb hab
          rw [← (hf a ha).2.1, ← (hf b hb).2.1, hab]
      _ ≤ 6 := by
        rw [Finset.card_powersetCard]
        have hc : (s₀ ∪ t₀).card ≤ 4 := by
          have := Finset.card_union_le s₀ t₀
          omega
        exact (Nat.choose_le_choose 2 hc).trans_eq (by decide)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.card_empty, Nat.zero_le]

private theorem edgeValue_complement {N : ℕ} (S T : Finset (Fin N)) (hT : T ⊆ S) :
    edgeValue T + edgeValue (S \ T) = edgeValue S := by
  unfold edgeValue
  rw [← map_add]
  congr 1
  funext i
  by_cases hi : i ∈ T
  · simp [edgeDigits, hi, hT hi]
  · simp [edgeDigits, hi]

private theorem monochromatic_count {N : ℕ} (S : Finset (Fin N)) (hS : S.card = 4)
    (A : Set ℕ) (hA : ∀ T ∈ S.powersetCard 2, edgeValue T ∈ A) :
    6 ≤ sumRepCount A (edgeValue S) := by
  classical
  have hc : (S.powersetCard 2).card = 6 := by
    rw [Finset.card_powersetCard, hS]
    decide
  rw [← hc]
  apply Finset.card_le_card_of_injOn edgeValue
  · intro T hT
    obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
    have hcomp : S \ T ∈ S.powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hTS, hS, hTc]
    have he := edgeValue_complement S T hTS
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), hA T hT, ?_⟩
    have hn : edgeValue S - edgeValue T = edgeValue (S \ T) := by omega
    rw [hn]
    exact hA _ hcomp
  · exact edgeValue_injective.injOn

/-- **Sets with bounded representation counts need not split.** Erdős Problem 328
(Erdős–Newman) fails for integer bounds: it is not the case that for every integer $C \ge 3$
there is $t$ such that every $A \subseteq \mathbb{N}$ with $1_A * 1_A(n) \le C$ for all $n$ is a
disjoint union of $t$ sets $A_i$ with $1_{A_i} * 1_{A_i}(n) < C$ for all $i$ and $n$. Here
$1_A * 1_A(n)$ counts the ordered pairs $(a, b) \in A \times A$ with $a + b = n$.

T. F. Bloom, Erdős Problems, Problem #328, https://www.erdosproblems.com/328 (page last edited
6 April 2026; read 9 December 2026 from a copy crawled 28 November 2026; the live page returned
errors), records that Erdős had shown the answer is no for $C = 3, 4$ and infinitely many other
values of $C$ (P. Erdős, Some applications of Ramsey's theorem to additive number theory,
European J. Combin. (1980), 43–46), and that Nešetřil and Rödl have shown the answer is no for
all $C$, even if $t$ is also allowed to depend on $A$ (J. Nešetřil and V. Rödl, Two proofs in
combinatorial number theory, Proc. Amer. Math. Soc. (1985), 185–188).
-/
public theorem boundedRepresentationPartition_refuted : ¬ boundedRepresentationPartition := by
  classical
  intro h
  obtain ⟨t, ht⟩ := h 6 (by omega)
  have htpos : 0 < t := by
    by_contra hn
    have htzero : t = 0 := by omega
    subst t
    obtain ⟨P, hP, _, _⟩ := ht (edgeSet 2) (edgeSet_bound 2)
    have hm : edgeValue (Finset.univ : Finset (Fin 2)) ∈ ⋃ i, P i := by
      rw [hP]
      exact ⟨Finset.univ, by simp, rfl⟩
    simp at hm
  obtain ⟨N, hN⟩ := MathlibExt.Combinatorics.Ramsey.ramsey_two_uniform
    (k := 4) htpos
  obtain ⟨P, hP, _, hb⟩ := ht (edgeSet N) (edgeSet_bound N)
  have cover (s : Finset (Fin N)) (hs : s.card = 2) : ∃ i, edgeValue s ∈ P i := by
    apply Set.mem_iUnion.mp
    rw [hP]
    exact ⟨s, hs, rfl⟩
  let color (s : Finset (Fin N)) : Fin t :=
    if hs : s.card = 2 then (cover s hs).choose else ⟨0, htpos⟩
  obtain ⟨S, hS, c, hc⟩ := hN color
  have hmono : ∀ T ∈ S.powersetCard 2, edgeValue T ∈ P c := by
    intro T hT
    have hTc := (Finset.mem_powersetCard.mp hT).2
    have hm : edgeValue T ∈ P (color T) := by
      simpa only [color, dite_eq_left hTc] using (cover T hTc).choose_spec
    rwa [hc T hT] at hm
  exact (Nat.not_lt_of_ge (monochromatic_count S hS (P c) hmono)) (hb c _)

end MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted
