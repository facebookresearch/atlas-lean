/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.FusionFissionBlockInterchangeModel
import Mathlib.Tactic.Linarith

/-!
# Closed-form fusion, fission and block-interchange distance

For circular genomes on the same `n` genes, modelled as permutations whose cycles are the
chromosomes, the minimum number of fusions, fissions and block-interchanges transforming `α`
into `I` is `(n - f(I α⁻¹) + χ(α) + χ(I)) / 2 - ω`, where `f` and `χ` count cycles, fixed points
included, and `ω` is the number of connected components of the graph joining chromosomes of `α`
and of `I` that share a gene. This file states the page's results together; they are proved in
`FusionFissionBlockInterchangeModel` and, for transpositions, in `MathlibExt`'s
`TranspositionCycleCount`.

## Main statement

* `closed_form_fusion_fission_block_interchange_distance`: how a 2-cycle joins or splits
  chromosomes, the transposition lower bound, the symmetry of the distance, an optimal scenario
  in canonical order, the numbers of events of each kind when the graph is connected, and the
  closed form of the distance, after C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, BMC
  Bioinformatics 7 (2006), 295.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FusionFissionBlockInterchange

open Equiv Equiv.Perm MetaMathlibExt

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Closed-form fusion, fission and block-interchange distance.**
A genome whose genes form a finite set `E` with `n` elements, on circular chromosomes, is a
permutation `α` of `E` whose cycles, fixed points included, are its chromosomes, each listing its
genes in cyclic order; `χ(α) = f(α)` is `cycleQuotientCount α`, the number of cycles of `α`
counting fixed points. Fusions, fissions and block-interchanges are as in `IsEvent`, scenarios as
in `IsScenario`, and `d(α, I) = distance α I` is the minimum number of events transforming `α`
into a genome `I` on the same genes. The graph `G(α, I) = chromosomeGraph α I` joins a chromosome
of `α` to a chromosome of `I` when they share a gene; let `ω` be its number of connected
components. For an equivalence relation `s` on `E`, the classes of
`s ⊔ SameCycle.setoid (swap x y)` are those of `s` with the classes of `x` and `y` merged. Then:

1. (2-cycles and block-interchanges.) Let `x ≠ y`. If `x` and `y` lie on different cycles of `α`,
   the cycles of `swap x y * α` are those of `α` with the cycles of `x` and `y` merged, and
   `f(swap x y * α) = f(α) - 1`. If they lie on the same cycle, they lie on different cycles of
   `swap x y * α`, the cycles of `α` are those of `swap x y * α` with the cycles of `x` and `y`
   merged, and `f(swap x y * α) = f(α) + 1`. A block-interchange keeps the set of genes of every
   chromosome.
2. (Transposition lower bound.) If `σ` is the product of a list of `m` transpositions, then
   `n - f(σ) ≤ m`.
3. (Symmetry.) `d(α, I) = d(I, α)`.
4. (Canonical order.) Some scenario of length `d(α, I)` transforming `α` into `I` consists of
   fusions, then block-interchanges, then fissions.
5. (Connected graph.) If `G(α, I)` is connected, every scenario of length `d(α, I)` transforming
   `α` into `I` has `n_fu = χ(α) - 1` fusions, `n_fi = χ(I) - 1` fissions and
   `n_bi = (n - f(I α⁻¹) - n_fu - n_fi) / 2` block-interchanges, computed in `ℚ`; by item 4, one of
   them is in canonical order.
6. (Closed form.) `d(α, I) = (n - f(I α⁻¹) + χ(α) + χ(I)) / 2 - ω`, computed in `ℚ`.

The source also computes such a scenario in `O(n²)` time (Algorithm Sorting-by-ffbi); that
running time is not part of this statement.

Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295:
Lemma 1 (item 2), Lemma 2 (item 3), Lemmas 3 and 4 (item 4), Lemma 7 (item 5, stated there for an
optimal scenario in canonical order) and Theorem 1 with the counts of Algorithm Sorting-by-ffbi
(item 6). The description of fusions and fissions by 2-cycles (item 1), which the source takes
from J. Meidanis and Z. Dias, and that of block-interchanges as two 2-cycles, which it takes from
Y. C. Lin, C. L. Lu, H.-Y. Chang and C. Y. Tang, are in its Methods. -/
theorem closed_form_fusion_fission_block_interchange_distance :
    (∀ (α : Perm E) (x y : E), x ≠ y →
      (¬ α.SameCycle x y →
        SameCycle.setoid (swap x y * α) = SameCycle.setoid α ⊔ SameCycle.setoid (swap x y) ∧
          cycleQuotientCount (swap x y * α) + 1 = cycleQuotientCount α) ∧
      (α.SameCycle x y →
        ¬ (swap x y * α).SameCycle x y ∧
          SameCycle.setoid α = SameCycle.setoid (swap x y * α) ⊔ SameCycle.setoid (swap x y) ∧
          cycleQuotientCount (swap x y * α) = cycleQuotientCount α + 1)) ∧
    (∀ α β : Perm E, IsEvent .blockInterchange α β → SameCycle.setoid β = SameCycle.setoid α) ∧
    (∀ (σ : Perm E) (l : List (Perm E)), (∀ τ ∈ l, τ.IsSwap) → l.prod = σ →
      Fintype.card E - cycleQuotientCount σ ≤ l.length) ∧
    (∀ α I : Perm E, distance α I = distance I α) ∧
    (∀ α I : Perm E, ∃ a b c : ℕ,
      IsScenario α I (List.replicate a .fusion ++ List.replicate b .blockInterchange ++
        List.replicate c .fission) ∧ a + b + c = distance α I) ∧
    (∀ α I : Perm E, (chromosomeGraph α I).Connected →
      ∀ ks : List EventKind, IsScenario α I ks → ks.length = distance α I →
        (ks.count .fusion : ℚ) = cycleQuotientCount α - 1 ∧
        (ks.count .fission : ℚ) = cycleQuotientCount I - 1 ∧
        (ks.count .blockInterchange : ℚ) =
          ((Fintype.card E : ℚ) - cycleQuotientCount (I * α⁻¹) - (cycleQuotientCount α - 1) -
            (cycleQuotientCount I - 1)) / 2) ∧
    (∀ α I : Perm E, (distance α I : ℚ) =
      ((Fintype.card E : ℚ) - cycleQuotientCount (I * α⁻¹) + cycleQuotientCount α +
        cycleQuotientCount I) / 2 - Nat.card (chromosomeGraph α I).ConnectedComponent) := by
  refine ⟨fun α x y hxy => ⟨fun h => ⟨sameCycle_setoid_swap_mul_of_not_sameCycle h,
      cycleQuotientCount_swap_mul_of_not_sameCycle h⟩,
    fun h => ⟨fun h' => (sameCycle_swap_mul_iff hxy).1 h' h, sameCycle_setoid_eq_swap_mul_sup h,
      cycleQuotientCount_swap_mul_of_sameCycle hxy h⟩⟩,
    fun α β h => sameCycle_setoid_of_isEvent_blockInterchange h,
    fun σ l hl hσ => hσ ▸ card_sub_cycleQuotientCount_le_length hl,
    distance_comm, fun α I => ?_, fun α I hG ks hks hlen => ?_, fun α I => ?_⟩
  · obtain ⟨b, hsc, hb⟩ := exists_canonical α I
    refine ⟨_, b, _, hsc, ?_⟩
    have h₁ := two_mul_distance_add α I
    have h₂ := componentCount_le_left α I
    have h₃ := componentCount_le_right α I
    have h₄ := cycleQuotientCount_le_card (I * α⁻¹)
    omega
  · have hω : componentCount α I = 1 := (chromosomeGraph_connected_iff α I).1 hG
    obtain ⟨hfu, hfi, hbi⟩ := count_of_length_eq_distance hks hlen
    have hα := componentCount_le_left α I
    have hI := componentCount_le_right α I
    rw [hω] at hfu hfi hbi hα hI
    have hbi' : (2 * ks.count .blockInterchange : ℚ) + ((cycleQuotientCount α - 1 : ℕ) : ℚ) +
        ((cycleQuotientCount I - 1 : ℕ) : ℚ) + cycleQuotientCount (I * α⁻¹) = Fintype.card E := by
      exact_mod_cast hbi
    rw [Nat.cast_sub hα, Nat.cast_sub hI, Nat.cast_one] at hbi'
    refine ⟨by rw [hfu, Nat.cast_sub hα, Nat.cast_one], by rw [hfi, Nat.cast_sub hI, Nat.cast_one],
      by linarith⟩
  · have h := two_mul_distance_add α I
    have h₄ := cycleQuotientCount_le_card (I * α⁻¹)
    rw [natCard_connectedComponent_chromosomeGraph]
    have h' : (2 * ((distance α I : ℚ) + componentCount α I)) =
        ((Fintype.card E - cycleQuotientCount (I * α⁻¹) : ℕ) : ℚ) + cycleQuotientCount α +
          cycleQuotientCount I := by exact_mod_cast h
    rw [Nat.cast_sub h₄] at h'
    linarith

end Domains.Biology.ComputationalBiology.FusionFissionBlockInterchange
