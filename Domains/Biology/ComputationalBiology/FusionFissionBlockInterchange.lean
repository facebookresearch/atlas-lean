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
  in canonical order, the numbers of events of each kind when the graph is connected, the closed
  form of the distance, and the algorithm `canonicalScenario` that computes an optimal scenario
  in canonical order, after C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, BMC Bioinformatics 7
  (2006), 295.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FusionFissionBlockInterchange

open Equiv Equiv.Perm MetaMathlibExt

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Closed-form fusion, fission and block-interchange distance.**
A genome whose genes form a finite set `E` with `n` elements, on circular chromosomes, is a
permutation `α` of `E` whose cycles, fixed points included, are its chromosomes, each listing its
genes in cyclic order; `χ(α) = f(α)` is `cycleQuotientCount α`, the number of cycles of `α`
counting fixed points, and permutations compose as maps, `(β * α) x = β (α x)`. One event of kind
`k` transforms `α` into `β` (`IsEvent k α β`) when it is a fusion, `β = swap x y * α` with `x` and
`y` on different chromosomes of `α`; a fission, `β = swap x y * α` with `x ≠ y` on one chromosome
of `α`; or a block-interchange, `β = swap u v * swap x y * α` with `x ≠ y`, with `x`, `y`, `u`, `v`
on one chromosome of `α`, and with `u` and `v` on different chromosomes of `swap x y * α` (a
chromosome split in two and its two pieces joined again, which exchanges two non-overlapping
blocks). A scenario `IsScenario α steps β` is a list of steps `(k, γ)`, each an event of kind `k`
from the genome before it (`α` for the first) that produces `γ`, the last producing `β`; and
`d(α, I) = distance α I` is the least length of a scenario transforming `α` into a genome `I` on
the same genes. The graph `G(α, I) = chromosomeGraph α I` has the chromosomes of `α` and those of
`I` as vertices, a chromosome of `α` being adjacent to a chromosome of `I` when they share a gene;
let `ω` be its number of connected components. For an equivalence relation `s` on `E`, the classes
of `s ⊔ SameCycle.setoid (swap x y)` are those of `s` with the classes of `x` and `y` merged.
Then:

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
7. (Computing the scenario.) For every list `genes` containing every gene, the explicit algorithm
   `canonicalScenario genes α I` returns a scenario as in item 4: it transforms `α` into `I`, has
   length `d(α, I)`, and consists of fusions, then block-interchanges, then fissions. The algorithm
   fuses along the first pair of genes, in the order of `genes`, that share a cycle of `I α⁻¹` but
   no chromosome of the current genome `α`, while there is one, giving `α'`; does the same from `I`
   towards `α'`, giving `I'`, and reads these fusions backwards as fissions from `I'` to `I`; and
   in between, while some gene is moved by `I' α⁻¹`, applies the block-interchange made of the
   split along the first such gene `x` and `(I' α⁻¹) x` and of the join along the first pair of
   genes that share a cycle of the new quotient but no chromosome.

The source computes such a scenario in `O(n²)` time (Algorithm Sorting-by-ffbi); no running time is
part of this statement.

Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295:
Lemma 1 (item 2), Lemma 2 (item 3), Lemmas 3 and 4 (item 4), Lemma 7 (item 5, stated there for an
optimal scenario in canonical order), Algorithm Sorting-by-ffbi, Steps 2.2 and 4, which output
`d(α, I)` as a sum over the connected components, with the proof of Theorem 1 (item 6), and that
algorithm, of which `canonicalScenario` is a variant (item 7).
The description of fusions and fissions by 2-cycles (item 1), which the source takes from
J. Meidanis and Z. Dias, and that of block-interchanges as two 2-cycles, which it takes from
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
    (∀ α I : Perm E, ∃ steps : List (EventKind × Perm E),
      IsScenario α steps I ∧ steps.length = distance α I ∧
      ∃ a b c : ℕ, steps.map Prod.fst = List.replicate a .fusion ++
        List.replicate b .blockInterchange ++ List.replicate c .fission) ∧
    (∀ α I : Perm E, (chromosomeGraph α I).Connected →
      ∀ steps : List (EventKind × Perm E), IsScenario α steps I → steps.length = distance α I →
        ((steps.map Prod.fst).count .fusion : ℚ) = cycleQuotientCount α - 1 ∧
        ((steps.map Prod.fst).count .fission : ℚ) = cycleQuotientCount I - 1 ∧
        ((steps.map Prod.fst).count .blockInterchange : ℚ) =
          ((Fintype.card E : ℚ) - cycleQuotientCount (I * α⁻¹) - (cycleQuotientCount α - 1) -
            (cycleQuotientCount I - 1)) / 2) ∧
    (∀ α I : Perm E, (distance α I : ℚ) =
      ((Fintype.card E : ℚ) - cycleQuotientCount (I * α⁻¹) + cycleQuotientCount α +
        cycleQuotientCount I) / 2 - Nat.card (chromosomeGraph α I).ConnectedComponent) ∧
    (∀ (genes : List E), (∀ x, x ∈ genes) → ∀ α I : Perm E,
      IsScenario α (canonicalScenario genes α I) I ∧
      (canonicalScenario genes α I).length = distance α I ∧
      ∃ a b c : ℕ, (canonicalScenario genes α I).map Prod.fst = List.replicate a .fusion ++
        List.replicate b .blockInterchange ++ List.replicate c .fission) := by
  have hcomputed : ∀ (genes : List E), (∀ x, x ∈ genes) → ∀ α I : Perm E,
      IsScenario α (canonicalScenario genes α I) I ∧
      (canonicalScenario genes α I).length = distance α I ∧
      ∃ a b c : ℕ, (canonicalScenario genes α I).map Prod.fst = List.replicate a .fusion ++
        List.replicate b .blockInterchange ++ List.replicate c .fission := by
    intro genes hg α I
    obtain ⟨hsc, b, hks, -⟩ := canonicalScenario_spec hg α I
    exact ⟨hsc, length_canonicalScenario hg α I, _, b, _, hks⟩
  refine ⟨fun α x y hxy => ⟨fun h => ⟨sameCycle_setoid_swap_mul_of_not_sameCycle h,
      cycleQuotientCount_swap_mul_of_not_sameCycle h⟩,
    fun h => ⟨fun h' => (sameCycle_swap_mul_iff hxy).1 h' h, sameCycle_setoid_eq_swap_mul_sup h,
      cycleQuotientCount_swap_mul_of_sameCycle hxy h⟩⟩,
    fun α β h => sameCycle_setoid_of_isEvent_blockInterchange h,
    fun σ l hl hσ => hσ ▸ card_sub_cycleQuotientCount_le_length hl,
    distance_comm, fun α I => ?_, fun α I hG steps hsc hlen => ?_, fun α I => ?_, hcomputed⟩
  · classical
    exact ⟨_, hcomputed Finset.univ.toList (by simp) α I⟩
  · have hω : componentCount α I = 1 := (chromosomeGraph_connected_iff α I).1 hG
    obtain ⟨hfu, hfi, hbi⟩ := count_of_length_eq_distance hsc hlen
    have hα := componentCount_le_left α I
    have hI := componentCount_le_right α I
    rw [hω] at hfu hfi hbi hα hI
    have hbi' : (2 * (steps.map Prod.fst).count .blockInterchange : ℚ) +
        ((cycleQuotientCount α - 1 : ℕ) : ℚ) + ((cycleQuotientCount I - 1 : ℕ) : ℚ) +
          cycleQuotientCount (I * α⁻¹) = Fintype.card E := by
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
