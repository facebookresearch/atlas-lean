/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Fusions, fissions and block-interchanges of circular genomes

A genome whose genes form a finite set `E`, on circular chromosomes, is a permutation `α` of `E`
whose cycles, fixed points included, are the chromosomes, each listing its genes in cyclic order.
Composing on the left with a 2-cycle `swap x y` is a fusion when `x` and `y` lie on different
chromosomes, which it joins, and a fission when they lie on the same one, which it splits. A
block-interchange, swapping two non-overlapping blocks of one chromosome, is `swap u v * swap x y`
where `swap x y` splits a chromosome of `α` and `swap u v` joins the two pieces back. This file
sets up the model (`IsEvent`, `IsScenario`, `distance`, `chromosomeGraph`) and proves that

`2 * (distance α β + ω) = n - f (β * α⁻¹) + f α + f β`,

where `f` is `cycleQuotientCount`, `n` the number of genes and `ω` the number of connected
components of `chromosomeGraph α β`; that the explicit algorithm `canonicalScenario` returns an
optimal scenario in canonical order, fusions, then block-interchanges, then fissions; and the
numbers of events of each kind in every optimal scenario.

The proof follows C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295 (Lemmas
1, 2, 5 and 7, Algorithm Sorting-by-ffbi and the proof of Theorem 1), with two changes. Fusions and
fissions are counted from below through the number `ω` of classes of the join of the two chromosome
partitions, which drops by at most one at a fusion and does not drop otherwise, instead of through
the connected components one at a time. The algorithm runs over the whole genome at once rather than
one component at a time: fusions inside cycles of `β * α⁻¹` until every chromosome of `β` lies in
one of the current genome `α'`, the same from `β` towards `α'`, read backwards as fissions, and
block-interchanges between the two resulting genomes, which have the same chromosomes. Each
block-interchange is the split along two consecutive genes of a cycle of `β * α⁻¹` followed by a
join inside a cycle of the new quotient, as in the algorithm of Y. C. Lin, C. L. Lu, H.-Y. Chang and
C. Y. Tang, *An efficient algorithm for sorting by block-interchanges and its application to the
evolution of Vibrio species*, Journal of Computational Biology 12 (2005), 102–112. Pairs of genes
are looked up in a list `genes` of all genes.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FusionFissionBlockInterchange

open Equiv Equiv.Perm MetaMathlibExt

/-! ### The model -/

-- The three kinds of event.
inductive EventKind
  | fusion
  | fission
  | blockInterchange
  deriving DecidableEq

-- The kind of the reversed event: a fusion read backwards is a fission, and conversely.
def EventKind.dual : EventKind → EventKind
  | .fusion => .fission
  | .fission => .fusion
  | .blockInterchange => .blockInterchange

variable {E : Type*}

section Definitions

variable [DecidableEq E]

-- **Fusion, fission and block-interchange events on circular genomes.** A genome whose genes form a
-- set `E` is a permutation of `E`, whose cycles, fixed points included, are its chromosomes.
-- `IsEvent k α β` says that one event of kind `k` transforms `α` into `β`:
--
-- * a fusion: `β = swap x y * α` with `x` and `y` on different chromosomes of `α`;
-- * a fission: `β = swap x y * α` with `x ≠ y` on the same chromosome of `α`;
-- * a block-interchange: `β = swap u v * swap x y * α` with `x ≠ y` and `u`, `v` on the chromosome
--   of `x` and `y` in `α`, such that `u` and `v` lie on different chromosomes of `swap x y * α`.
--
-- Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
-- rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295,
-- Methods (the permutation model of J. Meidanis and Z. Dias, and the block-interchange as two
-- 2-cycles of Y. C. Lin, C. L. Lu, H.-Y. Chang and C. Y. Tang).
def IsEvent : EventKind → Perm E → Perm E → Prop
  | .fusion, α, β => ∃ x y, ¬ α.SameCycle x y ∧ β = swap x y * α
  | .fission, α, β => ∃ x y, x ≠ y ∧ α.SameCycle x y ∧ β = swap x y * α
  | .blockInterchange, α, β => ∃ x y u v, x ≠ y ∧ α.SameCycle x y ∧ α.SameCycle x u ∧
      α.SameCycle x v ∧ ¬ (swap x y * α).SameCycle u v ∧ β = swap u v * swap x y * α

-- **Fusion, fission and block-interchange scenarios.** A scenario is a list of steps `(k, γ)`, each
-- an event of kind `k` that produces the genome `γ`. `IsScenario α steps β` says that the steps, in
-- order, transform the genome `α` into the genome `β`: the first step is an event `IsEvent k α γ`
-- from `α`, each later step is an event from the genome the previous one produced, and the last one
-- produces `β`; the empty list transforms every genome into itself.
--
-- Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
-- rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295,
-- Methods (series of events).
inductive IsScenario : Perm E → List (EventKind × Perm E) → Perm E → Prop
  | nil (α : Perm E) : IsScenario α [] α
  | cons {α β γ : Perm E} {k : EventKind} {steps : List (EventKind × Perm E)} :
      IsEvent k α β → IsScenario β steps γ → IsScenario α ((k, β) :: steps) γ

-- **Fusion, fission and block-interchange distance of circular genomes.** For genomes `α` and `β`
-- on the same genes, `distance α β` is the least length of a scenario transforming `α` into `β`
-- (`IsScenario`): the minimum number of fusions, fissions and block-interchanges transforming `α`
-- into `β` (the infimum of a set of natural numbers, `0` if it were empty).
--
-- Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
-- rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295,
-- section "Optimal scenario in canonical order" (the distance `d`).
noncomputable def distance (α β : Perm E) : ℕ :=
  sInf {m | ∃ steps : List (EventKind × Perm E), IsScenario α steps β ∧ steps.length = m}

end Definitions

-- **Chromosome graph of two circular genomes.** For genomes `α` and `β` on the same genes, the
-- bipartite graph whose vertices are the chromosomes of `α` (the classes of `SameCycle α`) and
-- those of `β`, a chromosome of `α` being adjacent to a chromosome of `β` when they share a gene,
-- and no two chromosomes of the same genome being adjacent.
--
-- Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
-- rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295,
-- section "Algorithm" (the graph `G(α, I)`).
def chromosomeGraph (α β : Perm E) :
    SimpleGraph (Quotient (SameCycle.setoid α) ⊕ Quotient (SameCycle.setoid β)) :=
  SimpleGraph.fromRel fun a b =>
    ∃ x, a = .inl (Quotient.mk _ x) ∧ b = .inr (Quotient.mk _ x)

-- The number of classes of the join of the two chromosome partitions; it equals the number of
-- connected components of `chromosomeGraph α β` (`natCard_connectedComponent_chromosomeGraph`).
noncomputable def componentCount (α β : Perm E) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid α ⊔ SameCycle.setoid β))

-- A scenario read backwards: from the genome its last step produces back to `α`, with fusions and
-- fissions exchanged.
def reverseSteps : Perm E → List (EventKind × Perm E) → List (EventKind × Perm E)
  | _, [] => []
  | α, (k, γ) :: steps => reverseSteps γ steps ++ [(k.dual, α)]

/-! ### Single events -/

section Events

variable [DecidableEq E]

theorem isEvent_fusion_iff [Finite E] {α β : Perm E} :
    IsEvent .fusion α β ↔ IsEvent .fission β α := by
  constructor
  · rintro ⟨x, y, h, rfl⟩
    have hxy : x ≠ y := by rintro rfl; exact h (SameCycle.refl α x)
    exact ⟨x, y, hxy, (sameCycle_swap_mul_iff hxy).2 h, (swap_mul_self_mul x y α).symm⟩
  · rintro ⟨x, y, hxy, h, rfl⟩
    exact ⟨x, y, fun h' => (sameCycle_swap_mul_iff hxy).1 h' h, (swap_mul_self_mul x y β).symm⟩

-- A block-interchange keeps the chromosome partition.
theorem sameCycle_setoid_of_isEvent_blockInterchange [Finite E] {α β : Perm E}
    (h : IsEvent .blockInterchange α β) : SameCycle.setoid β = SameCycle.setoid α := by
  obtain ⟨x, y, u, v, -, hxy, hxu, hxv, huv, rfl⟩ := h
  set s := SameCycle.setoid (swap x y * α)
  have hα : SameCycle.setoid α = s ⊔ SameCycle.setoid (swap x y) :=
    sameCycle_setoid_eq_swap_mul_sup hxy
  have hβ : SameCycle.setoid (swap u v * (swap x y * α)) = s ⊔ SameCycle.setoid (swap u v) :=
    sameCycle_setoid_swap_mul_of_not_sameCycle huv
  have huv' : α.SameCycle u v := hxu.symm.trans hxv
  rw [mul_assoc, hβ, hα]
  refine le_antisymm (sup_sameCycle_setoid_swap_le_iff.2 ⟨le_sup_left, ?_⟩)
    (sup_sameCycle_setoid_swap_le_iff.2 ⟨le_sup_left, ?_⟩)
  · rw [← hα]; exact huv'
  · have : (s ⊔ SameCycle.setoid (swap x y)) u v := by rw [← hα]; exact huv'
    rcases sup_sameCycle_setoid_swap_iff.1 this with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact absurd h huv
    · exact sup_sameCycle_setoid_swap_iff.2 (Or.inr (Or.inl ⟨s.symm' h₁, s.symm' h₂⟩))
    · exact sup_sameCycle_setoid_swap_iff.2 (Or.inr (Or.inr ⟨h₂, h₁⟩))

theorem IsEvent.blockInterchange_symm [Finite E] {α β : Perm E}
    (h : IsEvent .blockInterchange α β) : IsEvent .blockInterchange β α := by
  have hs := sameCycle_setoid_of_isEvent_blockInterchange h
  obtain ⟨x, y, u, v, hxy, hxy', hxu, hxv, huv, rfl⟩ := h
  have hβ : ∀ a b, (swap u v * swap x y * α).SameCycle a b ↔ α.SameCycle a b := fun a b => by
    change SameCycle.setoid _ a b ↔ SameCycle.setoid _ a b
    rw [hs]
  have huv' : u ≠ v := by rintro rfl; exact huv (SameCycle.refl _ u)
  refine ⟨u, v, x, y, huv', ?_, (hβ u x).2 hxu.symm, (hβ u y).2 (hxu.symm.trans hxy'), ?_, ?_⟩
  · rw [mul_assoc]; exact (sameCycle_swap_mul_iff huv').2 huv
  · simp only [mul_assoc, swap_mul_self_mul]
    exact fun h => (sameCycle_swap_mul_iff hxy).1 h hxy'
  · simp only [mul_assoc, swap_mul_self_mul]

theorem IsEvent.dual [Finite E] {k : EventKind} {α β : Perm E} (h : IsEvent k α β) :
    IsEvent k.dual β α := by
  cases k with
  | fusion => exact isEvent_fusion_iff.1 h
  | fission => exact isEvent_fusion_iff.2 h
  | blockInterchange => exact h.blockInterchange_symm

-- Every event is a product of one or two transpositions.
theorem IsEvent.exists_swaps {k : EventKind} {α β : Perm E} (h : IsEvent k α β) :
    ∃ l : List (Perm E), (∀ τ ∈ l, τ.IsSwap) ∧ β = l.prod * α ∧
      l.length = if k = .blockInterchange then 2 else 1 := by
  cases k with
  | fusion =>
    obtain ⟨x, y, hxy, rfl⟩ := h
    have hne : x ≠ y := by rintro rfl; exact hxy (SameCycle.refl α x)
    exact ⟨[swap x y], by simpa using ⟨x, y, hne, rfl⟩, by simp, by simp⟩
  | fission =>
    obtain ⟨x, y, hne, -, rfl⟩ := h
    exact ⟨[swap x y], by simpa using ⟨x, y, hne, rfl⟩, by simp, by simp⟩
  | blockInterchange =>
    obtain ⟨x, y, u, v, hne, -, -, -, huv, rfl⟩ := h
    have huv' : u ≠ v := by rintro rfl; exact huv (SameCycle.refl _ u)
    refine ⟨[swap u v, swap x y], ?_, by simp [mul_assoc], by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨u, v, huv', rfl⟩, ⟨x, y, hne, rfl⟩⟩

end Events

/-! ### Scenarios -/

section Scenarios

theorem EventKind.dual_dual (k : EventKind) : k.dual.dual = k := by cases k <;> rfl

theorem EventKind.dual_injective : Function.Injective EventKind.dual :=
  Function.LeftInverse.injective EventKind.dual_dual

theorem map_fst_reverseSteps (α : Perm E) (steps : List (EventKind × Perm E)) :
    (reverseSteps α steps).map Prod.fst = (steps.map Prod.fst).reverse.map EventKind.dual := by
  induction steps generalizing α with
  | nil => rfl
  | cons step steps ih =>
    obtain ⟨k, γ⟩ := step
    simp [reverseSteps, ih]

theorem length_eq_count_add (ks : List EventKind) :
    ks.length = ks.count .fusion + ks.count .fission + ks.count .blockInterchange := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases k <;> simp [ih] <;> omega

variable [DecidableEq E]

theorem IsScenario.append {α β γ : Perm E} {s t : List (EventKind × Perm E)}
    (h : IsScenario α s β) (h' : IsScenario β t γ) : IsScenario α (s ++ t) γ := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem IsScenario.single {k : EventKind} {α β : Perm E} (h : IsEvent k α β) :
    IsScenario α [(k, β)] β :=
  .cons h (.nil β)

-- A scenario read backwards, with fusions and fissions exchanged (Lu et al., Lemma 2).
theorem IsScenario.reverse [Finite E] {α β : Perm E} {steps : List (EventKind × Perm E)}
    (h : IsScenario α steps β) : IsScenario β (reverseSteps α steps) α := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact ih.append (IsScenario.single he.dual)

-- The transpositions of a scenario multiply to `β * α⁻¹`.
theorem IsScenario.exists_swaps {α β : Perm E} {steps : List (EventKind × Perm E)}
    (h : IsScenario α steps β) :
    ∃ l : List (Perm E), (∀ τ ∈ l, τ.IsSwap) ∧ β = l.prod * α ∧
      l.length = (steps.map Prod.fst).count .fusion + (steps.map Prod.fst).count .fission +
        2 * (steps.map Prod.fst).count .blockInterchange := by
  induction h with
  | nil α => exact ⟨[], by simp, by simp, by simp⟩
  | @cons α β γ k steps he _ ih =>
    obtain ⟨l, hl, hγ, hlen⟩ := ih
    obtain ⟨l', hl', hβ, hlen'⟩ := he.exists_swaps
    refine ⟨l ++ l', fun τ hτ => ?_, by rw [hγ, hβ, List.prod_append, mul_assoc], ?_⟩
    · rcases List.mem_append.1 hτ with hτ | hτ
      · exact hl τ hτ
      · exact hl' τ hτ
    · rw [List.length_append, hlen, hlen']
      cases k <;> simp <;> omega

end Scenarios

/-! ### Chromosome partitions -/

section Partitions

theorem cycleQuotientCount_congr [Fintype E] {α β : Perm E}
    (h : SameCycle.setoid α = SameCycle.setoid β) :
    cycleQuotientCount α = cycleQuotientCount β := by
  unfold cycleQuotientCount; rw [h]

theorem componentCount_comm (α β : Perm E) : componentCount α β = componentCount β α := by
  unfold componentCount; rw [sup_comm]

theorem componentCount_self [Fintype E] (α : Perm E) :
    componentCount α α = cycleQuotientCount α := by
  unfold componentCount; rw [sup_idem]; rfl

theorem componentCount_le_left [Fintype E] (α β : Perm E) :
    componentCount α β ≤ cycleQuotientCount α :=
  natCard_quotient_le_of_le le_sup_left

theorem componentCount_le_right [Fintype E] (α β : Perm E) :
    componentCount α β ≤ cycleQuotientCount β :=
  natCard_quotient_le_of_le le_sup_right

-- The cycles of `β * α⁻¹` lie in the classes of the join of the chromosome partitions.
theorem sameCycle_setoid_mul_inv_le (α β : Perm E) :
    SameCycle.setoid (β * α⁻¹) ≤ SameCycle.setoid α ⊔ SameCycle.setoid β := by
  refine sameCycle_setoid_le_iff.2 fun z => ?_
  have h₁ : (SameCycle.setoid α ⊔ SameCycle.setoid β) z (α⁻¹ z) :=
    (le_sup_left : SameCycle.setoid α ≤ _) (⟨-1, by simp⟩ : α.SameCycle z (α⁻¹ z))
  have h₂ : (SameCycle.setoid α ⊔ SameCycle.setoid β) (α⁻¹ z) (β (α⁻¹ z)) :=
    (le_sup_right : SameCycle.setoid β ≤ _) (⟨1, by simp⟩ : β.SameCycle (α⁻¹ z) (β (α⁻¹ z)))
  exact Setoid.trans' _ h₁ h₂

-- If no cycle of `β * α⁻¹` meets two chromosomes of `α`, every chromosome of `β` lies in one of
-- `α` (the contrapositive of Lu et al., Lemma 5).
theorem exists_sameCycle_mul_inv_of_not_le {α β : Perm E}
    (h : ¬ SameCycle.setoid β ≤ SameCycle.setoid α) :
    ∃ x y, (β * α⁻¹).SameCycle x y ∧ ¬ α.SameCycle x y := by
  by_contra! hc
  refine h (sameCycle_setoid_le_iff.2 fun z => ?_)
  have h₂ : (β * α⁻¹).SameCycle (α z) ((β * α⁻¹) (α z)) := ⟨1, by simp⟩
  have h₃ : α.SameCycle z (β z) := by simpa using hc _ _ h₂
  exact h₃

variable [DecidableEq E] [Fintype E]

-- Counting fusions from below: a fusion lowers `f - ω` by at most one, the other events do not
-- lower it.
theorem cycleQuotientCount_le_count_fusion_add {α β : Perm E} {steps : List (EventKind × Perm E)}
    (h : IsScenario α steps β) :
    cycleQuotientCount α ≤ (steps.map Prod.fst).count .fusion + componentCount α β := by
  induction h with
  | nil α => rw [componentCount_self]; omega
  | @cons α α₁ γ k steps he _ ih =>
    rw [List.map_cons]
    cases k with
    | fusion =>
      obtain ⟨x, y, hxy, rfl⟩ := he
      have hc := cycleQuotientCount_swap_mul_of_not_sameCycle hxy
      have hω : componentCount (swap x y * α) γ ≤ componentCount α γ := by
        unfold componentCount
        rw [sameCycle_setoid_swap_mul_of_not_sameCycle hxy, sup_right_comm]
        exact natCard_quotient_le_of_le le_sup_left
      simp only [List.count_cons_self]
      omega
    | fission =>
      obtain ⟨x, y, hne, hxy, rfl⟩ := he
      have hc := cycleQuotientCount_swap_mul_of_sameCycle hne hxy
      have hω : componentCount (swap x y * α) γ ≤ componentCount α γ + 1 := by
        unfold componentCount
        rw [sameCycle_setoid_eq_swap_mul_sup hxy, sup_right_comm]
        exact natCard_quotient_le_sup_sameCycle_setoid_swap_add_one _ x y
      simp only [List.count_cons, reduceCtorEq, beq_iff_eq, ite_false, add_zero] at ih ⊢
      omega
    | blockInterchange =>
      have hs := sameCycle_setoid_of_isEvent_blockInterchange he
      have hc := cycleQuotientCount_congr hs
      have hω : componentCount α₁ γ = componentCount α γ := by
        unfold componentCount; rw [hs]
      simp only [List.count_cons, reduceCtorEq, beq_iff_eq, ite_false, add_zero] at ih ⊢
      omega

theorem cycleQuotientCount_le_count_fission_add {α β : Perm E}
    {steps : List (EventKind × Perm E)} (h : IsScenario α steps β) :
    cycleQuotientCount β ≤ (steps.map Prod.fst).count .fission + componentCount α β := by
  have := cycleQuotientCount_le_count_fusion_add h.reverse
  rwa [map_fst_reverseSteps, show EventKind.fusion = EventKind.fission.dual from rfl,
    List.count_map_of_injective _ _ EventKind.dual_injective, List.count_reverse,
    componentCount_comm] at this

-- The lower bound: `n - f (β * α⁻¹) + f α + f β ≤ 2 * (length + ω)`.
theorem le_two_mul_length_add {α β : Perm E} {steps : List (EventKind × Perm E)}
    (h : IsScenario α steps β) :
    Fintype.card E - cycleQuotientCount (β * α⁻¹) + cycleQuotientCount α + cycleQuotientCount β ≤
      2 * (steps.length + componentCount α β) := by
  obtain ⟨l, hl, hβ, hlen⟩ := h.exists_swaps
  have h₁ := card_sub_cycleQuotientCount_le_length hl
  have hprod : l.prod = β * α⁻¹ := by rw [hβ, mul_inv_cancel_right]
  rw [hprod, hlen] at h₁
  have h₂ := cycleQuotientCount_le_count_fusion_add h
  have h₃ := cycleQuotientCount_le_count_fission_add h
  rw [← List.length_map (f := Prod.fst), length_eq_count_add]
  omega

end Partitions

/-! ### One step of the algorithm -/

section Steps

variable [DecidableEq E] [Fintype E]

-- Every chromosome of `β` lies in one of `α` exactly when `α` has `ω` chromosomes.
omit [DecidableEq E] in
theorem componentCount_eq_of_le {α β : Perm E} (h : SameCycle.setoid β ≤ SameCycle.setoid α) :
    componentCount α β = cycleQuotientCount α := by
  unfold componentCount; rw [sup_eq_left.2 h]; rfl

-- A fusion inside a cycle of `β * α⁻¹` keeps the join of the two partitions and adds one cycle to
-- `β * α⁻¹`.
theorem fusion_step {α β : Perm E} {x y : E} (hπ : (β * α⁻¹).SameCycle x y)
    (hxy : ¬ α.SameCycle x y) :
    IsEvent .fusion α (swap x y * α) ∧
      cycleQuotientCount (swap x y * α) + 1 = cycleQuotientCount α ∧
      SameCycle.setoid (swap x y * α) ⊔ SameCycle.setoid β =
        SameCycle.setoid α ⊔ SameCycle.setoid β ∧
      componentCount (swap x y * α) β = componentCount α β ∧
      cycleQuotientCount (β * (swap x y * α)⁻¹) = cycleQuotientCount (β * α⁻¹) + 1 := by
  have hne : x ≠ y := by rintro rfl; exact hxy (SameCycle.refl α x)
  have hjoin : SameCycle.setoid (swap x y * α) ⊔ SameCycle.setoid β =
      SameCycle.setoid α ⊔ SameCycle.setoid β := by
    rw [sameCycle_setoid_swap_mul_of_not_sameCycle hxy, sup_right_comm]
    exact sup_sameCycle_setoid_swap_eq_self (sameCycle_setoid_mul_inv_le α β hπ)
  refine ⟨⟨x, y, hxy, rfl⟩, cycleQuotientCount_swap_mul_of_not_sameCycle hxy, hjoin,
    by unfold componentCount; rw [hjoin], ?_⟩
  rw [mul_inv_rev, swap_inv, ← mul_assoc]
  exact cycleQuotientCount_mul_swap_of_sameCycle hne hπ

-- When a chromosome of `β` meets two chromosomes of `α`, `α` has more than `ω` chromosomes.
omit [DecidableEq E] in
theorem componentCount_lt_of_not_le {α β : Perm E}
    (h : ¬ SameCycle.setoid β ≤ SameCycle.setoid α) :
    componentCount α β < cycleQuotientCount α := by
  classical
  obtain ⟨x, y, hπ, hxy⟩ := exists_sameCycle_mul_inv_of_not_le h
  obtain ⟨-, hc, -, hω, -⟩ := fusion_step hπ hxy
  have := componentCount_le_left (swap x y * α) β
  omega

-- A permutation other than the identity has fewer than `card E` cycles.
omit [DecidableEq E] in
theorem cycleQuotientCount_lt_card {π : Perm E} (h : π ≠ 1) :
    cycleQuotientCount π < Fintype.card E := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, π x ≠ x := by by_contra! hc; exact h (Perm.ext hc)
  have hπ : π.SameCycle x (π x) := ⟨1, by simp⟩
  have := cycleQuotientCount_mul_swap_of_sameCycle (fun h => hx h.symm) hπ
  have := cycleQuotientCount_le_card (π * swap x (π x))
  omega

-- A block-interchange between genomes with the same chromosomes: the split of `α` along `x` and
-- `y = (β * α⁻¹) x`, then a join of `u` and `v`, which share a cycle of the new quotient but no
-- chromosome of the split genome, adds two cycles to `β * α⁻¹`.
theorem blockInterchange_step {α β : Perm E} (h : SameCycle.setoid α = SameCycle.setoid β)
    {x : E} (hx : (β * α⁻¹) x ≠ x) {u v : E}
    (hπ : (β * (swap x ((β * α⁻¹) x) * α)⁻¹).SameCycle u v)
    (huv : ¬ (swap x ((β * α⁻¹) x) * α).SameCycle u v) :
    IsEvent .blockInterchange α (swap u v * (swap x ((β * α⁻¹) x) * α)) ∧
      SameCycle.setoid (swap u v * (swap x ((β * α⁻¹) x) * α)) = SameCycle.setoid β ∧
      cycleQuotientCount (β * (swap u v * (swap x ((β * α⁻¹) x) * α))⁻¹) =
        cycleQuotientCount (β * α⁻¹) + 2 := by
  set y := (β * α⁻¹) x
  set σ := swap x y * α with hσ
  have hne : x ≠ y := fun h => hx h.symm
  have hπxy : (β * α⁻¹).SameCycle x y := ⟨1, by simp [y]⟩
  have hjoin : SameCycle.setoid α ⊔ SameCycle.setoid β = SameCycle.setoid α := by
    rw [h, sup_idem]
  have hαxy : α.SameCycle x y := by
    have := sameCycle_setoid_mul_inv_le α β hπxy
    rwa [hjoin] at this
  have hsplit : SameCycle.setoid α = SameCycle.setoid σ ⊔ SameCycle.setoid (swap x y) :=
    sameCycle_setoid_eq_swap_mul_sup hαxy
  have hσα : SameCycle.setoid σ ≤ SameCycle.setoid α := hsplit ▸ le_sup_left
  have hαuv : α.SameCycle u v := by
    have h₂ : SameCycle.setoid σ ⊔ SameCycle.setoid β ≤ SameCycle.setoid α :=
      sup_le hσα (h ▸ le_rfl)
    exact h₂ (sameCycle_setoid_mul_inv_le σ β hπ)
  have hxu : α.SameCycle x u ∧ α.SameCycle x v := by
    have : (SameCycle.setoid σ ⊔ SameCycle.setoid (swap x y)) u v := by
      rw [← hsplit]; exact hαuv
    rcases sup_sameCycle_setoid_swap_iff.1 this with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact absurd h' huv
    · exact ⟨(hσα h₁).symm, hαxy.trans (hσα h₂)⟩
    · exact ⟨hαxy.trans (hσα h₁).symm, hσα h₂⟩
  have hev : IsEvent .blockInterchange α (swap u v * σ) :=
    ⟨x, y, u, v, hne, hαxy, hxu.1, hxu.2, huv, by rw [hσ, mul_assoc]⟩
  have huv' : u ≠ v := by rintro rfl; exact huv (SameCycle.refl _ u)
  refine ⟨hev, (sameCycle_setoid_of_isEvent_blockInterchange hev).trans h, ?_⟩
  have hq₁ : cycleQuotientCount (β * σ⁻¹) = cycleQuotientCount (β * α⁻¹) + 1 := by
    rw [hσ, mul_inv_rev, swap_inv, ← mul_assoc]
    exact cycleQuotientCount_mul_swap_of_sameCycle hne hπxy
  rw [mul_inv_rev, swap_inv, ← mul_assoc, cycleQuotientCount_mul_swap_of_sameCycle huv' hπ, hq₁]

-- After the split, a join as in `blockInterchange_step` exists: some chromosome of `β` meets two
-- chromosomes of the split genome.
omit [Fintype E] in
theorem not_le_sameCycle_setoid_split [Finite E] {α β : Perm E}
    (h : SameCycle.setoid α = SameCycle.setoid β) {x : E} (hx : (β * α⁻¹) x ≠ x) :
    ¬ SameCycle.setoid β ≤ SameCycle.setoid (swap x ((β * α⁻¹) x) * α) := by
  intro hle
  have hne : x ≠ (β * α⁻¹) x := fun h => hx h.symm
  have hαxy : α.SameCycle x ((β * α⁻¹) x) := by
    have := sameCycle_setoid_mul_inv_le α β (⟨1, by simp⟩ : (β * α⁻¹).SameCycle x ((β * α⁻¹) x))
    rwa [h, sup_idem, ← h] at this
  have hβxy : β.SameCycle x ((β * α⁻¹) x) := by
    change SameCycle.setoid β _ _; rw [← h]; exact hαxy
  exact (sameCycle_swap_mul_iff hne).1 (hle hβxy) hαxy

end Steps

/-! ### The algorithm -/

section Algorithm

variable [DecidableEq E] [Fintype E]

-- The first pair `(x, y)` of genes of the list `genes`, in the order of their positions, such that
-- `x` and `y` share a cycle of `β * α⁻¹` but no chromosome of `α`.
def fusionPair? (genes : List E) (α β : Perm E) : Option (E × E) :=
  (genes.flatMap fun x => genes.map fun y => (x, y)).find? fun q =>
    (β * α⁻¹).SameCycle q.1 q.2 ∧ ¬ α.SameCycle q.1 q.2

theorem fusionPair?_eq_some {genes : List E} {α β : Perm E} {x y : E}
    (h : fusionPair? genes α β = some (x, y)) :
    (β * α⁻¹).SameCycle x y ∧ ¬ α.SameCycle x y := by
  simpa using List.find?_some h

theorem fusionPair?_eq_none {genes : List E} (hg : ∀ x, x ∈ genes) {α β : Perm E}
    (h : fusionPair? genes α β = none) : SameCycle.setoid β ≤ SameCycle.setoid α := by
  by_contra hle
  obtain ⟨x, y, hπ, hxy⟩ := exists_sameCycle_mul_inv_of_not_le hle
  rw [fusionPair?, List.find?_eq_none] at h
  exact h (x, y) (by simp [hg]) (by simpa using ⟨hπ, hxy⟩)

-- Fusions inside cycles of `β * α⁻¹`, at most `k` of them: the genomes they produce, and the last
-- genome.
def fusionSteps (genes : List E) (β : Perm E) : ℕ → Perm E → List (Perm E) × Perm E
  | 0, α => ([], α)
  | k + 1, α =>
    match fusionPair? genes α β with
    | none => ([], α)
    | some (x, y) =>
      ((swap x y * α) :: (fusionSteps genes β k (swap x y * α)).1,
        (fusionSteps genes β k (swap x y * α)).2)

-- Block-interchanges towards a genome `β` with the same chromosomes, at most `k` of them: the
-- genomes they produce.
def blockInterchangeSteps (genes : List E) (β : Perm E) : ℕ → Perm E → List (Perm E)
  | 0, _ => []
  | k + 1, α =>
    match genes.find? fun x => (β * α⁻¹) x ≠ x with
    | none => []
    | some x =>
      match fusionPair? genes (swap x ((β * α⁻¹) x) * α) β with
      | none => []
      | some (u, v) =>
        (swap u v * (swap x ((β * α⁻¹) x) * α)) ::
          blockInterchangeSteps genes β k (swap u v * (swap x ((β * α⁻¹) x) * α))

-- **Canonical fusion, fission and block-interchange scenario.** For a list `genes` of genes and
-- genomes `α` and `β`, the list of steps `(k, γ)` (as in `IsScenario`, each with the genome `γ` it
-- produces) computed as follows. Starting from `α`, at most `card E` times and while there is one,
-- take the first pair `(x, y)` of `genes × genes`, in the order of their positions, with `x` and
-- `y` on one cycle of `β * α⁻¹` but on different chromosomes of the current genome `α`, and fuse
-- along it: `α ↦ swap x y * α`; let `α'` be the last genome. Do the same from `β` towards `α'`,
-- which gives a genome `β'` and fusions from `β` to `β'`, read backwards as fissions from `β'` to
-- `β`. Then, starting from `α'`, at most `card E` times and while `genes` holds a gene moved by `β'
-- * α⁻¹`, where `α` is the current genome: take the first such gene `x`, split along `x` and `y =
-- (β' * α⁻¹) x`, `σ = swap x y * α`, take the first pair `(u, v)` with `u` and `v` on one cycle of
-- `β' * σ⁻¹` but on different chromosomes of `σ` (stopping if there is none), and apply the
-- block-interchange `α ↦ swap u v * σ`. The steps are the fusions, then the block-interchanges,
-- then the fissions.
--
-- Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
-- rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295,
-- Algorithm Sorting-by-ffbi, here run on the whole genome rather than on each connected component
-- of `G(α, I)`, with the pairs of genes found by search rather than with disjoint sets.
def canonicalScenario (genes : List E) (α β : Perm E) : List (EventKind × Perm E) :=
  (fusionSteps genes β (Fintype.card E) α).1.map (EventKind.fusion, ·) ++
    (blockInterchangeSteps genes
      (fusionSteps genes (fusionSteps genes β (Fintype.card E) α).2 (Fintype.card E) β).2
      (Fintype.card E) (fusionSteps genes β (Fintype.card E) α).2).map
        (EventKind.blockInterchange, ·) ++
    reverseSteps β ((fusionSteps genes (fusionSteps genes β (Fintype.card E) α).2
      (Fintype.card E) β).1.map (EventKind.fusion, ·))

theorem fusionSteps_spec {genes : List E} (hg : ∀ x, x ∈ genes) (β : Perm E) :
    ∀ (k : ℕ) (α : Perm E), cycleQuotientCount α - componentCount α β ≤ k →
      IsScenario α ((fusionSteps genes β k α).1.map (EventKind.fusion, ·))
        (fusionSteps genes β k α).2 ∧
      (fusionSteps genes β k α).1.length = cycleQuotientCount α - componentCount α β ∧
      SameCycle.setoid (fusionSteps genes β k α).2 = SameCycle.setoid α ⊔ SameCycle.setoid β ∧
      cycleQuotientCount (β * (fusionSteps genes β k α).2⁻¹) =
        cycleQuotientCount (β * α⁻¹) + (cycleQuotientCount α - componentCount α β) := by
  -- With every chromosome of `β` in one of `α`, nothing is left to fuse.
  have hdone : ∀ α : Perm E, SameCycle.setoid β ≤ SameCycle.setoid α →
      IsScenario α (([] : List (Perm E)).map (EventKind.fusion, ·)) α ∧
      ([] : List (Perm E)).length = cycleQuotientCount α - componentCount α β ∧
      SameCycle.setoid α = SameCycle.setoid α ⊔ SameCycle.setoid β ∧
      cycleQuotientCount (β * α⁻¹) =
        cycleQuotientCount (β * α⁻¹) + (cycleQuotientCount α - componentCount α β) := by
    intro α hle
    rw [componentCount_eq_of_le hle, Nat.sub_self]
    exact ⟨.nil α, rfl, (sup_eq_left.2 hle).symm, rfl⟩
  intro k
  induction k with
  | zero =>
    intro α hk
    have hle : SameCycle.setoid β ≤ SameCycle.setoid α := by
      by_contra hle
      have := componentCount_lt_of_not_le hle
      omega
    exact hdone α hle
  | succ k ih =>
    intro α hk
    rcases hfp : fusionPair? genes α β with _ | ⟨x, y⟩
    · simp only [fusionSteps, hfp]
      exact hdone α (fusionPair?_eq_none hg hfp)
    · obtain ⟨hπ, hxy⟩ := fusionPair?_eq_some hfp
      obtain ⟨hev, hc, hjoin, hω, hq⟩ := fusion_step hπ hxy
      have hle₁ := componentCount_le_left (swap x y * α) β
      obtain ⟨hsc, hlen, hs, hq'⟩ := ih (swap x y * α) (by omega)
      simp only [fusionSteps, hfp, List.map_cons, List.length_cons]
      refine ⟨.cons hev hsc, by omega, by rw [hs, hjoin], by rw [hq', hq, hω]; omega⟩

theorem blockInterchangeSteps_spec {genes : List E} (hg : ∀ x, x ∈ genes) (β : Perm E) :
    ∀ (k : ℕ) (α : Perm E), SameCycle.setoid α = SameCycle.setoid β →
      Fintype.card E - cycleQuotientCount (β * α⁻¹) ≤ k →
      IsScenario α ((blockInterchangeSteps genes β k α).map (EventKind.blockInterchange, ·)) β ∧
      2 * (blockInterchangeSteps genes β k α).length + cycleQuotientCount (β * α⁻¹) =
        Fintype.card E := by
  -- When `β * α⁻¹` fixes every gene, `α = β`.
  have hdone : ∀ α : Perm E, β * α⁻¹ = 1 →
      IsScenario α (([] : List (Perm E)).map (EventKind.blockInterchange, ·)) β ∧
      2 * ([] : List (Perm E)).length + cycleQuotientCount (β * α⁻¹) = Fintype.card E := by
    intro α h
    have : α = β := (mul_inv_eq_one.1 h).symm
    subst this
    exact ⟨.nil α, by rw [h, cycleQuotientCount_one]; simp⟩
  intro k
  induction k with
  | zero =>
    intro α _ hk
    refine hdone α (by_contra fun h => ?_)
    have := cycleQuotientCount_lt_card h
    omega
  | succ k ih =>
    intro α hs hk
    rcases hx : genes.find? (fun x => (β * α⁻¹) x ≠ x) with _ | x
    · simp only [blockInterchangeSteps, hx]
      refine hdone α (Perm.ext fun x => ?_)
      rw [List.find?_eq_none] at hx
      have := hx x (hg x)
      simp only [decide_eq_true_eq, not_not] at this
      simpa using this
    · have hfind := List.find?_some hx
      have hmoved : (β * α⁻¹) x ≠ x := of_decide_eq_true hfind
      rcases hfp : fusionPair? genes (swap x ((β * α⁻¹) x) * α) β with _ | ⟨u, v⟩
      · exact absurd (fusionPair?_eq_none hg hfp) (not_le_sameCycle_setoid_split hs hmoved)
      · obtain ⟨hπ, huv⟩ := fusionPair?_eq_some hfp
        obtain ⟨hev, hs', hq⟩ := blockInterchange_step hs hmoved hπ huv
        have hcard := cycleQuotientCount_le_card
          (β * (swap u v * (swap x ((β * α⁻¹) x) * α))⁻¹)
        obtain ⟨hsc, hb⟩ := ih _ hs' (by omega)
        simp only [blockInterchangeSteps, hx, hfp, List.map_cons, List.length_cons]
        exact ⟨.cons hev hsc, by omega⟩

theorem canonicalScenario_spec {genes : List E} (hg : ∀ x, x ∈ genes) (α β : Perm E) :
    IsScenario α (canonicalScenario genes α β) β ∧
      ∃ b : ℕ, (canonicalScenario genes α β).map Prod.fst =
          List.replicate (cycleQuotientCount α - componentCount α β) .fusion ++
            List.replicate b .blockInterchange ++
            List.replicate (cycleQuotientCount β - componentCount α β) .fission ∧
        2 * b + (cycleQuotientCount α - componentCount α β) +
          (cycleQuotientCount β - componentCount α β) + cycleQuotientCount (β * α⁻¹) =
            Fintype.card E := by
  set n := Fintype.card E
  set fu := fusionSteps genes β n α with hfu
  set α' := fu.2
  set fi := fusionSteps genes α' n β with hfi
  set β' := fi.2
  have hfα := cycleQuotientCount_le_card α
  have hfβ := cycleQuotientCount_le_card β
  obtain ⟨hsc₁, hlen₁, hs₁, hq₁⟩ := fusionSteps_spec hg β n α (by omega)
  obtain ⟨hsc₃, hlen₃, hs₃, hq₃⟩ := fusionSteps_spec hg α' n β (by omega)
  have hle : SameCycle.setoid β ≤ SameCycle.setoid α' := hs₁ ▸ le_sup_right
  have hsup : SameCycle.setoid β ⊔ SameCycle.setoid α' = SameCycle.setoid α' :=
    sup_eq_right.2 hle
  have hω : componentCount β α' = componentCount α β := by
    unfold componentCount; rw [hsup, hs₁]
  have hsame : SameCycle.setoid α' = SameCycle.setoid β' := by rw [hs₃, hsup]
  have hcard := cycleQuotientCount_le_card (β' * α'⁻¹)
  obtain ⟨hsc₂, hb⟩ := blockInterchangeSteps_spec hg β' n α' hsame (by omega)
  refine ⟨(hsc₁.append hsc₂).append hsc₃.reverse, (blockInterchangeSteps genes β' n α').length,
    ?_, ?_⟩
  · simp only [canonicalScenario, List.map_append, List.map_map, map_fst_reverseSteps,
      Function.comp_def, List.map_const']
    rw [hlen₁, hlen₃, hω, List.reverse_replicate, List.map_replicate]
    rfl
  · -- `f (β' * α'⁻¹) = f (β * α⁻¹) + (f α - ω) + (f β - ω)`.
    have h₁ : cycleQuotientCount (β' * α'⁻¹) = cycleQuotientCount (α' * β'⁻¹) := by
      rw [← cycleQuotientCount_inv, mul_inv_rev, inv_inv]
    have h₂ : cycleQuotientCount (α' * β⁻¹) = cycleQuotientCount (β * α'⁻¹) := by
      rw [← cycleQuotientCount_inv, mul_inv_rev, inv_inv]
    rw [hω] at hq₃
    rw [h₁, hq₃, h₂, hq₁] at hb
    omega

end Algorithm

/-! ### The distance -/

section Distance

variable [DecidableEq E] [Fintype E]

-- An optimal scenario has length `(n - f (β * α⁻¹) + f α + f β) / 2 - ω`.
theorem two_mul_distance_add (α β : Perm E) :
    2 * (distance α β + componentCount α β) =
      Fintype.card E - cycleQuotientCount (β * α⁻¹) + cycleQuotientCount α +
        cycleQuotientCount β := by
  classical
  obtain ⟨hsc, b, hks, hb⟩ := canonicalScenario_spec (genes := Finset.univ.toList)
    (by simp) α β
  have hlen : (canonicalScenario Finset.univ.toList α β).length =
      (cycleQuotientCount α - componentCount α β) + b +
        (cycleQuotientCount β - componentCount α β) := by
    rw [← List.length_map (f := Prod.fst), hks]
    simp only [List.length_append, List.length_replicate]
  have hle := Nat.sInf_le (s := {m | ∃ steps : List (EventKind × Perm E),
    IsScenario α steps β ∧ steps.length = m}) ⟨_, hsc, hlen⟩
  obtain ⟨steps, hsteps, hlen'⟩ := Nat.sInf_mem (s := {m | ∃ steps : List (EventKind × Perm E),
    IsScenario α steps β ∧ steps.length = m}) ⟨_, _, hsc, hlen⟩
  have hlow := le_two_mul_length_add hsteps
  rw [hlen'] at hlow
  have h₁ := componentCount_le_left α β
  have h₂ := componentCount_le_right α β
  have h₃ := cycleQuotientCount_le_card (β * α⁻¹)
  unfold distance
  omega

omit [Fintype E] in
theorem distance_comm [Finite E] (α β : Perm E) : distance α β = distance β α := by
  have := Fintype.ofFinite E
  have h₁ := two_mul_distance_add α β
  have h₂ := two_mul_distance_add β α
  have h₃ : cycleQuotientCount (α * β⁻¹) = cycleQuotientCount (β * α⁻¹) := by
    rw [← cycleQuotientCount_inv, mul_inv_rev, inv_inv]
  rw [componentCount_comm, h₃] at h₂
  omega

omit [Fintype E] in
theorem distance_le_length {α β : Perm E} {steps : List (EventKind × Perm E)}
    (h : IsScenario α steps β) : distance α β ≤ steps.length :=
  Nat.sInf_le ⟨steps, h, rfl⟩

-- The scenario of `canonicalScenario` has length `distance α β`.
theorem length_canonicalScenario {genes : List E} (hg : ∀ x, x ∈ genes) (α β : Perm E) :
    (canonicalScenario genes α β).length = distance α β := by
  obtain ⟨-, b, hks, hb⟩ := canonicalScenario_spec hg α β
  have h := two_mul_distance_add α β
  have h₁ := componentCount_le_left α β
  have h₂ := componentCount_le_right α β
  have h₃ := cycleQuotientCount_le_card (β * α⁻¹)
  rw [← List.length_map (f := Prod.fst), hks]
  simp only [List.length_append, List.length_replicate]
  omega

-- In every optimal scenario there are `f α - ω` fusions, `f β - ω` fissions and
-- `(n - f (β * α⁻¹) - (f α - ω) - (f β - ω)) / 2` block-interchanges.
theorem count_of_length_eq_distance {α β : Perm E} {steps : List (EventKind × Perm E)}
    (h : IsScenario α steps β) (hlen : steps.length = distance α β) :
    (steps.map Prod.fst).count .fusion = cycleQuotientCount α - componentCount α β ∧
      (steps.map Prod.fst).count .fission = cycleQuotientCount β - componentCount α β ∧
      2 * (steps.map Prod.fst).count .blockInterchange +
        (cycleQuotientCount α - componentCount α β) +
        (cycleQuotientCount β - componentCount α β) + cycleQuotientCount (β * α⁻¹) =
          Fintype.card E := by
  obtain ⟨l, hl, hβ, hl'⟩ := h.exists_swaps
  have h₁ := card_sub_cycleQuotientCount_le_length hl
  have hprod : l.prod = β * α⁻¹ := by rw [hβ, mul_inv_cancel_right]
  rw [hprod, hl'] at h₁
  have h₂ := cycleQuotientCount_le_count_fusion_add h
  have h₃ := cycleQuotientCount_le_count_fission_add h
  have h₄ := two_mul_distance_add α β
  have h₅ := length_eq_count_add (steps.map Prod.fst)
  rw [List.length_map] at h₅
  have h₆ := componentCount_le_left α β
  have h₇ := componentCount_le_right α β
  have h₈ := cycleQuotientCount_le_card (β * α⁻¹)
  omega

end Distance

/-! ### The chromosome graph -/

section Graph

-- The connected components of the chromosome graph are the classes of the join of the two
-- chromosome partitions.
theorem natCard_connectedComponent_chromosomeGraph (α β : Perm E) :
    Nat.card (chromosomeGraph α β).ConnectedComponent = componentCount α β := by
  set G := chromosomeGraph α β
  set s := SameCycle.setoid α ⊔ SameCycle.setoid β
  let toJoin : Quotient (SameCycle.setoid α) ⊕ Quotient (SameCycle.setoid β) → Quotient s :=
    Sum.elim (Setoid.map_of_le le_sup_left) (Setoid.map_of_le le_sup_right)
  have hadj : ∀ v w, G.Adj v w → toJoin v = toJoin w := by
    intro v w h
    obtain ⟨-, ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ v w).1 h <;> rfl
  have hreach : ∀ v w (p : G.Walk v w), toJoin v = toJoin w := by
    intro v w p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  -- The vertices `inl ⟦x⟧` and `inr ⟦x⟧` share a gene.
  have hlr : ∀ x : E, G.Adj (.inl (Quotient.mk _ x)) (.inr (Quotient.mk _ x)) := fun x =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨Sum.inl_ne_inr, Or.inl ⟨x, rfl, rfl⟩⟩
  -- Genes related in the join give connected chromosomes of `α`.
  have hker : s ≤ Setoid.ker fun x : E => G.connectedComponentMk (.inl (Quotient.mk _ x)) := by
    refine sup_le (fun x y hxy => ?_) (fun x y hxy => ?_)
    · rw [Setoid.ker_def, Quotient.sound (s := SameCycle.setoid α) hxy]
    · rw [Setoid.ker_def]
      refine SimpleGraph.ConnectedComponent.sound ((hlr x).reachable.trans ?_)
      have : (Sum.inr (Quotient.mk (SameCycle.setoid β) x) :
          Quotient (SameCycle.setoid α) ⊕ Quotient (SameCycle.setoid β)) =
            .inr (Quotient.mk _ y) := by rw [Quotient.sound (s := SameCycle.setoid β) hxy]
      rw [this]
      exact (hlr y).symm.reachable
  have hrep : ∀ v, ∃ x : E, G.connectedComponentMk v =
      G.connectedComponentMk (.inl (Quotient.mk _ x)) ∧ toJoin v = Quotient.mk s x := by
    rintro (a | b)
    · induction a using Quotient.inductionOn with | h x => exact ⟨x, rfl, rfl⟩
    · induction b using Quotient.inductionOn with
      | h x => exact ⟨x, (SimpleGraph.ConnectedComponent.sound (hlr x).reachable).symm, rfl⟩
  let F : G.ConnectedComponent → Quotient s :=
    SimpleGraph.ConnectedComponent.lift toJoin fun v w p _ => hreach v w p
  have hF : Function.Bijective F := by
    constructor
    · intro c d hcd
      induction c using SimpleGraph.ConnectedComponent.ind with | h v => ?_
      induction d using SimpleGraph.ConnectedComponent.ind with | h w => ?_
      obtain ⟨x, hvx, hvx'⟩ := hrep v
      obtain ⟨y, hwy, hwy'⟩ := hrep w
      have hxy : Quotient.mk s x = Quotient.mk s y := by
        rw [← hvx', ← hwy']; exact hcd
      rw [hvx, hwy]
      exact hker (Quotient.exact hxy)
    · intro c
      induction c using Quotient.inductionOn with
      | h x => exact ⟨G.connectedComponentMk (.inl (Quotient.mk _ x)), rfl⟩
  exact Nat.card_eq_of_bijective F hF

theorem chromosomeGraph_connected_iff [Finite E] (α β : Perm E) :
    (chromosomeGraph α β).Connected ↔ componentCount α β = 1 := by
  rw [← SimpleGraph.card_connectedComponent_eq_one_iff,
    natCard_connectedComponent_chromosomeGraph]

end Graph

end Domains.Biology.ComputationalBiology.FusionFissionBlockInterchange
