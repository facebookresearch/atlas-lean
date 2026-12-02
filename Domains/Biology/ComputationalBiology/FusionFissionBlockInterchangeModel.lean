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
components of `chromosomeGraph α β`, together with an optimal scenario in canonical order and the
numbers of events of each kind in every optimal scenario.

The proof follows C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295
(Lemmas 1, 2, 5 and 7 and Theorem 1), with two changes. Fusions and fissions are counted from
below through the number `ω` of classes of the join of the two chromosome partitions, which drops
by at most one at a fusion and does not change otherwise, instead of through the connected
components one at a time. The scenario is built in one pass over the whole genome: fusions inside
cycles of `β * α⁻¹` until every chromosome of `β` lies in one of the current genome, the same from
`β`, read backwards as fissions, and block-interchanges between the two resulting genomes, which
have the same chromosomes; each block-interchange is the split along two consecutive genes of a
cycle of `β * α⁻¹` followed by a join inside a cycle of the new quotient, as in the algorithm of
Y. C. Lin, C. L. Lu, H.-Y. Chang and C. Y. Tang, *An efficient algorithm for sorting by
block-interchanges and its application to the evolution of Vibrio species*, Journal of
Computational Biology 12 (2005), 102–112.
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

/-- **Fusion, fission and block-interchange events on circular genomes.** A genome whose genes
form a set `E` is a permutation of `E`, whose cycles, fixed points included, are its chromosomes.
`IsEvent k α β` says that one event of kind `k` transforms `α` into `β`:

* a fusion: `β = swap x y * α` with `x` and `y` on different chromosomes of `α`;
* a fission: `β = swap x y * α` with `x ≠ y` on the same chromosome of `α`;
* a block-interchange: `β = swap u v * swap x y * α` with `x ≠ y` and `u`, `v` on the chromosome
  of `x` and `y` in `α`, such that `u` and `v` lie on different chromosomes of `swap x y * α`.

Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295,
Methods (the permutation model of J. Meidanis and Z. Dias, and the block-interchange as two 2-cycles
of Y. C. Lin, C. L. Lu, H.-Y. Chang and C. Y. Tang). -/
def IsEvent : EventKind → Perm E → Perm E → Prop
  | .fusion, α, β => ∃ x y, ¬ α.SameCycle x y ∧ β = swap x y * α
  | .fission, α, β => ∃ x y, x ≠ y ∧ α.SameCycle x y ∧ β = swap x y * α
  | .blockInterchange, α, β => ∃ x y u v, x ≠ y ∧ α.SameCycle x y ∧ α.SameCycle x u ∧
      α.SameCycle x v ∧ ¬ (swap x y * α).SameCycle u v ∧ β = swap u v * swap x y * α

/-- **Fusion, fission and block-interchange scenarios.** `IsScenario α β ks` says that events whose
kinds, in order, are the list `ks` transform the genome `α` into the genome `β`, each event as in
`IsEvent`; the empty list transforms every genome into itself.

Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295,
Methods (series of events). -/
inductive IsScenario : Perm E → Perm E → List EventKind → Prop
  | nil (α : Perm E) : IsScenario α α []
  | cons {α β γ : Perm E} {k : EventKind} {ks : List EventKind} :
      IsEvent k α β → IsScenario β γ ks → IsScenario α γ (k :: ks)

/-- **Fusion, fission and block-interchange distance.** For genomes `α` and `β` on the same genes,
`distance α β` is the least length of a list `ks` of event kinds with `IsScenario α β ks`: the
minimum number of fusions, fissions and block-interchanges transforming `α` into `β` (the infimum
of a set of natural numbers, `0` if it were empty).

Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295,
section "Optimal scenario in canonical order" (the distance `d`). -/
noncomputable def distance (α β : Perm E) : ℕ :=
  sInf {m | ∃ ks : List EventKind, IsScenario α β ks ∧ ks.length = m}

end Definitions

/-- **Chromosome graph of two circular genomes.** For genomes `α` and `β` on the same genes, the
bipartite graph whose vertices are the chromosomes of `α` (the classes of `SameCycle α`) and those
of `β`, a chromosome of `α` being adjacent to a chromosome of `β` when they share a gene, and no
two chromosomes of the same genome being adjacent.

Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of circular genome
rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7 (2006), 295,
section "Algorithm" (the graph `G(α, I)`). -/
def chromosomeGraph (α β : Perm E) :
    SimpleGraph (Quotient (SameCycle.setoid α) ⊕ Quotient (SameCycle.setoid β)) :=
  SimpleGraph.fromRel fun a b =>
    ∃ x, a = .inl (Quotient.mk _ x) ∧ b = .inr (Quotient.mk _ x)

-- The number of classes of the join of the two chromosome partitions; it equals the number of
-- connected components of `chromosomeGraph α β` (`natCard_connectedComponent_chromosomeGraph`).
noncomputable def componentCount (α β : Perm E) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid α ⊔ SameCycle.setoid β))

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

variable [DecidableEq E]

theorem IsScenario.append {α β γ : Perm E} {ks ks' : List EventKind} (h : IsScenario α β ks)
    (h' : IsScenario β γ ks') : IsScenario α γ (ks ++ ks') := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem IsScenario.single {k : EventKind} {α β : Perm E} (h : IsEvent k α β) :
    IsScenario α β [k] :=
  .cons h (.nil β)

-- A scenario read backwards, with fusions and fissions exchanged (Lu et al., Lemma 2).
theorem IsScenario.reverse [Finite E] {α β : Perm E} {ks : List EventKind}
    (h : IsScenario α β ks) : IsScenario β α (ks.reverse.map EventKind.dual) := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih =>
    rw [List.reverse_cons, List.map_append]
    exact ih.append (IsScenario.single he.dual)

theorem EventKind.dual_dual (k : EventKind) : k.dual.dual = k := by cases k <;> rfl

theorem EventKind.dual_injective : Function.Injective EventKind.dual :=
  Function.LeftInverse.injective EventKind.dual_dual

theorem count_reverse_map_dual (ks : List EventKind) (k : EventKind) :
    (ks.reverse.map EventKind.dual).count k.dual = ks.count k := by
  rw [List.count_map_of_injective _ _ EventKind.dual_injective, List.count_reverse]

theorem length_eq_count_add (ks : List EventKind) :
    ks.length = ks.count .fusion + ks.count .fission + ks.count .blockInterchange := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases k <;> simp [ih] <;> omega

-- The transpositions of a scenario multiply to `β * α⁻¹`.
theorem IsScenario.exists_swaps {α β : Perm E} {ks : List EventKind} (h : IsScenario α β ks) :
    ∃ l : List (Perm E), (∀ τ ∈ l, τ.IsSwap) ∧ β = l.prod * α ∧
      l.length = ks.count .fusion + ks.count .fission + 2 * ks.count .blockInterchange := by
  induction h with
  | nil α => exact ⟨[], by simp, by simp, by simp⟩
  | @cons α β γ k ks he _ ih =>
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
theorem cycleQuotientCount_le_count_fusion_add {α β : Perm E} {ks : List EventKind}
    (h : IsScenario α β ks) :
    cycleQuotientCount α ≤ ks.count .fusion + componentCount α β := by
  induction h with
  | nil α => rw [componentCount_self]; omega
  | @cons α α₁ γ k ks he _ ih =>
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

theorem cycleQuotientCount_le_count_fission_add {α β : Perm E} {ks : List EventKind}
    (h : IsScenario α β ks) :
    cycleQuotientCount β ≤ ks.count .fission + componentCount α β := by
  have := cycleQuotientCount_le_count_fusion_add h.reverse
  rwa [show EventKind.fusion = EventKind.fission.dual from rfl, count_reverse_map_dual,
    componentCount_comm] at this

-- The lower bound: `n - f (β * α⁻¹) + f α + f β ≤ 2 * (length + ω)`.
theorem le_two_mul_length_add {α β : Perm E} {ks : List EventKind} (h : IsScenario α β ks) :
    Fintype.card E - cycleQuotientCount (β * α⁻¹) + cycleQuotientCount α + cycleQuotientCount β ≤
      2 * (ks.length + componentCount α β) := by
  obtain ⟨l, hl, hβ, hlen⟩ := h.exists_swaps
  have h₁ := card_sub_cycleQuotientCount_le_length hl
  have hprod : l.prod = β * α⁻¹ := by rw [hβ, mul_inv_cancel_right]
  rw [hprod, hlen] at h₁
  have h₂ := cycleQuotientCount_le_count_fusion_add h
  have h₃ := cycleQuotientCount_le_count_fission_add h
  rw [length_eq_count_add]
  omega

end Partitions

/-! ### An optimal scenario in canonical order -/

section Construction

variable [DecidableEq E] [Fintype E]

-- Fusions inside cycles of `β * α⁻¹`, until every chromosome of `β` lies in one of the genome.
theorem exists_fusions (α β : Perm E) :
    ∃ α' : Perm E,
      IsScenario α α' (List.replicate (cycleQuotientCount α - componentCount α β) .fusion) ∧
      SameCycle.setoid α' = SameCycle.setoid α ⊔ SameCycle.setoid β ∧
      cycleQuotientCount (β * α'⁻¹) =
        cycleQuotientCount (β * α⁻¹) + (cycleQuotientCount α - componentCount α β) := by
  induction hn : cycleQuotientCount α using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  subst hn
  by_cases hle : SameCycle.setoid β ≤ SameCycle.setoid α
  · have hsup : SameCycle.setoid α ⊔ SameCycle.setoid β = SameCycle.setoid α := sup_eq_left.2 hle
    have hω : componentCount α β = cycleQuotientCount α := by
      unfold componentCount; rw [hsup]; rfl
    refine ⟨α, ?_, hsup.symm, ?_⟩ <;> rw [hω, Nat.sub_self]
    · exact .nil α
    · rfl
  · obtain ⟨x, y, hπ, hxy⟩ := exists_sameCycle_mul_inv_of_not_le hle
    have hne : x ≠ y := by rintro rfl; exact hxy (SameCycle.refl α x)
    set α₁ := swap x y * α with hα₁
    have hc : cycleQuotientCount α₁ + 1 = cycleQuotientCount α :=
      cycleQuotientCount_swap_mul_of_not_sameCycle hxy
    have hs : SameCycle.setoid α₁ = SameCycle.setoid α ⊔ SameCycle.setoid (swap x y) :=
      sameCycle_setoid_swap_mul_of_not_sameCycle hxy
    have hjoin : SameCycle.setoid α₁ ⊔ SameCycle.setoid β =
        SameCycle.setoid α ⊔ SameCycle.setoid β := by
      rw [hs, sup_right_comm]
      exact sup_sameCycle_setoid_swap_eq_self (sameCycle_setoid_mul_inv_le α β hπ)
    have hω : componentCount α₁ β = componentCount α β := by
      unfold componentCount; rw [hjoin]
    have hq : cycleQuotientCount (β * α₁⁻¹) = cycleQuotientCount (β * α⁻¹) + 1 := by
      rw [hα₁, mul_inv_rev, swap_inv, ← mul_assoc]
      exact cycleQuotientCount_mul_swap_of_sameCycle hne hπ
    have hle₁ := componentCount_le_left α₁ β
    obtain ⟨α', hsc, hs', hq'⟩ := ih (cycleQuotientCount α₁) (by omega) α₁ rfl
    refine ⟨α', ?_, by rw [hs', hjoin], ?_⟩
    · have hk : cycleQuotientCount α - componentCount α β =
          (cycleQuotientCount α₁ - componentCount α₁ β) + 1 := by omega
      rw [hk, List.replicate_succ]
      exact .cons ⟨x, y, hxy, rfl⟩ hsc
    · rw [hq', hq, hω]; omega

-- Block-interchanges between two genomes with the same chromosomes (Lin et al.).
theorem exists_blockInterchanges (α β : Perm E)
    (h : SameCycle.setoid α = SameCycle.setoid β) :
    ∃ b : ℕ, IsScenario α β (List.replicate b .blockInterchange) ∧
      2 * b + cycleQuotientCount (β * α⁻¹) = Fintype.card E := by
  induction hn : Fintype.card E - cycleQuotientCount (β * α⁻¹) using Nat.strong_induction_on
    generalizing α with
  | _ n ih =>
  subst hn
  by_cases hβα : β * α⁻¹ = 1
  · have : α = β := (mul_inv_eq_one.1 hβα).symm
    subst this
    exact ⟨0, .nil α, by rw [hβα, cycleQuotientCount_one]; simp⟩
  · obtain ⟨x, hx⟩ : ∃ x, (β * α⁻¹) x ≠ x := by
      by_contra! hc; exact hβα (Perm.ext hc)
    set π := β * α⁻¹ with hπ
    set y := π x
    have hne : x ≠ y := fun h => hx h.symm
    have hπxy : π.SameCycle x y := ⟨1, by simp [y]⟩
    have hjoin : SameCycle.setoid α ⊔ SameCycle.setoid β = SameCycle.setoid α := by
      rw [h, sup_idem]
    have hαxy : α.SameCycle x y := by
      have := sameCycle_setoid_mul_inv_le α β hπxy
      rwa [hjoin] at this
    -- Split along `x` and `y`.
    set σ₁ := swap x y * α with hσ₁
    have hσ₁xy : ¬ σ₁.SameCycle x y := fun h' => (sameCycle_swap_mul_iff hne).1 h' hαxy
    have hsplit : SameCycle.setoid α = SameCycle.setoid σ₁ ⊔ SameCycle.setoid (swap x y) :=
      sameCycle_setoid_eq_swap_mul_sup hαxy
    have hσ₁α : SameCycle.setoid σ₁ ≤ SameCycle.setoid α := hsplit ▸ le_sup_left
    have hnle : ¬ SameCycle.setoid β ≤ SameCycle.setoid σ₁ := fun hle =>
      hσ₁xy (hle (show β.SameCycle x y from by
        change SameCycle.setoid β x y; rw [← h]; exact hαxy))
    -- Join inside a cycle of the new quotient.
    obtain ⟨u, v, hπ₁, huv⟩ := exists_sameCycle_mul_inv_of_not_le hnle
    have hαuv : α.SameCycle u v := by
      have h₁ := sameCycle_setoid_mul_inv_le σ₁ β hπ₁
      have h₂ : SameCycle.setoid σ₁ ⊔ SameCycle.setoid β ≤ SameCycle.setoid α :=
        sup_le hσ₁α (h ▸ le_rfl)
      exact h₂ h₁
    have hxu : α.SameCycle x u ∧ α.SameCycle x v := by
      have : (SameCycle.setoid σ₁ ⊔ SameCycle.setoid (swap x y)) u v := by
        rw [← hsplit]; exact hαuv
      rcases sup_sameCycle_setoid_swap_iff.1 this with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact absurd h' huv
      · exact ⟨(hσ₁α h₁).symm, hαxy.trans (hσ₁α h₂)⟩
      · exact ⟨hαxy.trans (hσ₁α h₁).symm, hσ₁α h₂⟩
    have hev : IsEvent .blockInterchange α (swap u v * σ₁) :=
      ⟨x, y, u, v, hne, hαxy, hxu.1, hxu.2, huv, by rw [hσ₁, mul_assoc]⟩
    have huv' : u ≠ v := by rintro rfl; exact huv (SameCycle.refl _ u)
    set γ := swap u v * σ₁ with hγ
    have hsγ : SameCycle.setoid γ = SameCycle.setoid β :=
      (sameCycle_setoid_of_isEvent_blockInterchange hev).trans h
    have hq₁ : cycleQuotientCount (β * σ₁⁻¹) = cycleQuotientCount π + 1 := by
      rw [hσ₁, mul_inv_rev, swap_inv, ← mul_assoc]
      exact cycleQuotientCount_mul_swap_of_sameCycle hne hπxy
    have hq₂ : cycleQuotientCount (β * γ⁻¹) = cycleQuotientCount π + 2 := by
      rw [hγ, mul_inv_rev, swap_inv, ← mul_assoc,
        cycleQuotientCount_mul_swap_of_sameCycle huv' hπ₁, hq₁]
    have hcard := cycleQuotientCount_le_card (β * γ⁻¹)
    obtain ⟨b, hsc, hb⟩ := ih (Fintype.card E - cycleQuotientCount (β * γ⁻¹)) (by omega) γ hsγ rfl
    exact ⟨b + 1, by rw [List.replicate_succ]; exact .cons hev hsc, by omega⟩

-- An optimal scenario in canonical order: fusions, then block-interchanges, then fissions.
theorem exists_canonical (α β : Perm E) :
    ∃ b : ℕ, IsScenario α β
        (List.replicate (cycleQuotientCount α - componentCount α β) .fusion ++
          List.replicate b .blockInterchange ++
          List.replicate (cycleQuotientCount β - componentCount α β) .fission) ∧
      2 * b + (cycleQuotientCount α - componentCount α β) +
        (cycleQuotientCount β - componentCount α β) + cycleQuotientCount (β * α⁻¹) =
          Fintype.card E := by
  obtain ⟨α', hsc₁, hs₁, hq₁⟩ := exists_fusions α β
  obtain ⟨β', hsc₃, hs₃, hq₃⟩ := exists_fusions β α'
  have hle : SameCycle.setoid β ≤ SameCycle.setoid α' := hs₁ ▸ le_sup_right
  have hsup : SameCycle.setoid β ⊔ SameCycle.setoid α' = SameCycle.setoid α' := sup_eq_right.2 hle
  have hω : componentCount β α' = componentCount α β := by
    unfold componentCount; rw [hsup, hs₁]
  have hsame : SameCycle.setoid α' = SameCycle.setoid β' := by rw [hs₃, hsup]
  obtain ⟨b, hsc₂, hb⟩ := exists_blockInterchanges α' β' hsame
  refine ⟨b, ?_, ?_⟩
  · have hrev := hsc₃.reverse
    rw [List.reverse_replicate, List.map_replicate, hω] at hrev
    exact (hsc₁.append hsc₂).append hrev
  · -- `f (β' * α'⁻¹) = f (β * α⁻¹) + (f α - ω) + (f β - ω)`.
    have h₁ : cycleQuotientCount (β' * α'⁻¹) = cycleQuotientCount (α' * β'⁻¹) := by
      rw [← cycleQuotientCount_inv, mul_inv_rev, inv_inv]
    have h₂ : cycleQuotientCount (α' * β⁻¹) = cycleQuotientCount (β * α'⁻¹) := by
      rw [← cycleQuotientCount_inv, mul_inv_rev, inv_inv]
    rw [hω] at hq₃
    rw [h₁, hq₃, h₂, hq₁] at hb
    omega

end Construction

/-! ### The distance -/

section Distance

variable [DecidableEq E] [Fintype E]

-- The canonical scenario has the least length, `(n - f (β * α⁻¹) + f α + f β) / 2 - ω`.
theorem two_mul_distance_add (α β : Perm E) :
    2 * (distance α β + componentCount α β) =
      Fintype.card E - cycleQuotientCount (β * α⁻¹) + cycleQuotientCount α +
        cycleQuotientCount β := by
  obtain ⟨b, hsc, hb⟩ := exists_canonical α β
  have hmem : ((cycleQuotientCount α - componentCount α β) + b +
      (cycleQuotientCount β - componentCount α β)) ∈
        {m | ∃ ks : List EventKind, IsScenario α β ks ∧ ks.length = m} :=
    ⟨_, hsc, by simp only [List.length_append, List.length_replicate, add_assoc]⟩
  have hle := Nat.sInf_le hmem
  obtain ⟨ks, hks, hlen⟩ := Nat.sInf_mem ⟨_, hmem⟩
  have hlow := le_two_mul_length_add hks
  rw [hlen] at hlow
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

-- `distance α β` is the length of some scenario, and no scenario is shorter.
omit [Fintype E] in
theorem exists_isScenario_length_eq_distance [Finite E] (α β : Perm E) :
    ∃ ks, IsScenario α β ks ∧ ks.length = distance α β := by
  have := Fintype.ofFinite E
  obtain ⟨b, hsc, -⟩ := exists_canonical α β
  exact Nat.sInf_mem (s := {m | ∃ ks : List EventKind, IsScenario α β ks ∧ ks.length = m})
    ⟨_, _, hsc, rfl⟩

omit [Fintype E] in
theorem distance_le_length {α β : Perm E} {ks : List EventKind} (h : IsScenario α β ks) :
    distance α β ≤ ks.length :=
  Nat.sInf_le ⟨ks, h, rfl⟩

-- In every optimal scenario there are `f α - ω` fusions, `f β - ω` fissions and
-- `(n - f (β * α⁻¹) - (f α - ω) - (f β - ω)) / 2` block-interchanges.
theorem count_of_length_eq_distance {α β : Perm E} {ks : List EventKind}
    (h : IsScenario α β ks) (hlen : ks.length = distance α β) :
    ks.count .fusion = cycleQuotientCount α - componentCount α β ∧
      ks.count .fission = cycleQuotientCount β - componentCount α β ∧
      2 * ks.count .blockInterchange + (cycleQuotientCount α - componentCount α β) +
        (cycleQuotientCount β - componentCount α β) + cycleQuotientCount (β * α⁻¹) =
          Fintype.card E := by
  obtain ⟨l, hl, hβ, hl'⟩ := h.exists_swaps
  have h₁ := card_sub_cycleQuotientCount_le_length hl
  have hprod : l.prod = β * α⁻¹ := by rw [hβ, mul_inv_cancel_right]
  rw [hprod, hl'] at h₁
  have h₂ := cycleQuotientCount_le_count_fusion_add h
  have h₃ := cycleQuotientCount_le_count_fission_add h
  have h₄ := two_mul_distance_add α β
  have h₅ := length_eq_count_add ks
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
