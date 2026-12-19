/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Antichain
import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.Order.Dilworth

@[expose] public section

section
namespace MathlibExt.Combinatorics.Order.DilworthCountable

/-!
# Countable Dilworth chain coloring

From a uniform bound on finite antichains, obtain a finite coloring whose
fibers are chains, covering possibly infinite orders.
-/

/-- Transfer an antichain in a finite subtype to an antichain in the ambient order. -/
private theorem isAntichain_map_subtype {α : Type*} [PartialOrder α] {s : Finset α}
    {A : Finset ↥s} (hA : IsAntichain (· ≤ ·) (A : Set ↥s)) :
    IsAntichain (· ≤ ·)
      ((A.map ⟨Subtype.val, Subtype.coe_injective⟩) : Set α) := by
  rw [Finset.coe_map]
  exact hA.image _ fun _ _ h => h

/-- The finite width of a finite subtype is bounded by the global bound. -/
private theorem maxAntichainSize_subtype_le {α : Type*} [PartialOrder α]
    {k : ℕ} (h : ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ k)
    (s : Finset α) :
    DilworthWanted.maxAntichainSize ↥s ≤ k := by
  obtain ⟨A, hA, hcard⟩ :=
    DilworthWanted.exists_isAntichain_card_eq_maxAntichainSize (α := ↥s)
  have hmap := isAntichain_map_subtype hA
  have hle := h _ hmap
  rw [Finset.card_map] at hle
  rw [← hcard]
  exact hle

/-- For each finite set, some coloring has comparable same-color elements within it. -/
private theorem exists_local_coloring {α : Type*} [PartialOrder α]
    {k : ℕ} (hkpos : 0 < k)
    (h : ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ k)
    (s : Finset α) :
    ∃ f : α → Fin k, ∀ a b : α, a ∈ s → b ∈ s →
      f a = f b → a ≤ b ∨ b ≤ a := by
  classical
  have hmax := maxAntichainSize_subtype_le h s
  rw [DilworthWanted.dilworth_decomposition] at hmax
  obtain ⟨C, hC, hcard⟩ :=
    DilworthWanted.exists_isChainCoverFin_card_eq_minChainCoverSize (α := ↥s)
  have hCk : C.card ≤ k := hcard ▸ hmax
  have hcov : ∀ a : ↥s, ∃ t : ↥C, a ∈ t.val := by
    intro a
    obtain ⟨t, htC, hat⟩ := hC.2 a
    exact ⟨⟨t, htC⟩, hat⟩
  choose ch hch using hcov
  let default : Fin k := ⟨0, hkpos⟩
  let color : ↥s → Fin k := fun a => Fin.castLE hCk (C.equivFin (ch a))
  refine ⟨fun a => if ha : a ∈ s then color ⟨a, ha⟩ else default, ?_⟩
  intro a b ha hb heq
  simp only [dite_eq_left ha, dite_eq_left hb] at heq
  have hequiv : C.equivFin (ch ⟨a, ha⟩) = C.equivFin (ch ⟨b, hb⟩) :=
    Fin.castLE_inj.mp heq
  have hchEq : ch ⟨a, ha⟩ = ch ⟨b, hb⟩ := C.equivFin.injective hequiv
  have htC : (ch ⟨a, ha⟩).val ∈ C := (ch ⟨a, ha⟩).property
  have hchain := hC.1 _ htC
  have haMem : (⟨a, ha⟩ : ↥s) ∈ ((ch ⟨a, ha⟩).val : Set ↥s) :=
    Finset.mem_coe.mpr (hch _)
  have hbMem : (⟨b, hb⟩ : ↥s) ∈ ((ch ⟨a, ha⟩).val : Set ↥s) := by
    have hb0 := hch ⟨b, hb⟩
    rw [← hchEq] at hb0
    exact Finset.mem_coe.mpr hb0
  by_cases hab : (⟨a, ha⟩ : ↥s) = ⟨b, hb⟩
  · have habVal : a = b := congrArg Subtype.val hab
    subst habVal
    exact Or.inl le_rfl
  · exact hchain haMem hbMem hab

/--
**Countable Dilworth chain coloring.** Let `α` be a partial order in which every
finite antichain has at most `k` elements. Then there is a coloring `α → Fin k`
whose fibers are chains.

This is the coloring half of the countable Dilworth theorem: finite Dilworth on
each finite subtype, stitched together by Rado's selection principle. It needs
no countability hypothesis since `Finset.rado_selection` applies to arbitrary
carriers.

Sources: AFP entry `Dilworth_Countable` (countable Dilworth via graph coloring
compactness); AFP entry `Prop_Compactness` (de Bruijn–Erdős coloring
compactness, including the zero-color case); R. P. Dilworth, A decomposition
theorem for partially ordered sets, Annals of Mathematics 51 (1950), 161-166,
DOI 10.2307/1969503; N. G. de Bruijn and P. Erdős, A colour problem for infinite
graphs and a problem in the theory of relations, Indagationes Mathematicae 13
(1951), 371-373.
-/
theorem exists_chain_coloring_of_forall_antichain_card_le
    {α : Type*} [PartialOrder α] {k : ℕ}
    (h : ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ k) :
    ∃ c : α → Fin k, ∀ i : Fin k, IsChain (· ≤ ·) {a | c a = i} := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hempty : IsEmpty α :=
      ⟨fun a => by
        have hA : IsAntichain (· ≤ ·) (({a} : Finset α) : Set α) := by
          rw [Finset.coe_singleton]
          exact IsAntichain.singleton
        have hle := h {a} hA
        rw [Finset.card_singleton] at hle
        omega⟩
    refine ⟨fun a => False.elim (hempty.false a), fun i => absurd i.2 (Nat.not_lt_zero _)⟩
  · choose g hg using exists_local_coloring hkpos h
    obtain ⟨χ, hχ⟩ := Finset.rado_selection (β := fun _ => Fin k) g
    refine ⟨χ, fun i => ?_⟩
    intro a ha b hb _
    simp only [Set.mem_ofPred_eq] at ha hb
    have habEq : χ a = χ b := ha.trans hb.symm
    obtain ⟨t, hst, heq⟩ := hχ {a, b}
    have hat : a ∈ t := hst (Finset.mem_insert_self a {b})
    have hbt : b ∈ t :=
      hst (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have haEq : χ a = g t a := heq a (Finset.mem_insert_self a {b})
    have hbEq : χ b = g t b :=
      heq b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hgEq : g t a = g t b := haEq.symm.trans (habEq.trans hbEq)
    exact hg t a b hat hbt hgEq

end MathlibExt.Combinatorics.Order.DilworthCountable
