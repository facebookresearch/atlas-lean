/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.FiniteSubsetRanks
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

/-! # Derivative layers of the finite subsets of a convergent sequence -/

public noncomputable section

open Set TopologicalSpace Topology Filter
open scoped CantorBendixson OnePoint

namespace FiniteSubsetRank

local notation "Seq" => OnePoint ℕ
local notation "Hyp" => NonemptyCompacts Seq
local notation "small(" n ")" => Set.ofPred (fun K : Hyp ↦ And (Set.Finite (K : Set Seq))
  (LE.le (Set.ncard (K : Set Seq)) n))

private lemma first : (univ : Set Seq)ᵈ[1] = {∞} := by
  rw [show (1 : Ordinal) = 0 + 1 by simp, iteratedDerivedSet_succ,
    iteratedDerivedSet_zero, isClosed_univ.relDerivedSet_eq]
  ext x; rw [mem_derivedSet]; induction x using OnePoint.rec with
  | infty =>
    simp only [AccPt,principal_univ,inf_top_eq,mem_singleton_iff,iff_true]; infer_instance
  | coe n =>
    have ho : IsOpen ({(n : Seq)} : Set Seq) := by
      simpa only [image_singleton] using OnePoint.isOpenMap_coe _ (isOpen_discrete ({n} : Set ℕ))
    have hh := (isOpen_singleton_iff_punctured_nhds _).mp ho
    simp [AccPt,hh]

open scoped Classical in
private lemma seq_rank (x : Seq) (k : ℕ) : x ∈ (univ : Set Seq)ᵈ[(k : Ordinal)] ↔
    k ≤ (if x = ∞ then 1 else 0 : ℕ) := by
  classical
  have second : (univ : Set Seq)ᵈ[2] = ∅ := by
    rw [← one_add_one_eq_two, iteratedDerivedSet_succ, first,relDerivedSet_apply]
    apply eq_empty_iff_forall_notMem.mpr; rintro z ⟨hz,rfl : z = ∞⟩
    rw [mem_derivedSet,accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt] at hz
    simp at hz
  rcases k with _ | k; · simp
  rcases k with _ | k
  · change x ∈ (univ : Set Seq)ᵈ[((1 : ℕ) : Ordinal)] ↔ _
    rw [Nat.cast_one,first,mem_singleton_iff]; split <;> simp_all
  · have hh := iteratedDerivedSet_antitone (univ : Set Seq)
      (show (2 : Ordinal) ≤ ↑(k+2) by exact_mod_cast (by omega : 2 ≤ k+2))
    rw [second] at hh; rw [subset_empty_iff.mp hh]; by_cases he : x = ∞ <;> simp [he]

/-- **Finite subset spaces of a convergent sequence have arbitrarily large finite height.**

In the space of nonempty subsets of size at most $n>0$ of a convergent sequence with its
limit, a support missing the limit has rank zero. A support containing the limit has rank
$n-|A|+1$. In particular the singleton consisting of the limit is the only support of rank
$n$, and the next derivative is empty.

Source: Computed here from the collision formula. Viro et al., *Elementary Topology: Problem
Textbook*, §6′14, Problem 6.46, p. 34, asks about isolated and limit points of particular
subsets of the real and rational lines, not about derivatives of their finite subset spaces. -/
theorem convergent_layers (n : ℕ) [NeZero n] :
    (∀ (K : Hyp) (k : ℕ), K ∈ small(n)ᵈ[(k : Ordinal)] ↔ K ∈ small(n) ∧
      (k = 0 ∨ (∞ : Seq) ∈ K ∧ k ≤ n - (K : Set Seq).ncard + 1)) ∧
    small(n)ᵈ[(n : Ordinal)] = {({∞} : Hyp)} ∧ small(n)ᵈ[(↑(n+1) : Ordinal)] = ∅ := by
  classical
  have eval (K : Hyp) (k : ℕ) : K ∈ small(n)ᵈ[(k : Ordinal)] ↔ K ∈ small(n) ∧
      (k = 0 ∨ (∞ : Seq) ∈ K ∧ k ≤ n - (K : Set Seq).ncard + 1) := by
    have sub : small(n)ᵈ[(k : Ordinal)] ⊆ small(n) := by
      simpa only [iteratedDerivedSet_zero] using iteratedDerivedSet_antitone (small(n))
        (show 0 ≤ (k : Ordinal) from bot_le)
    by_cases mem : K ∈ small(n)
    · have fin := mem.1; let A := fin.toFinset
      have coeA : (A : Set Seq) = K := fin.coe_toFinset
      have card : (K : Set Seq).ncard = A.card := ncard_eq_toFinset_card _ fin
      have ha : A.Nonempty := by simpa [A] using K.nonempty
      let r (z : Seq) : ℕ := if z = ∞ then 1 else 0
      have h := collision A ha (card ▸ mem.2) r (fun z _ ↦ seq_rank z) k
      have eq : (⟨⟨(A : Set Seq),A.finite_toSet.isCompact⟩,ha⟩ : Hyp) = K :=
        NonemptyCompacts.ext coeA
      rw [eq] at h; rw [h,card]; simp only [mem,true_and]
      by_cases hi : (∞ : Seq) ∈ A
      · have hiK : (∞ : Seq) ∈ K := by simpa [A] using hi
        have hs : A.sup r = 1 := le_antisymm
          (Finset.sup_le fun z _ ↦ by dsimp only [r]; split <;> decide)
          (by simpa [r] using (Finset.le_sup (f := r) hi))
        simp [r,hi,hiK,hs,add_comm]; omega
      · have hiK : (∞ : Seq) ∉ K := by simpa [A] using hi
        have hs : A.sup r = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun z hz ↦ by
          have ne : z ≠ ∞ := fun e ↦ hi (e ▸ hz); simp [r,ne])
        simp [r,hi,hiK,hs]
    · exact ⟨fun h ↦ False.elim (mem (sub h)),fun h ↦ False.elim (mem h.1)⟩
  refine ⟨eval,?_,?_⟩
  · ext K; rw [eval,mem_singleton_iff]; constructor
    · rintro ⟨mem,h⟩; rcases h with e | ⟨hi,h⟩; · exact (NeZero.ne n e).elim
      have one : (K : Set Seq).ncard = 1 := by
        have := mem.2; have := K.nonempty.ncard_pos mem.1; omega
      apply NonemptyCompacts.ext; obtain ⟨z,hz⟩ := ncard_eq_one.mp one
      have ez : (∞ : Seq) = z := by
        have hmem : (∞ : Seq) ∈ (K : Set Seq) := hi; rwa [hz,mem_singleton_iff] at hmem
      simpa [ez] using hz
    · rintro rfl; simp [NeZero.one_le]
  · apply eq_empty_iff_forall_notMem.mpr; intro K hk; obtain ⟨mem,h⟩ := (eval K (n+1)).mp hk
    have := K.nonempty.ncard_pos mem.1; have := mem.2; omega

end FiniteSubsetRank
