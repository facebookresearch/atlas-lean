/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.IntervalCases

/-!
# Indecomposable groups

A group is directly indecomposable if it is nontrivial and every decomposition as a direct
product has a trivial factor. Every simple group is indecomposable: the kernel of a projection
of a product of two nontrivial groups would be a proper nontrivial normal subgroup. The converse
fails: a nontrivial decomposition of $S_3$ would give two prime-order factors and make $S_3$
commutative, but $S_3$ is not commutative and has $A_3$ as a proper nontrivial normal subgroup.

## References

* J.S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01 (2025),
  Chapter 6, “Krull-Schmidt theorem,” p. 98 and Example 6.30(a).
-/

@[expose] public section

namespace MetaMathlibExt

open Equiv

universe u

/-- **Indecomposable group.** A group $G$ is indecomposable if it is nontrivial and for every
isomorphism $G \cong H \times K$, at least one factor is trivial. The definition tests factors in
the universe of $G$; this suffices because each factor is isomorphic to its image in $G$. There
is no finiteness assumption. See Milne, Chapter 6, p. 98, “Krull-Schmidt theorem.” -/
def IsIndecomposableGroup (G : Type u) [Group G] : Prop :=
  Nontrivial G ∧ ∀ (H K : Type u) [Group H] [Group K], (G ≃* H × K) →
    Subsingleton H ∨ Subsingleton K

private theorem isIndecomposableGroup_iff {G : Type u} [Group G] : IsIndecomposableGroup G ↔
    Nontrivial G ∧ ∀ (H K : Type u) [Group H] [Group K] [Nontrivial H] [Nontrivial K],
      IsEmpty (G ≃* H × K) := by
  constructor
  · rintro ⟨hG, h⟩
    refine ⟨hG, ?_⟩
    intro H K _ _ _ _
    exact ⟨fun e => (h H K e).elim (not_subsingleton H) (not_subsingleton K)⟩
  · rintro ⟨hG, h⟩
    refine ⟨hG, ?_⟩
    intro H K _ _ e
    rcases subsingleton_or_nontrivial H with hH | hH
    · exact Or.inl hH
    rcases subsingleton_or_nontrivial K with hK | hK
    · exact Or.inr hK
    exact ((h H K).false e).elim

/-- **Factors in arbitrary universes.** A direct product isomorphic to an indecomposable group
has a trivial factor, even if the factors and the original group lie in different universes. -/
theorem IsIndecomposableGroup.subsingleton_factor {G H K : Type*} [Group G] [Group H] [Group K]
    (h : IsIndecomposableGroup G) (e : G ≃* H × K) : Subsingleton H ∨ Subsingleton K := by
  let f : H →* G := e.symm.toMonoidHom.comp (MonoidHom.inl H K)
  let g : K →* G := e.symm.toMonoidHom.comp (MonoidHom.inr H K)
  have hf : Function.Injective f := e.symm.injective.comp fun _ _ he => congrArg Prod.fst he
  have hg : Function.Injective g := e.symm.injective.comp fun _ _ he => congrArg Prod.snd he
  let eH := MonoidHom.ofInjective hf
  let eK := MonoidHom.ofInjective hg
  rcases h.2 _ _ (e.trans (eH.prodCongr eK)) with hH | hK
  · exact Or.inl eH.injective.subsingleton
  · exact Or.inr eK.injective.subsingleton

open scoped Pointwise in
/-- **Criterion by complementary normal subgroups.** A group is indecomposable exactly when it is
nontrivial and, whenever two normal subgroups are complementary (every element is uniquely a
product in the prescribed order), at least one of them is trivial. -/
theorem isIndecomposableGroup_iff_normal_complements {G : Type u} [Group G] :
    IsIndecomposableGroup G ↔ Nontrivial G ∧
      ∀ (A B : Subgroup G) [A.Normal] [B.Normal], A.IsComplement' B → A = ⊥ ∨ B = ⊥ := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro A B hA hB hAB
    let eAB : A × B ≃* G :=
      { Equiv.ofBijective (fun p : A × B => (p.1 : G) * (p.2 : G)) hAB with
        map_mul' := by
          rintro ⟨a, b⟩ ⟨c, d⟩
          have hbc := Subgroup.commute_of_normal_of_disjoint B A hB hA hAB.disjoint.symm
            b c b.property c.property
          change ((a : G) * c) * ((b : G) * d) = ((a : G) * b) * ((c : G) * d)
          simp only [mul_assoc]
          rw [← mul_assoc (b : G) (c : G) (d : G), hbc.eq, mul_assoc] }
    rcases h.subsingleton_factor eAB.symm with ha | hb
    · exact Or.inl ((Subgroup.eq_bot_iff_forall A).mpr fun a h =>
        congrArg Subtype.val (ha.elim (⟨a, h⟩ : A) 1))
    · exact Or.inr ((Subgroup.eq_bot_iff_forall B).mpr fun b h =>
        congrArg Subtype.val (hb.elim (⟨b, h⟩ : B) 1))
  · rintro ⟨hG, h⟩
    refine isIndecomposableGroup_iff.mpr ⟨hG, ?_⟩
    intro H K _ _ _ _
    refine ⟨fun e => ?_⟩
    let A := ((MonoidHom.snd H K).comp e.toMonoidHom).ker
    let B := ((MonoidHom.fst H K).comp e.toMonoidHom).ker
    have hA (x : G) : x ∈ A ↔ (e x).2 = 1 := MonoidHom.mem_ker
    have hB (x : G) : x ∈ B ↔ (e x).1 = 1 := MonoidHom.mem_ker
    have hd : Disjoint A B := disjoint_iff_inf_le.mpr fun x hx => by
      apply Subgroup.mem_bot.mpr
      apply e.injective
      rw [map_one]
      exact Prod.ext ((hB x).mp hx.2) ((hA x).mp hx.1)
    have hc : A.IsComplement' B := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hd <|
      Set.eq_univ_of_forall fun x => Set.mem_mul.mpr
        ⟨e.symm ((e x).1, 1), (hA _).mpr (by simp), e.symm (1, (e x).2),
          (hB _).mpr (by simp), by rw [← map_mul]; simp⟩
    rcases h A B hc with ha | hb
    · obtain ⟨a, hne⟩ := exists_ne (1 : H)
      have hx : e.symm (a, 1) ∈ A := (hA _).mpr (by simp)
      have he := Subgroup.mem_bot.mp (ha ▸ hx)
      exact hne (by simpa using congrArg (fun z => (e z).1) he)
    · obtain ⟨b, hne⟩ := exists_ne (1 : K)
      have hx : e.symm (1, b) ∈ B := (hB _).mpr (by simp)
      have he := Subgroup.mem_bot.mp (hb ▸ hx)
      exact hne (by simpa using congrArg (fun z => (e z).2) he)

/-- **Simple groups are indecomposable.** A simple group cannot be a direct product of two
nontrivial groups: such a product would give two complementary nontrivial normal subgroups.
See Milne, Example 6.30(a). -/
theorem isIndecomposableGroup_of_isSimpleGroup (G : Type*) [Group G] [IsSimpleGroup G] :
    IsIndecomposableGroup G := by
  refine isIndecomposableGroup_iff_normal_complements.mpr ⟨inferInstance, ?_⟩
  intro A B _ _ hAB
  rcases Subgroup.Normal.eq_bot_or_eq_top A with hA | hA
  · exact Or.inl hA
  · exact Or.inr (top_disjoint.mp (hA ▸ hAB.disjoint))

/-- **$S_3$ is indecomposable but not simple.** The permutation group on three points is
indecomposable and its alternating subgroup $A_3$ is proper, nontrivial and normal.
See Milne, Example 6.30(a). -/
theorem perm_fin_three_indecomposable_with_proper_normal_subgroup :
    IsIndecomposableGroup (Perm (Fin 3)) ∧ (alternatingGroup (Fin 3)).Normal ∧
      alternatingGroup (Fin 3) ≠ ⊥ ∧ alternatingGroup (Fin 3) ≠ ⊤ := by
  have hS : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  refine ⟨isIndecomposableGroup_iff.mpr ⟨inferInstance, ?_⟩, inferInstance, ?_, ?_⟩
  · intro H K _ _ hH hK
    refine ⟨fun e => ?_⟩
    let : Finite (H × K) := Finite.of_equiv _ e.toEquiv
    let : Finite H := Finite.of_injective (fun h => (h, (1 : K)))
      (fun _ _ he => congrArg Prod.fst he)
    let : Finite K := Finite.of_injective (fun k => ((1 : H), k))
      (fun _ _ he => congrArg Prod.snd he)
    have hcard : Nat.card H * Nat.card K = 6 := by
      rw [← Nat.card_prod, ← Nat.card_congr e.toEquiv, hS]
    have hHlo : 2 ≤ Nat.card H := Finite.one_lt_card
    have hKlo : 2 ≤ Nat.card K := Finite.one_lt_card
    have hHhi : Nat.card H ≤ 3 := by
      have := Nat.mul_le_mul_left (Nat.card H) hKlo
      omega
    have hKhi : Nat.card K ≤ 3 := by
      have := Nat.mul_le_mul_right (Nat.card K) hHlo
      omega
    have hHp : Fact (Nat.card H).Prime := ⟨by interval_cases Nat.card H <;> decide⟩
    have hKp : Fact (Nat.card K).Prime := ⟨by interval_cases Nat.card K <;> decide⟩
    let : IsMulCommutative H := (isCyclic_of_prime_card (α := H) rfl).isMulCommutative
    let : IsMulCommutative K := (isCyclic_of_prime_card (α := K) rfl).isMulCommutative
    have hcomm : IsMulCommutative (Perm (Fin 3)) := e.isMulCommutative.mpr inferInstance
    have hle := Perm.isMulCommutative_iff_card_le_two.mp hcomm
    rw [Nat.card_fin] at hle
    omega
  · apply (Subgroup.nontrivial_iff_ne_bot _).mp
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  · intro h
    have hindex := alternatingGroup.index_eq_two (α := Fin 3)
    rw [h, Subgroup.index_top] at hindex
    exact (by decide : (1 : ℕ) ≠ 2) hindex

end MetaMathlibExt
