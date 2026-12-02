/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Simproc.Factors

/-!
# Simple groups of order sixty

We find an index-five subgroup using the Sylow subgroups. Simplicity makes the coset
representation faithful, and its image is the unique index-two subgroup of the symmetric group.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Example 5.19, pp. 84–85,
<https://www.jmilne.org/math/CourseNotes/GT.pdf>.
-/

namespace IsSimpleGroup

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
private theorem cosetAction_injective {H : Subgroup G} (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [← H.normalCore_eq_ker]
  exact (Subgroup.Normal.eq_bot_or_eq_top H.normalCore).resolve_right fun h ↦
    hH (top_le_iff.mp (h ▸ H.normalCore_le))

private theorem index_ne_three (hG : Nat.card G = 60) (H : Subgroup G) : H.index ≠ 3 := by
  intro hi
  have hn : H ≠ ⊤ := fun h ↦ by simp [h] at hi
  have hd := Subgroup.card_dvd_of_injective _ (cosetAction_injective hn)
  rw [hG, Nat.card_perm, ← H.index_eq_card, hi] at hd
  norm_num [Nat.factorial] at hd

private theorem alternating_of_index_five (hG : Nat.card G = 60) (H : Subgroup G)
    (hi : H.index = 5) : Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let e : (G ⧸ H) ≃ Fin 5 := Fintype.equivFinOfCardEq (by
    simpa only [H.index_eq_card, Nat.card_eq_fintype_card] using hi)
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
  have hf : Function.Injective f := e.permCongrHom.injective.comp
    (cosetAction_injective (H := H) fun h ↦ by simp [h] at hi)
  have hc : Nat.card f.range = 60 :=
    (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm.trans hG
  have he : f.range = alternatingGroup (Fin 5) := by
    apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    rw [Subgroup.index_eq_card_div, Nat.card_perm, Nat.card_fin, hc]
    decide
  exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr he)⟩

private instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

omit [IsSimpleGroup G] in
private theorem card_two_sylow (hG : Nat.card G = 60) (P : Sylow 2 G) :
    Nat.card (P : Subgroup G) = 4 := by
  rw [P.card_eq_multiplicity, hG]
  norm_num [Nat.factorization]

omit [IsSimpleGroup G] in
private theorem card_five_sylow (hG : Nat.card G = 60) (P : Sylow 5 G) :
    Nat.card (P : Subgroup G) = 5 := by
  rw [P.card_eq_multiplicity, hG]
  norm_num [Nat.factorization]

omit [Finite G] in
private theorem sylow_count_ne_one {p : ℕ} (P : Sylow p G) (hp : Nat.card (P : Subgroup G) ≠ 1)
    (hlt : Nat.card (P : Subgroup G) < Nat.card G) : Nat.card (Sylow p G) ≠ 1 := by
  intro h
  have := (Nat.card_eq_one_iff_unique.mp h).1
  have := P.normal_of_subsingleton
  rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup G) with hb | ht
  · exact hp (Subgroup.card_eq_one.mpr hb)
  · simp [ht] at hlt

private theorem six_five_sylows (hG : Nat.card G = 60) : Nat.card (Sylow 5 G) = 6 := by
  obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
  have hc := card_five_sylow hG P
  have hd := P.card_dvd_index
  rw [Subgroup.index_eq_card_div, hG, hc] at hd
  have hn := sylow_count_ne_one P (by omega) (by omega)
  have hm := card_sylow_modEq_one 5 G
  change Nat.card (Sylow 5 G) % 5 = 1 at hm
  have hb := Nat.le_of_dvd (by decide : 0 < 60 / 5) hd
  interval_cases Nat.card (Sylow 5 G) <;> norm_num at *

private noncomputable def punctured {G : Type*} [Group G] [Finite G] (H : Subgroup G) : Finset G :=
  have := Classical.decEq G
  (H : Set G).toFinite.toFinset.erase 1

private theorem mem_punctured {G : Type*} [Group G] [Finite G] {H : Subgroup G} {x : G} :
    x ∈ punctured H ↔ x ≠ 1 ∧ x ∈ H := by classical simp [punctured]

private theorem card_punctured {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    (punctured H).card = Nat.card H - 1 := by
  classical
  rw [punctured, Finset.card_erase_of_mem (by simp), ← Set.ncard_eq_toFinset_card,
    ← Nat.card_coe_set_eq]
  rfl

private theorem disjoint_punctured {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (h : Disjoint H K) : Disjoint (punctured H) (punctured K) := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  obtain ⟨hne, hx⟩ := mem_punctured.mp hx
  exact hne (Subgroup.disjoint_def.mp h hx (mem_punctured.mp hy).2)

omit [IsSimpleGroup G] in
private theorem five_sylows_disjoint (hG : Nat.card G = 60) {P Q : Sylow 5 G} (hne : P ≠ Q) :
    Disjoint (P : Subgroup G) (Q : Subgroup G) := by
  let K := (P : Subgroup G) ⊓ (Q : Subgroup G)
  have hKP : K ≤ (P : Subgroup G) := inf_le_left
  have hKQ : K ≤ (Q : Subgroup G) := inf_le_right
  have hlt : K < (P : Subgroup G) := lt_of_le_of_ne hKP fun he ↦ hne (Sylow.ext
    (Subgroup.eq_of_le_of_card_ge (he ▸ hKQ) (by rw [card_five_sylow hG, card_five_sylow hG])))
  have hd := Subgroup.card_dvd_of_le hKP
  have hcard := Subgroup.card_lt_of_lt hlt
  rw [card_five_sylow hG] at hd hcard
  have ho := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd
  exact disjoint_iff.mpr (Subgroup.card_eq_one.mp (ho.resolve_right hcard.ne))

private noncomputable def sylowSupport (p : ℕ) (G : Type*) [Group G] [Finite G] : Finset G := by
  classical
  let _ := Fintype.ofFinite (Sylow p G)
  exact Finset.univ.biUnion fun P : Sylow p G ↦ punctured (P : Subgroup G)

private theorem mem_sylowSupport {G : Type*} [Group G] [Finite G] {p : ℕ} {x : G} :
    x ∈ sylowSupport p G ↔ ∃ P : Sylow p G, x ≠ 1 ∧ x ∈ (P : Subgroup G) := by
  classical simp [sylowSupport, mem_punctured]

private theorem card_sylowSupport {G : Type*} [Group G] [Finite G] {p n : ℕ}
    (hc : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = n)
    (hd : Pairwise fun P Q : Sylow p G ↦ Disjoint (P : Subgroup G) (Q : Subgroup G)) :
    (sylowSupport p G).card = Nat.card (Sylow p G) * (n - 1) := by
  classical
  let _ := Fintype.ofFinite (Sylow p G)
  rw [sylowSupport, Finset.card_biUnion]
  · simp [card_punctured, hc, Nat.card_eq_fintype_card]
  · exact fun P _ Q _ h ↦ disjoint_punctured (hd h)

omit [IsSimpleGroup G] in
private theorem five_support_eq (hG : Nat.card G = 60) [Fintype G] :
    sylowSupport 5 G = Finset.univ.filter (fun x : G ↦ orderOf x = 5) := by
  classical
  ext x
  simp only [mem_sylowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨P, hn, hx⟩
    have hd := (P : Subgroup G).orderOf_dvd_natCard hx
    rw [card_five_sylow hG] at hd
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left
      (hn ∘ orderOf_eq_one_iff.mp)
  · intro ho
    have hc : Nat.card (Subgroup.zpowers x) = 5 ^ 1 := by rw [Nat.card_zpowers, ho, pow_one]
    obtain ⟨P, hP⟩ := (IsPGroup.of_card hc).exists_le_sylow
    exact ⟨P, fun h ↦ by simp [h] at ho, hP (Subgroup.mem_zpowers x)⟩

private theorem overlapping_two_sylows (hG : Nat.card G = 60) (hs : Nat.card (Sylow 2 G) = 15) :
    ∃ P Q : Sylow 2 G, P ≠ Q ∧ ¬ Disjoint (P : Subgroup G) (Q : Subgroup G) := by
  classical
  by_contra! h
  let _ := Fintype.ofFinite G
  let orderFive := Finset.univ.filter (fun x : G ↦ orderOf x = 5)
  have h₂ := card_sylowSupport (card_two_sylow hG) (fun _ _ hn ↦ h _ _ hn)
  have h₅ : orderFive.card = 24 := by
    dsimp only [orderFive]
    rw [← five_support_eq hG, card_sylowSupport (card_five_sylow hG)
      (fun _ _ hn ↦ five_sylows_disjoint hG hn), six_five_sylows hG]
  have hd : Disjoint (sylowSupport 2 G) orderFive := by
    refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨P, -, hP⟩ := mem_sylowSupport.mp hx
    have ho := (Finset.mem_filter.mp hy).2
    have hdvd := (P : Subgroup G).orderOf_dvd_natCard hP
    rw [ho, card_two_sylow hG] at hdvd
    norm_num at hdvd
  have hb := (sylowSupport 2 G ∪ orderFive).card_le_univ
  rw [Finset.card_union_of_disjoint hd, h₂, h₅, hs, ← Nat.card_eq_fintype_card, hG] at hb
  omega

private theorem le_intersection_normalizer {G : Type*} [Group G] [Finite G]
    {K P : Subgroup G} (hKP : K ≤ P) (hc : Nat.card P = 4) : P ≤ Subgroup.normalizer K := by
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hc
  intro x hx
  apply Subgroup.mem_normalizer_fintype
  intro y hy
  have hxy : x * y = y * x := congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : P) ⟨y, hKP hy⟩)
  simpa [hxy, mul_assoc] using hy

private theorem normalizer_index_five (hG : Nat.card G = 60) {P Q : Sylow 2 G}
    (hne : P ≠ Q) (hn : ¬ Disjoint (P : Subgroup G) (Q : Subgroup G)) :
    (Subgroup.normalizer (↑((P : Subgroup G) ⊓ (Q : Subgroup G)) : Set G)).index = 5 := by
  let K := (P : Subgroup G) ⊓ (Q : Subgroup G)
  let N := Subgroup.normalizer (K : Set G)
  change N.index = 5
  have hKP : K ≤ (P : Subgroup G) := inf_le_left
  have hKQ : K ≤ (Q : Subgroup G) := inf_le_right
  have hP := card_two_sylow hG P
  have hQ := card_two_sylow hG Q
  have hPQ : ¬ (P : Subgroup G) ≤ (Q : Subgroup G) := fun h ↦
    hne (Sylow.ext (Subgroup.eq_of_le_of_card_ge h (by omega)))
  have hKlt := Subgroup.card_lt_of_lt (lt_of_le_of_ne hKP fun h ↦ hPQ (h ▸ hKQ))
  have hd := Subgroup.card_dvd_of_le hKP
  have hKbot : K ≠ ⊥ := fun h ↦ hn (disjoint_iff.mpr h)
  have hK1 : Nat.card K ≠ 1 := fun h ↦ hKbot (Subgroup.card_eq_one.mp h)
  have hK : Nat.card K = 2 := by
    rw [hP] at hd hKlt
    interval_cases Nat.card K <;> norm_num at *
  have hPN : (P : Subgroup G) ≤ N := le_intersection_normalizer hKP hP
  have hQN : (Q : Subgroup G) ≤ N := le_intersection_normalizer hKQ hQ
  have hNlt := Subgroup.card_lt_of_lt (lt_of_le_of_ne hPN fun he ↦
    hne (Sylow.ext (Subgroup.eq_of_le_of_card_ge (he ▸ hQN) (by omega)).symm))
  have hNtop : N ≠ ⊤ := by
    intro he
    have := Subgroup.normalizer_eq_top_iff.mp he
    rcases Subgroup.Normal.eq_bot_or_eq_top K with hb | ht
    · exact hKbot hb
    · simp [ht, hG] at hK
  have h1 : N.index ≠ 1 := fun h ↦ hNtop (Subgroup.index_eq_one.mp h)
  have h3 := index_ne_three hG N
  have hdiv := Subgroup.index_dvd_of_le hPN
  rw [(P : Subgroup G).index_eq_card_div, hG, hP] at hdiv
  have hprod := N.index_mul_card
  rw [hG] at hprod
  have hb := Nat.le_of_dvd (by decide : 0 < 60 / 4) hdiv
  interval_cases N.index <;> norm_num at *
  omega

/-- Every finite simple group of order $60$ is isomorphic to the alternating group on five letters.

Source: J. S. Milne, *Group Theory*, version 4.01, Example 5.19, pp. 84–85. -/
public theorem nonempty_mulEquiv_alternatingGroup_of_card_eq_sixty (hG : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
  have hc := card_two_sylow hG P
  have hd := P.card_dvd_index
  rw [(P : Subgroup G).index_eq_card_div, hG, hc] at hd
  have hn := sylow_count_ne_one P (by omega) (by omega)
  have hi := P.card_eq_index_normalizer
  have h3 := index_ne_three hG (Subgroup.normalizer (P : Set G))
  have hcases : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 60 / 4) hd
    interval_cases Nat.card (Sylow 2 G) <;> norm_num at *
    omega
  rcases hcases with h | h
  · exact alternating_of_index_five hG _ (hi.symm.trans h)
  · obtain ⟨Q, R, hQR, hmeet⟩ := overlapping_two_sylows hG h
    exact alternating_of_index_five hG _ (normalizer_index_five hG hQR hmeet)

end IsSimpleGroup
