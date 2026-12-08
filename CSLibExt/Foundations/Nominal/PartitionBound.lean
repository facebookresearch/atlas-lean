/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.Splits

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded size of finite partitions in orbit-finite families

This module formalizes Lemma 4 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021): for any
equivariant, orbit-finite family `ℱ` of finitely supported subsets of a nominal set `X` over
equality atoms, every finite partition `P ⊆ ℱ` of `X` into nonempty pairwise disjoint subsets has
size bounded by an explicit computable function of the orbit count and dimension of `ℱ`.

## Main definitions

* `Cslib.Nominal.partitionSizeBound`: explicit computable bound on the cardinality of a finite
  partition from an orbit-finite family of sets.

## Main results

* `card_le_of_isFinitePartition`: **Lemma 4** of Klin, Lasota, and Toruńczyk (FoSSaCS 2021).

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Lemma 4.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

/-- Explicit computable upper bound on the size of a finite partition from an equivariant family
with orbit-count bound `l` and dimension bound `d` (Lemma 4): letting
`k = splitSupportBound (2 * d) l d`, this equals
`2 * splitOrbitBound l d * (2 * k * (d + 1)) ^ k`. -/
def partitionSizeBound (l d : ℕ) : ℕ :=
  2 * splitOrbitBound l d * (2 * splitSupportBound (2 * d) l d * (d + 1)) ^
    splitSupportBound (2 * d) l d

private theorem succ_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc q + 1 + 1 ≤ (q + 1) + (q + 1) := by omega
      _ = 2 * (q + 1) := by omega
      _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (q + 1) := by rw [pow_succ']

/-- Elementary exponential-vs-polynomial bound used in Lemma 4. -/
private theorem nat_le_of_two_pow_le_mul_pow {L d k n : ℕ}
    (h : 2 ^ n ≤ L * (d * n + 1) ^ k) :
    n ≤ 2 * L * (2 * k * (d + 1)) ^ k := by
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero, mul_one] at h ⊢
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let q : ℕ := n / (2 * k)
    have h2kq_le : 2 * k * q ≤ n := Nat.mul_div_le n (2 * k)
    have hn_lt : n < 2 * k * (q + 1) := by
      have hmod : n % (2 * k) < 2 * k := Nat.mod_lt n (by omega)
      have hdiv : 2 * k * q + n % (2 * k) = n := Nat.div_add_mod n (2 * k)
      have hmul : 2 * k * (q + 1) = 2 * k * q + 2 * k := Nat.mul_succ _ _
      omega
    have hbase : d * n + 1 ≤ (2 * k * (d + 1)) * 2 ^ q := by
      have h1 : d * n + 1 ≤ (d + 1) * (n + 1) := by nlinarith
      have h2 : n + 1 ≤ 2 * k * (q + 1) := hn_lt
      calc d * n + 1 ≤ (d + 1) * (n + 1) := h1
        _ ≤ (d + 1) * (2 * k * (q + 1)) := Nat.mul_le_mul_left (d + 1) h2
        _ = (2 * k * (d + 1)) * (q + 1) := by ring
        _ ≤ (2 * k * (d + 1)) * 2 ^ q := Nat.mul_le_mul_left _ (succ_le_two_pow q)
    have hpow : (d * n + 1) ^ k ≤ (2 * k * (d + 1)) ^ k * 2 ^ (k * q) := by
      calc (d * n + 1) ^ k ≤ ((2 * k * (d + 1)) * 2 ^ q) ^ k := Nat.pow_le_pow_left hbase k
        _ = (2 * k * (d + 1)) ^ k * (2 ^ q) ^ k := mul_pow _ _ _
        _ = (2 * k * (d + 1)) ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    let C : ℕ := L * (2 * k * (d + 1)) ^ k
    have hle : 2 ^ n ≤ C * 2 ^ (k * q) := by
      calc 2 ^ n ≤ L * (d * n + 1) ^ k := h
        _ ≤ L * ((2 * k * (d + 1)) ^ k * 2 ^ (k * q)) := Nat.mul_le_mul_left L hpow
        _ = C * 2 ^ (k * q) := by dsimp [C]; ring
    have h2kq : 2 * k * q = 2 * (k * q) := by ring
    have hkq_le_n : k * q ≤ n := by omega
    have hsplit_pow : 2 ^ n = 2 ^ (n - k * q) * 2 ^ (k * q) := by
      rw [← pow_add, Nat.sub_add_cancel hkq_le_n]
    rw [hsplit_pow] at hle
    have hrem_pow : 2 ^ (n - k * q) ≤ C :=
      Nat.le_of_mul_le_mul_right hle (pow_pos (by decide : 0 < 2) (k * q))
    have hrem : n - k * q ≤ C := (Nat.lt_two_pow_self.le).trans hrem_pow
    have hkq_le_rem : k * q ≤ n - k * q := by omega
    calc n = k * q + (n - k * q) := (Nat.add_sub_of_le hkq_le_n).symm
      _ ≤ C + C := Nat.add_le_add (hkq_le_rem.trans hrem) hrem
      _ = 2 * C := by omega
      _ = 2 * L * (2 * k * (d + 1)) ^ k := by dsimp [C]; ring

/-- **Lemma 4** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021): for an equivariant, orbit-finite
family `ℱ` of finitely supported subsets of `X` over equality atoms (with at most `l` orbits and
dimension at most `d`), every finite partition `P ⊆ ℱ` of `X` into nonempty pairwise disjoint
subsets has cardinality at most `partitionSizeBound l d`. -/
theorem card_le_of_isFinitePartition {Atom X : Type*} [Infinite Atom] [DecidableEq Atom]
    [MulAction (Equiv.Perm Atom) X] [PermNominalSet Atom X]
    {ℱ : Set (FSSet Atom X)} {l d : ℕ}
    (hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ d)
    {P : Finset (FSSet Atom X)}
    (hPsub : (↑P : Set (FSSet Atom X)) ⊆ ℱ)
    (hPne : ∀ F ∈ P, F.carrier.Nonempty)
    (hPdisj : (P : Set (FSSet Atom X)).PairwiseDisjoint FSSet.carrier)
    (hPcov : (⋃ F ∈ P, F.carrier) = Set.univ) :
    P.card ≤ partitionSizeBound l d := by
  classical
  let 𝒢 : Set (FSSet Atom X) :=
    {G : FSSet Atom X | IsSplit (FSSet.carrier '' ℱ) G.carrier G.carrierᶜ}
  have h𝒢_inv : ∀ π : Equiv.Perm Atom, ∀ {G}, G ∈ 𝒢 → π • G ∈ 𝒢 := by
    intro π G hG
    have h := isSplit_smul hℱinv π hG
    have hcompl : (π • G.carrier)ᶜ = π • G.carrierᶜ := by
      ext x
      rw [Set.mem_compl_iff, Set.mem_smul_set_iff_inv_smul_mem,
        Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff]
    change IsSplit (FSSet.carrier '' ℱ) (π • G.carrier) (π • G.carrier)ᶜ
    rwa [hcompl]
  have h𝒢_dim : ∀ G ∈ 𝒢, (permSupp (Atom := Atom) G).card ≤ splitSupportBound (2 * d) l d := by
    intro G hG
    obtain ⟨S, hScard, hSU, -⟩ := splits_support_card_le hℱinv hℱorb hℱdim hG
    have hS' : MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) G :=
      FSSet.supports_iff_carrier.mpr hSU
    exact (Finset.card_le_card (permSupp_subset hS')).trans hScard
  have h𝒢_orb : HasAtMostOrbits (Equiv.Perm Atom) 𝒢 (splitOrbitBound l d) := by
    have hpair := hasAtMostOrbits_splits hℱinv hℱorb hℱdim
    refine hpair.of_injOn (f := fun G : FSSet Atom X => (G.carrier, G.carrierᶜ)) ?_ ?_ ?_ h𝒢_inv
    · intro π G
      refine Prod.ext rfl ?_
      ext x
      change x ∈ (π • G.carrier)ᶜ ↔ x ∈ π • G.carrierᶜ
      rw [Set.mem_compl_iff, Set.mem_smul_set_iff_inv_smul_mem,
        Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff]
    · intro G hG
      exact hG
    · intro G₁ _ G₂ _ hEq
      exact FSSet.ext (congrArg Prod.fst hEq)
  let S : Finset Atom := P.biUnion fun F => permSupp (Atom := Atom) F
  have hScard : S.card ≤ d * P.card := by
    calc S.card ≤ ∑ F ∈ P, (permSupp (Atom := Atom) F).card := Finset.card_biUnion_le
      _ ≤ ∑ _F ∈ P, d := Finset.sum_le_sum fun F hF => hℱdim F (hPsub hF)
      _ = P.card * d := by simp
      _ = d * P.card := Nat.mul_comm _ _
  have h𝒢_orb0 : HasAtMostOrbits (FixingPerm Atom (∅ : Finset Atom)) 𝒢 (splitOrbitBound l d) := by
    obtain ⟨reps, hcard, hsub, hcov⟩ := h𝒢_orb
    refine ⟨reps, hcard, hsub, fun G hG => ?_⟩
    obtain ⟨r, hr, π, rfl⟩ := hcov G hG
    exact ⟨r, hr, ⟨π, by simp⟩, rfl⟩
  have h𝒢_orbS : HasAtMostOrbits (FixingPerm Atom S) 𝒢
      (splitOrbitBound l d * (S.card + 1) ^ splitSupportBound (2 * d) l d) := by
    have h := hasAtMostOrbits_add_constants (C := (∅ : Finset Atom)) S
      (fun π _ hG => h𝒢_inv π.1 hG) h𝒢_orb0 (fun G hG => by simpa using h𝒢_dim G hG)
    rw [Finset.empty_union] at h
    exact h
  obtain ⟨oreps, horeps_card, -, horeps_cov⟩ := h𝒢_orbS
  have hmkG : ∀ 𝒰 ∈ P.powerset, ∃ G ∈ 𝒢, G.carrier = ⋃ F ∈ 𝒰, F.carrier := by
    intro 𝒰 h𝒰
    have h𝒰sub : 𝒰 ⊆ P := Finset.mem_powerset.mp h𝒰
    have hsplit : IsSplit (FSSet.carrier '' ℱ) (⋃ F ∈ 𝒰, F.carrier) (⋃ F ∈ P \ 𝒰, F.carrier) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hPcov]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_sdiff, exists_prop]
        constructor
        · rintro (⟨F, hF, hx⟩ | ⟨F, ⟨hF, -⟩, hx⟩)
          · exact ⟨F, h𝒰sub hF, hx⟩
          · exact ⟨F, hF, hx⟩
        · rintro ⟨F, hF, hx⟩
          by_cases hFU : F ∈ 𝒰
          · exact Or.inl ⟨F, hFU, hx⟩
          · exact Or.inr ⟨F, ⟨hF, hFU⟩, hx⟩
      · rw [Set.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨F₁, hF₁, hx₁'⟩ := Set.mem_iUnion₂.mp hx₁
        obtain ⟨F₂, hF₂, hx₂'⟩ := Set.mem_iUnion₂.mp hx₂
        have ⟨hF₂P, hF₂not⟩ := Finset.mem_sdiff.mp hF₂
        have hne : F₁ ≠ F₂ := fun h => hF₂not (h ▸ hF₁)
        exact Set.disjoint_left.mp (hPdisj (h𝒰sub hF₁) hF₂P hne) hx₁' hx₂'
      · refine ⟨𝒰.image FSSet.carrier, ?_, ?_⟩
        · intro K hK
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
          exact ⟨F, hPsub (h𝒰sub hF), rfl⟩
        · ext x
          simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
          exact ⟨fun ⟨_, ⟨F, hF, rfl⟩, hx⟩ => ⟨F, hF, hx⟩,
            fun ⟨F, hF, hx⟩ => ⟨F.carrier, ⟨F, hF, rfl⟩, hx⟩⟩
      · refine ⟨(P \ 𝒰).image FSSet.carrier, ?_, ?_⟩
        · intro K hK
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
          exact ⟨F, hPsub (Finset.mem_sdiff.mp hF).1, rfl⟩
        · ext x
          simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
          exact ⟨fun ⟨_, ⟨F, hF, rfl⟩, hx⟩ => ⟨F, hF, hx⟩,
            fun ⟨F, hF, hx⟩ => ⟨F.carrier, ⟨F, hF, rfl⟩, hx⟩⟩
    have hcompl : (⋃ F ∈ P \ 𝒰, F.carrier) = (⋃ F ∈ 𝒰, F.carrier)ᶜ :=
      eq_compl_of_partition hsplit.1 hsplit.2.1
    rw [hcompl] at hsplit
    obtain ⟨S', -, hS'U, -⟩ := splits_support_card_le hℱinv hℱorb hℱdim hsplit
    exact ⟨⟨⋃ F ∈ 𝒰, F.carrier, ⟨S', hS'U⟩⟩, hsplit, rfl⟩
  choose mkG hmkG_mem hmkG_carrier using hmkG
  have hpickRep : ∀ 𝒰 : ↥P.powerset, ∃ r ∈ oreps,
      mkG 𝒰.1 𝒰.2 ∈ MulAction.orbit (FixingPerm Atom S) r :=
    fun 𝒰 => horeps_cov (mkG 𝒰.1 𝒰.2) (hmkG_mem 𝒰.1 𝒰.2)
  choose toRep htoRep_mem htoRep_orb using hpickRep
  have htoRep_inj : Function.Injective toRep := by
    intro 𝒰₁ 𝒰₂ hEq
    obtain ⟨π₁, hπ₁⟩ := htoRep_orb 𝒰₁
    obtain ⟨π₂, hπ₂⟩ := htoRep_orb 𝒰₂
    dsimp only at hπ₁ hπ₂
    rw [← hEq] at hπ₂
    let π : FixingPerm Atom S := π₂ * π₁⁻¹
    have hπG : π • mkG 𝒰₁.1 𝒰₁.2 = mkG 𝒰₂.1 𝒰₂.2 := by
      dsimp only [π]
      rw [mul_smul, ← hπ₁, inv_smul_smul, hπ₂]
    apply Subtype.ext
    ext F
    have hmem_iff : ∀ (𝒰 : ↥P.powerset), F ∈ P →
        (F.carrier ⊆ (mkG 𝒰.1 𝒰.2).carrier ↔ F ∈ 𝒰.1) := by
      intro 𝒰 hFP
      rw [hmkG_carrier 𝒰.1 𝒰.2]
      constructor
      · intro hsub
        obtain ⟨x, hxF⟩ := hPne F hFP
        obtain ⟨F', hF'𝒰, hxF'⟩ := Set.mem_iUnion₂.mp (hsub hxF)
        have hF'P : F' ∈ P := Finset.mem_powerset.mp 𝒰.2 hF'𝒰
        by_contra hFnot
        have hne : F ≠ F' := fun h => hFnot (h ▸ hF'𝒰)
        exact Set.disjoint_left.mp (hPdisj hFP hF'P hne) hxF hxF'
      · intro hF𝒰
        exact Set.subset_iUnion₂_of_subset F hF𝒰 Set.Subset.rfl
    have hF_iff : F ∈ P → (F ∈ 𝒰₁.1 ↔ F ∈ 𝒰₂.1) := by
      intro hFP
      have hπF : π • F = F := by
        apply permSupp_supports (Atom := Atom) F π.1
        intro a ha
        exact fixingPerm_apply_of_mem π (Finset.mem_biUnion.mpr ⟨F, hFP, ha⟩)
      rw [← hmem_iff 𝒰₁ hFP, ← hmem_iff 𝒰₂ hFP, ← hπG]
      constructor
      · intro hsub
        have h' := Set.smul_set_mono (a := π.1) hsub
        change (π • F).carrier ⊆ (π • mkG 𝒰₁.1 𝒰₁.2).carrier at h'
        rwa [hπF] at h'
      · intro hsub
        have h' := Set.smul_set_mono (a := π.1⁻¹) hsub
        have hπinvF : π⁻¹ • F = F := by rw [inv_smul_eq_iff, hπF]
        change (π⁻¹ • F).carrier ⊆ (π⁻¹ • (π • mkG 𝒰₁.1 𝒰₁.2)).carrier at h'
        rwa [hπinvF, inv_smul_smul] at h'
    constructor
    · intro h
      exact (hF_iff (Finset.mem_powerset.mp 𝒰₁.2 h)).mp h
    · intro h
      exact (hF_iff (Finset.mem_powerset.mp 𝒰₂.2 h)).mpr h
  have h2pow :
      2 ^ P.card ≤ splitOrbitBound l d * (d * P.card + 1) ^ splitSupportBound (2 * d) l d := by
    have hcard_le : P.powerset.card ≤ oreps.card := by
      let img : Finset (FSSet Atom X) := Finset.univ.image toRep
      calc P.powerset.card = Fintype.card ↥P.powerset := (Fintype.card_coe _).symm
        _ = img.card := (Finset.card_image_of_injective Finset.univ htoRep_inj).symm
        _ ≤ oreps.card := Finset.card_le_card fun r hr => by
            obtain ⟨𝒰, -, rfl⟩ := Finset.mem_image.mp hr
            exact htoRep_mem 𝒰
    rw [Finset.card_powerset] at hcard_le
    calc 2 ^ P.card ≤ oreps.card := hcard_le
      _ ≤ splitOrbitBound l d * (S.card + 1) ^ splitSupportBound (2 * d) l d := horeps_card
      _ ≤ splitOrbitBound l d * (d * P.card + 1) ^ splitSupportBound (2 * d) l d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hScard) _)
  exact nat_le_of_two_pow_le_mul_pow h2pow

end Cslib.Nominal
