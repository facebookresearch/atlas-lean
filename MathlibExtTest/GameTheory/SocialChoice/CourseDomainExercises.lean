/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation
public import MathlibExt.GameTheory.SocialChoice.CondorcetDomainBounds
import Mathlib.Tactic.FinCases

/-!
# Course exercises: single-peaked domains and Condorcet domains

Checked solutions for exercises 10.1–10.3 and 14.3 of the social choice and rank aggregation
course. Alternatives are `A = 0`, `B = 1`, `C = 2` on the axis `A < B < C`; ballots are the
labeled rankings `Label.order` of `CyclicRankAggregation`.

* Exercise 10.1. The single-peaked rankings are exactly `ABC`, `BAC`, `BCA`, `CBA`
  (`singlePeaked_label_iff`, `singlePeaked_set_eq`); the two others put `B` last
  (`forbidden_put_B_last`) and the allowed ones never do (`allowed_B_never_last`); the
  Condorcet cycle is not single-peaked (`condorcetProfile_not_singlePeaked`).
* Exercise 10.2. On the single-peaked profile `ABC`, `BCA`, `CBA`, strict majority is the
  ranking `BCA` (`spProfile_majority_iff`), whose top `B` is the median peak and the unique
  Condorcet winner (`spProfile_condorcetWinner_iff`). On `ABC`, `CBA` (`splitProfile` of
  `CyclicRankAggregation`) both ballots are single-peaked, the strict majority relation is
  empty, hence vacuously transitive and not complete (`split_majority_empty`).
* Exercise 10.3. The four single-peaked rankings form a Condorcet domain of size `4`
  (`isCondorcetDomain_spDomain3`, `ncard_spDomain3`), and every Condorcet domain on three
  alternatives has at most four rankings (`ncard_le_four_of_isCondorcetDomain`): five rankings
  contain one of the cyclic triples `ABC, BCA, CAB` or `ACB, CBA, BAC`, and each triple is a
  three-voter majority cycle (`not_isCondorcetDomain_of_cyclic` and
  `not_isCondorcetDomain_of_reverseCyclic`). So the maximum is exactly `4`
  (`max_condorcetDomain_three`).
* Exercise 14.3. The general results are in `CondorcetDomainBounds`: `card_singlePeakedOrders`
  (`2 ^ n` single-peaked orders on `n + 1` alternatives, by deleting the last-ranked endpoint),
  `exists_isCondorcetDomain_ncard_two_pow`, `isCondorcetDomain_pair` and
  `not_isCondorcetDomain_of_cyclic_triple`. On nine alternatives (guide alternative `k` is
  `k - 1 : Fin 9`): `256` single-peaked rankings
  (`card_singlePeaked_nine`) forming a Condorcet domain (`exists_condorcetDomain_nine_ncard`;
  a lower bound only). Any two rankings form a Condorcet domain (`pair_domain_nine`). The
  three specific rankings `cycOrder9 0`, `cycOrder9 1`, `cycOrder9 2` witness the cyclic-triple
  obstruction (`not_isCondorcetDomain_cyc9`). The general theorem places no restrictions on how
  the ballots rank the other alternatives.
-/

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.SocialChoice.CourseDomainExercises

open MathlibExt.Order (StrictTotalOrder)
open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle
open MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation

@[expose] public section

/-- Strict rankings of the three alternatives `A = 0`, `B = 1`, `C = 2`. -/
local notation "Ranking3" => StrictTotalOrder (Fin 3)

/-! ## Exercise 10.1: the single-peaked rankings on `A < B < C` -/

/-- A labeled ranking is single-peaked on `A < B < C` exactly when it is `ABC`, `BAC`, `BCA` or
`CBA`. -/
theorem singlePeaked_label_iff (l : Label) :
    IsSinglePeaked (fun _ : Unit => l.order) ↔ l = .ABC ∨ l = .BAC ∨ l = .BCA ∨ l = .CBA := by
  simp only [IsSinglePeaked, Label.order_lt]
  revert l
  decide

/-- The set of single-peaked strict rankings of three alternatives. -/
theorem singlePeaked_set_eq :
    {r : Ranking3 | IsSinglePeaked (fun _ : Unit => r)} =
      {Label.ABC.order, Label.BAC.order, Label.BCA.order, Label.CBA.order} := by
  ext r
  obtain ⟨l, rfl⟩ := exists_label r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    order_injective.eq_iff, singlePeaked_label_iff]

/-- The two excluded rankings `ACB` and `CAB` rank `B` below both other alternatives. -/
theorem forbidden_put_B_last :
    ∀ l : Label, l = .ACB ∨ l = .CAB → ∀ c : Fin 3, c ≠ 1 → l.order.lt c 1 := by
  simp only [Label.order_lt]
  decide

/-- Sen's never-bottom condition for this triple: in every single-peaked ranking some
alternative is ranked below `B`. -/
theorem allowed_B_never_last (l : Label) (hl : IsSinglePeaked (fun _ : Unit => l.order)) :
    ∃ c : Fin 3, l.order.lt 1 c := by
  rw [singlePeaked_label_iff] at hl
  simp only [Label.order_lt]
  revert l
  decide

/-- The Condorcet cycle is not single-peaked on `A < B < C`: its third ballot is `CAB`. -/
theorem condorcetProfile_not_singlePeaked : ¬ IsSinglePeaked condorcetProfile := by
  intro h
  have h2 : IsSinglePeaked (fun _ : Unit => Label.CAB.order) := fun _ => by
    rw [← condorcetProfile_eq_labels.2.2]
    exact h 2
  exact absurd ((singlePeaked_label_iff .CAB).mp h2) (by decide)

/-! ## Exercise 10.2: majority on single-peaked profiles -/

/-- The ballots `ABC`, `BCA`, `CBA`. -/
def spLabels : Fin 3 → Label := ![.ABC, .BCA, .CBA]

/-- The single-peaked three-voter profile `ABC`, `BCA`, `CBA`. -/
def spProfile : Profile (Fin 3) (Fin 3) :=
  ofRanks (fun i => (spLabels i).rank) fun i => (spLabels i).rank_injective

theorem spProfile_lt (i a b : Fin 3) :
    (spProfile i).lt a b ↔ (spLabels i).rank a < (spLabels i).rank b :=
  Iff.rfl

/-- Every ballot of `spProfile` is single-peaked. -/
theorem spProfile_singlePeaked : IsSinglePeaked spProfile := fun i =>
  (singlePeaked_label_iff (spLabels i)).mpr (by fin_cases i <;> decide) ()

/-- Strict majority on `ABC`, `BCA`, `CBA` is the ranking `BCA`. -/
theorem spProfile_majority_iff (a b : Fin 3) :
    MajorityPrefers spProfile a b ↔ Label.BCA.order.lt a b := by
  rw [majorityPrefers_iff_rank spProfile_lt, Label.order_lt]
  revert a b
  decide

/-- The peaks are `A`, `B`, `C`, with median `B`, and `B` is the unique Condorcet winner. -/
theorem spProfile_condorcetWinner_iff :
    (fun i => (spLabels i).top) = ![0, 1, 2] ∧
      ∀ a, IsCondorcetWinner spProfile a ↔ a = 1 := by
  refine ⟨by decide, fun a => ?_⟩
  simp only [IsCondorcetWinner, spProfile_majority_iff, Label.order_lt]
  revert a
  decide

/-- On `ABC`, `CBA` both ballots are single-peaked, and the strict majority relation is empty:
vacuously transitive, and not complete. -/
theorem split_majority_empty :
    IsSinglePeaked splitProfile ∧ (∀ a b : Fin 3, ¬ MajorityPrefers splitProfile a b) ∧
      (∀ a b c : Fin 3, MajorityPrefers splitProfile a b → MajorityPrefers splitProfile b c →
        MajorityPrefers splitProfile a c) ∧
      ¬ ∀ a b : Fin 3, a ≠ b → MajorityPrefers splitProfile a b ∨
        MajorityPrefers splitProfile b a := by
  have hnone : ∀ a b : Fin 3, ¬ MajorityPrefers splitProfile a b :=
    fun a b => (split_zero_margin a b).2
  refine ⟨fun i => ?_, hnone, fun a b _ hab => absurd hab (hnone a b), fun h => ?_⟩
  · simp only [splitProfile_lt]
    revert i
    decide
  · rcases h 0 1 (by decide) with h' | h' <;> exact hnone _ _ h'

/-! ## Exercise 10.3: the largest Condorcet domain on three alternatives -/

/-- The labels of the single-peaked rankings. -/
def spLabelSet : Finset Label := {.ABC, .BAC, .BCA, .CBA}

/-- The four single-peaked rankings. -/
def spDomain3 : Set Ranking3 := Label.order '' (spLabelSet : Set Label)

/-- **Lower bound.** The four single-peaked rankings form a Condorcet domain (Black). -/
theorem isCondorcetDomain_spDomain3 : IsCondorcetDomain spDomain3 := by
  apply isCondorcetDomain_of_singlePeaked
  rintro r ⟨l, hl, rfl⟩
  exact (singlePeaked_label_iff l).mpr (by revert hl; revert l; decide)

theorem ncard_spDomain3 : spDomain3.ncard = 4 := by
  rw [spDomain3, Set.ncard_image_of_injective _ order_injective, Set.ncard_coe_finset]
  rfl

/-- A domain containing `ACB`, `CBA` and `BAC` is not a Condorcet domain: on the triple
`A, C, B` they are the cyclic patterns `acb`, `cba`, `bac` (library
`not_isCondorcetDomain_of_cyclic_triple` with `a = A`, `b = C`, `c = B`). -/
theorem not_isCondorcetDomain_of_reverseCyclic {D : Set Ranking3}
    (hD : Label.ACB.order ∈ D ∧ Label.CBA.order ∈ D ∧ Label.BAC.order ∈ D) :
    ¬ IsCondorcetDomain D :=
  not_isCondorcetDomain_of_cyclic_triple (a := 0) (b := 2) (c := 1) hD.1 hD.2.1 hD.2.2
    ((Label.order_lt _ _ _).mpr (by decide)) ((Label.order_lt _ _ _).mpr (by decide))
    ((Label.order_lt _ _ _).mpr (by decide)) ((Label.order_lt _ _ _).mpr (by decide))
    ((Label.order_lt _ _ _).mpr (by decide)) ((Label.order_lt _ _ _).mpr (by decide))

/-- Missing two distinct labels leaves at most four. -/
theorem card_le_four_of_missing {S : Finset Label} {x y : Label} (hxy : x ≠ y) (hx : x ∉ S)
    (hy : y ∉ S) : S.card ≤ 4 := by
  have hsub : S ⊆ (Finset.univ.erase x).erase y := by
    intro l hl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hy (h ▸ hl), fun h => hx (h ▸ hl)⟩
  calc S.card ≤ ((Finset.univ.erase x).erase y).card := Finset.card_le_card hsub
    _ = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x)]
      rfl

open Classical in
/-- **Upper bound.** Every Condorcet domain on three alternatives has at most four rankings. -/
theorem ncard_le_four_of_isCondorcetDomain {D : Set Ranking3} (hD : IsCondorcetDomain D) :
    D.ncard ≤ 4 := by
  set S : Finset Label := Finset.univ.filter fun l => l.order ∈ D with hS
  have hDS : D = Label.order '' (S : Set Label) := by
    ext r
    obtain ⟨l, rfl⟩ := exists_label r
    simp [hS, order_injective.eq_iff]
  rw [hDS, Set.ncard_image_of_injective _ order_injective, Set.ncard_coe_finset]
  have hmemS : ∀ l, l ∈ S ↔ l.order ∈ D := fun l => by simp [hS]
  by_cases h1 : Label.ABC ∈ S ∧ Label.BCA ∈ S ∧ Label.CAB ∈ S
  · refine absurd hD (not_isCondorcetDomain_of_cyclic fun i => ?_)
    obtain ⟨e0, e1, e2⟩ := condorcetProfile_eq_labels
    fin_cases i
    · exact (show condorcetProfile 0 = cycOrder 0 from rfl) ▸ e0 ▸ (hmemS _).mp h1.1
    · exact (show condorcetProfile 1 = cycOrder 1 from rfl) ▸ e1 ▸ (hmemS _).mp h1.2.1
    · exact (show condorcetProfile 2 = cycOrder 2 from rfl) ▸ e2 ▸ (hmemS _).mp h1.2.2
  by_cases h2 : Label.ACB ∈ S ∧ Label.CBA ∈ S ∧ Label.BAC ∈ S
  · exact absurd hD (not_isCondorcetDomain_of_reverseCyclic
      ⟨(hmemS _).mp h2.1, (hmemS _).mp h2.2.1, (hmemS _).mp h2.2.2⟩)
  obtain ⟨x, hx, hxS⟩ : ∃ x : Label, (x = .ABC ∨ x = .BCA ∨ x = .CAB) ∧ x ∉ S := by
    by_contra hne
    have hall := fun z hz => Classical.byContradiction fun h => hne ⟨z, hz, h⟩
    exact h1 ⟨hall _ (Or.inl rfl), hall _ (Or.inr (Or.inl rfl)), hall _ (Or.inr (Or.inr rfl))⟩
  obtain ⟨y, hy, hyS⟩ : ∃ y : Label, (y = .ACB ∨ y = .CBA ∨ y = .BAC) ∧ y ∉ S := by
    by_contra hne
    have hall := fun z hz => Classical.byContradiction fun h => hne ⟨z, hz, h⟩
    exact h2 ⟨hall _ (Or.inl rfl), hall _ (Or.inr (Or.inl rfl)), hall _ (Or.inr (Or.inr rfl))⟩
  have hxy : x ≠ y := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  exact card_le_four_of_missing hxy hxS hyS

/-- **Exercise 10.3.** The largest Condorcet domain on three alternatives has exactly four
rankings. -/
theorem max_condorcetDomain_three :
    (∃ D : Set Ranking3, IsCondorcetDomain D ∧ D.ncard = 4) ∧
      ∀ D : Set Ranking3, IsCondorcetDomain D → D.ncard ≤ 4 :=
  ⟨⟨spDomain3, isCondorcetDomain_spDomain3, ncard_spDomain3⟩,
    fun _ hD => ncard_le_four_of_isCondorcetDomain hD⟩

/-! ## Exercise 14.3 on nine alternatives

The guide's axis `1 < 2 < ⋯ < 9` is `Fin 9` here: guide alternative `k` is `k - 1 : Fin 9`.
-/

/-- Three alternatives: `2 ^ 2 = 4` single-peaked orders, the four of exercise 10.1. -/
example : Nat.card (SinglePeakedOrders 3) = 4 := card_singlePeakedOrders 2

/-- **Exercise 14.3(a).** There are `256` single-peaked rankings of nine alternatives. -/
theorem card_singlePeaked_nine :
    Nat.card {r : StrictTotalOrder (Fin 9) // IsSinglePeaked (fun _ : Unit => r)} = 256 :=
  card_singlePeakedOrders 8

/-- **Exercise 14.3(a), the bound.** A Condorcet domain of `256` rankings of nine alternatives,
so the maximum for nine alternatives is at least `256`. -/
theorem exists_condorcetDomain_nine_ncard :
    ∃ D : Set (StrictTotalOrder (Fin 9)), IsCondorcetDomain D ∧ D.ncard = 256 :=
  exists_isCondorcetDomain_ncard_two_pow 8

/-- **Exercise 14.3(b).** Any two rankings of nine alternatives form a Condorcet domain. -/
theorem pair_domain_nine (r s : StrictTotalOrder (Fin 9)) :
    IsCondorcetDomain ({r, s} : Set (StrictTotalOrder (Fin 9))) :=
  isCondorcetDomain_pair r s

/-- Rank vectors on nine alternatives that order `0, 1, 2` as `abc`, `bca` and `cab` and rank
the other six alternatives below, in axis order. -/
def cycRank9 : Fin 3 → Fin 9 → ℕ
  | 0 => fun x => x.val
  | 1 => fun x => if x.val = 0 then 2 else if x.val = 1 then 0 else if x.val = 2 then 1 else x.val
  | 2 => fun x => if x.val = 0 then 1 else if x.val = 1 then 2 else if x.val = 2 then 0 else x.val

theorem cycRank9_injective (k : Fin 3) : Function.Injective (cycRank9 k) := by
  have h : ∀ (k : Fin 3) (a b : Fin 9), cycRank9 k a = cycRank9 k b → a = b := by decide
  exact fun a b => h k a b

/-- The three rankings of nine alternatives given by `cycRank9`. -/
def cycOrder9 (k : Fin 3) : StrictTotalOrder (Fin 9) :=
  MathlibExt.GameTheory.Matching.StableMechanism.rankOrder (cycRank9 k) (cycRank9_injective k)

theorem cycOrder9_lt (k : Fin 3) (a b : Fin 9) :
    (cycOrder9 k).lt a b ↔ cycRank9 k a < cycRank9 k b :=
  Iff.rfl

/-- **A concrete nine-alternative obstruction.** A domain containing each of the three specific
rankings `cycOrder9 0`, `cycOrder9 1` and `cycOrder9 2` is not a Condorcet domain. Their
restrictions to `0, 1, 2` cycle; all three put the remaining six alternatives below that triple. -/
theorem not_isCondorcetDomain_cyc9 {D : Set (StrictTotalOrder (Fin 9))}
    (hD : ∀ k, cycOrder9 k ∈ D) : ¬ IsCondorcetDomain D :=
  not_isCondorcetDomain_of_cyclic_triple (a := 0) (b := 1) (c := 2) (hD 0) (hD 1) (hD 2)
    ((cycOrder9_lt _ _ _).mpr (by decide)) ((cycOrder9_lt _ _ _).mpr (by decide))
    ((cycOrder9_lt _ _ _).mpr (by decide)) ((cycOrder9_lt _ _ _).mpr (by decide))
    ((cycOrder9_lt _ _ _).mpr (by decide)) ((cycOrder9_lt _ _ _).mpr (by decide))

end

end MathlibExtTest.GameTheory.SocialChoice.CourseDomainExercises
