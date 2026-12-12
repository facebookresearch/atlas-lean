/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.SplitExamples
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Order.Interval.Set.Infinite

/-!
# Example 7: splits versus the finite subfamilies defining them

Example 7 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) separates splits from the finite
subfamilies of `ℱ` that witness them: a single split can be witnessed by orbit-infinitely many
minimal subfamilies. The atoms are equality atoms, acted on by `Equiv.Perm Atom`, and the carrier
`X` is the set `Finset Atom` of finite sets of atoms. For distinct atoms `a, b`,
`E_{a,b} = {F ∈ X | a ∈ F ↔ b ∈ F}` and `D_{a,b} = X \ E_{a,b}`; the family `ℱ` consists of all
these sets.

The paper's atoms `a₁, …, aₙ` are `a 0, …, a (n - 1)` here, for an embedding `a : ℕ ↪ Atom`, and
its family `𝒰 = {D_{a₁,a₂}, …, D_{aₙ₋₁,aₙ}, E_{a₁,aₙ}}` is `chain a n`.

## Main definitions

* `Cslib.Nominal.SplitExamples.FiniteSets.agreeSet a b`: the set `E_{a,b}`.
* `Cslib.Nominal.SplitExamples.FiniteSets.disagreeSet a b`: the set `D_{a,b}`.
* `Cslib.Nominal.SplitExamples.FiniteSets.family Atom`: the family `ℱ` of Example 7.
* `Cslib.Nominal.SplitExamples.FiniteSets.chain a n`: the subfamily `𝒰` above.
* `Cslib.Nominal.SplitExamples.FiniteSets.minimalCovers Atom`: the finite subfamilies of `ℱ`
  covering `X` from which no member can be removed, i.e. the minimal witnesses `𝒰` (with
  `𝒱 = ∅`) of the split `(X, ∅)`.

## Main results

* `smul_mem_family`, `hasAtMostOrbits_family`, `not_hasAtMostOrbits_family_one`: `ℱ` is
  equivariant and has exactly two orbits.
* `exists_support_family`: each member of `ℱ` has a support of size two.
* `isSplit_univ_empty`: `(X, ∅)` is a split, witnessed by `{D_{a,b}, E_{a,b}}` and `∅`.
* `isSplit_chain`, `chain_mem_minimalCovers`, `card_chain`: for every `n ≥ 2`, `chain a n` is a
  minimal witness of the split `(X, ∅)` with `n` members.
* `chain_mem_orbit_iff`: for each `n ≥ 2` the witnesses `chain a n` form one orbit, and
  different lengths give different orbits.
* `not_hasAtMostOrbits_minimalCovers`, `not_orbitFinite_minimalCovers`: the minimal witnesses of
  the single split `(X, ∅)` have infinitely many orbits.
* `not_isSplit_sUnion_diff_chain`: for `n ≥ 3`, after removing any member of `chain a n`, the
  union of the remaining members is not the first component of any split of `ℱ`.
* `isSplit_sUnion_diff_chain_two`, `isSplit_sUnion_diff_chain_two'`: for `n = 2`, removing
  either member of `chain a 2 = {D_{a₁,a₂}, E_{a₁,a₂}}` leaves the other, which is the first
  component of a split (`(E_{a₁,a₂}, D_{a₁,a₂})` or `(D_{a₁,a₂}, E_{a₁,a₂})`). Section 6.1,
  Example 7 states the strong deletion property without excluding `n = 2`; this boundary exception
  is a correction proved here, while plain cover minimality (`chain_mem_minimalCovers`) holds for
  all `n ≥ 2`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Example 7.
-/

@[expose] public section

namespace Cslib.Nominal.SplitExamples.FiniteSets

open scoped Pointwise

variable {Atom : Type*}

/-- `E_{a,b}`: the finite sets of atoms containing both or neither of `a` and `b`. -/
def agreeSet (a b : Atom) : Set (Finset Atom) :=
  {F | a ∈ F ↔ b ∈ F}

/-- `D_{a,b} = X \ E_{a,b}`: the finite sets of atoms containing exactly one of `a` and `b`. -/
def disagreeSet (a b : Atom) : Set (Finset Atom) :=
  (agreeSet a b)ᶜ

variable (Atom) in
/-- The family `ℱ` of Example 7: all sets `E_{a,b}` and `D_{a,b}` for distinct atoms `a, b`. -/
def family : Set (Set (Finset Atom)) :=
  {G | ∃ a b : Atom, a ≠ b ∧ (G = agreeSet a b ∨ G = disagreeSet a b)}

theorem mem_agreeSet {a b : Atom} {F : Finset Atom} : F ∈ agreeSet a b ↔ (a ∈ F ↔ b ∈ F) :=
  Iff.rfl

theorem mem_disagreeSet {a b : Atom} {F : Finset Atom} :
    F ∈ disagreeSet a b ↔ ¬(a ∈ F ↔ b ∈ F) :=
  Iff.rfl

theorem empty_mem_agreeSet (a b : Atom) : (∅ : Finset Atom) ∈ agreeSet a b := by
  simp [mem_agreeSet]

theorem empty_notMem_disagreeSet (a b : Atom) : (∅ : Finset Atom) ∉ disagreeSet a b :=
  fun h => h (empty_mem_agreeSet a b)

theorem agreeSet_ne_disagreeSet (a b c d : Atom) : agreeSet a b ≠ disagreeSet c d := fun h =>
  empty_notMem_disagreeSet c d (h ▸ empty_mem_agreeSet a b)

/-- **Trivial split of the finite-set family from two distinct atoms.** For distinct atoms `a` and
`b`, `(Set.univ, ∅)` is a split of `family Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7. -/
theorem isSplit_univ_empty {a b : Atom} (hab : a ≠ b) :
    IsSplit (family Atom) Set.univ ∅ := by
  classical
  refine ⟨Set.union_empty _, Set.disjoint_empty _, ⟨{disagreeSet a b, agreeSet a b}, ?_, ?_⟩,
    ⟨∅, by simp, by simp⟩⟩
  · intro G hG
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hG
    rcases hG with rfl | rfl
    · exact ⟨a, b, hab, Or.inr rfl⟩
    · exact ⟨a, b, hab, Or.inl rfl⟩
  · ext F
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
      Set.mem_univ, iff_true]
    by_cases hF : F ∈ agreeSet a b
    · exact ⟨_, Or.inr rfl, hF⟩
    · exact ⟨_, Or.inl rfl, hF⟩

/-- **Agreement and disagreement sets form a split.** For distinct atoms `a` and `b`,
`(agreeSet a b, disagreeSet a b)` is a split of `family Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7. -/
theorem isSplit_agreeSet_disagreeSet {a b : Atom} (hab : a ≠ b) :
    IsSplit (family Atom) (agreeSet a b) (disagreeSet a b) := by
  classical
  refine ⟨Set.union_compl_self _, disjoint_compl_right, ⟨{agreeSet a b}, ?_, by simp⟩,
    ⟨{disagreeSet a b}, ?_, by simp⟩⟩
  · simpa using ⟨a, b, hab, Or.inl rfl⟩
  · simpa using ⟨a, b, hab, Or.inr rfl⟩

/-! ### The chain families `𝒰 = {D_{a₁,a₂}, …, D_{aₙ₋₁,aₙ}, E_{a₁,aₙ}}` -/

section Chain

variable {a : ℕ ↪ Atom} {n : ℕ}

open Classical in
/-- `chain a n` consists of `agreeSet (a 0) (a (n - 1))` together with
`disagreeSet (a i) (a (i + 1))` for `i < n - 1`. -/
noncomputable def chain (a : ℕ ↪ Atom) (n : ℕ) : Finset (Set (Finset Atom)) :=
  insert (agreeSet (a 0) (a (n - 1)))
    ((Finset.range (n - 1)).image fun i => disagreeSet (a i) (a (i + 1)))

/-- The prefix `{a 0, …, a i}`. -/
def pre (a : ℕ ↪ Atom) (i : ℕ) : Finset Atom :=
  (Finset.range (i + 1)).map a

theorem mem_pre_iff {i j : ℕ} : a j ∈ pre a i ↔ j ≤ i := by
  rw [pre, Finset.mem_map' a, Finset.mem_range]
  omega

theorem pre_mem_disagreeSet_iff {i j : ℕ} :
    pre a i ∈ disagreeSet (a j) (a (j + 1)) ↔ j = i := by
  rw [mem_disagreeSet, mem_pre_iff, mem_pre_iff]
  omega

theorem disagreeSet_injective :
    Function.Injective fun i => disagreeSet (a i) (a (i + 1)) := by
  intro i j hij
  have hi : pre a i ∈ disagreeSet (a i) (a (i + 1)) := pre_mem_disagreeSet_iff.mpr rfl
  have hj : pre a i ∈ disagreeSet (a j) (a (j + 1)) := by
    have := congrArg (pre a i ∈ ·) hij
    simp only at this
    exact this.mp hi
  exact (pre_mem_disagreeSet_iff.mp hj).symm

theorem mem_chain {G : Set (Finset Atom)} :
    G ∈ chain a n ↔
      G = agreeSet (a 0) (a (n - 1)) ∨ ∃ i < n - 1, G = disagreeSet (a i) (a (i + 1)) := by
  classical
  simp only [chain, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  exact or_congr Iff.rfl ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

theorem agreeSet_mem_chain : agreeSet (a 0) (a (n - 1)) ∈ chain a n :=
  mem_chain.mpr (Or.inl rfl)

theorem disagreeSet_mem_chain {i : ℕ} (hi : i < n - 1) :
    disagreeSet (a i) (a (i + 1)) ∈ chain a n :=
  mem_chain.mpr (Or.inr ⟨i, hi, rfl⟩)

/-- `chain a n` is a subfamily of `ℱ` for `n ≥ 2`. -/
theorem chain_subset_family (hn : 2 ≤ n) :
    (↑(chain a n) : Set (Set (Finset Atom))) ⊆ family Atom := by
  intro G hG
  rcases mem_chain.mp (Finset.mem_coe.mp hG) with rfl | ⟨i, -, rfl⟩
  · exact ⟨_, _, a.injective.ne (by omega), Or.inl rfl⟩
  · exact ⟨_, _, a.injective.ne (by omega), Or.inr rfl⟩

/-- `chain a n` covers `X`. -/
theorem biUnion_chain : ⋃ G ∈ chain a n, G = Set.univ := by
  ext F
  simp only [Set.mem_univ, iff_true]
  by_contra hF
  have hD : ∀ i < n - 1, (a i ∈ F ↔ a (i + 1) ∈ F) := fun i hi => by
    by_contra h
    exact hF (Set.mem_iUnion₂.mpr ⟨_, disagreeSet_mem_chain hi, h⟩)
  have hall : ∀ j ≤ n - 1, (a 0 ∈ F ↔ a j ∈ F) := by
    intro j
    induction j with
    | zero => exact fun _ => Iff.rfl
    | succ j ih => exact fun hj => (ih (by omega)).trans (hD j (by omega))
  exact hF (Set.mem_iUnion₂.mpr ⟨_, agreeSet_mem_chain, hall (n - 1) le_rfl⟩)

theorem sUnion_chain : ⋃₀ (↑(chain a n) : Set (Set (Finset Atom))) = Set.univ := by
  rw [Set.sUnion_eq_biUnion]
  simpa using biUnion_chain (a := a) (n := n)

/-- **Trivial split from a chain of length at least two.** Given an injection `a : ℕ ↪ Atom` and
`n ≥ 2`, `(Set.univ, ∅)` is a split of `family Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7. -/
theorem isSplit_chain (a : ℕ ↪ Atom) (hn : 2 ≤ n) : IsSplit (family Atom) Set.univ ∅ :=
  ⟨Set.union_empty _, Set.disjoint_empty _, ⟨chain a n, chain_subset_family hn, biUnion_chain⟩,
    ⟨∅, by simp, by simp⟩⟩

/-- Removing one member of `chain a n` leaves a family whose union misses some finite set:
`∅` if the member is `E_{a 0, a (n - 1)}`, and the prefix `{a 0, …, a i}` if the member is
`D_{a i, a (i + 1)}`. -/
theorem exists_notMem_sUnion_diff_chain {G : Set (Finset Atom)} (hG : G ∈ chain a n) :
    ∃ F : Finset Atom, F ∉ ⋃₀ ((↑(chain a n) : Set (Set (Finset Atom))) \ {G}) ∧
      ((G = agreeSet (a 0) (a (n - 1)) ∧ F = ∅) ∨
        ∃ i < n - 1, G = disagreeSet (a i) (a (i + 1)) ∧ F = pre a i) := by
  rcases mem_chain.mp hG with rfl | ⟨i, hi, rfl⟩
  · refine ⟨∅, ?_, Or.inl ⟨rfl, rfl⟩⟩
    rintro ⟨H, ⟨hH, hHG⟩, hmem⟩
    rcases mem_chain.mp (Finset.mem_coe.mp hH) with rfl | ⟨j, -, rfl⟩
    · exact hHG rfl
    · exact empty_notMem_disagreeSet _ _ hmem
  · refine ⟨pre a i, ?_, Or.inr ⟨i, hi, rfl, rfl⟩⟩
    rintro ⟨H, ⟨hH, hHG⟩, hmem⟩
    rcases mem_chain.mp (Finset.mem_coe.mp hH) with rfl | ⟨j, -, rfl⟩
    · rw [mem_agreeSet, mem_pre_iff, mem_pre_iff] at hmem
      exact absurd (hmem.mp (Nat.zero_le i)) (by omega)
    · have hji := pre_mem_disagreeSet_iff.mp hmem
      subst hji
      exact hHG rfl

/-- **Pointwise cover minimality of `chain a n`.** Removing any member `G ∈ chain a n` leaves a
subfamily whose union is not `Set.univ`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7, for `n ≥ 2`;
the cases `n = 0` and `n = 1` are derived here. -/
theorem sUnion_diff_chain_ne_univ {G : Set (Finset Atom)} (hG : G ∈ chain a n) :
    ⋃₀ ((↑(chain a n) : Set (Set (Finset Atom))) \ {G}) ≠ Set.univ := by
  obtain ⟨F, hF, -⟩ := exists_notMem_sUnion_diff_chain hG
  exact fun h => hF (h ▸ Set.mem_univ F)

/-- `chain a n` has exactly `n` members for `n ≥ 1`. -/
theorem card_chain (hn : 1 ≤ n) : (chain a n).card = n := by
  classical
  rw [chain, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    (disagreeSet_injective (a := a)), Finset.card_range]
  · omega
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact agreeSet_ne_disagreeSet _ _ _ _ hi.symm

/-- **Failure of split-hood after deleting one chain member for `n ≥ 3`.** For `n ≥ 3` and any
`G ∈ chain a n`, the union of `chain a n` without `G` is not the first component of any split of
`family Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7 (qualified here to `n ≥ 3`). -/
theorem not_isSplit_sUnion_diff_chain (hn : 3 ≤ n) {G : Set (Finset Atom)} (hG : G ∈ chain a n)
    (V : Set (Finset Atom)) :
    ¬IsSplit (family Atom) (⋃₀ ((↑(chain a n) : Set (Set (Finset Atom))) \ {G})) V := by
  rintro ⟨hUV, hdisj, -, ⟨𝒱, h𝒱, hV⟩⟩
  set U := ⋃₀ ((↑(chain a n) : Set (Set (Finset Atom))) \ {G}) with hUdef
  have hmemU : ∀ {H : Set (Finset Atom)}, H ∈ chain a n → H ≠ G → H ⊆ U := fun hH hHG =>
    Set.subset_sUnion_of_mem ⟨Finset.mem_coe.mpr hH, hHG⟩
  have hVsub : ∀ H ∈ 𝒱, H ⊆ V := fun H hH => hV ▸ Set.subset_iUnion₂_of_subset H hH subset_rfl
  have hnotU : ∀ {F : Finset Atom}, F ∈ V → F ∉ U := fun hFV hFU =>
    Set.disjoint_left.mp hdisj hFU hFV
  obtain ⟨F, hFU, hcase⟩ := exists_notMem_sUnion_diff_chain hG
  have hFV : F ∈ V := (hUV ▸ Set.mem_univ F : F ∈ U ∪ V).resolve_left hFU
  obtain ⟨H, hH𝒱, hFH⟩ := Set.mem_iUnion₂.mp (hV ▸ hFV : F ∈ ⋃ H ∈ 𝒱, H)
  obtain ⟨c, d, hcd, hHcd⟩ := h𝒱 hH𝒱
  rcases hcase with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · -- Removed `E_{a 0, a (n - 1)}`: `H` contains `∅`, so `H = E_{c,d}`, which contains a
    -- singleton `{a j}` with `j ≤ 2` and `a j ∉ {c, d}`; but `{a j}` lies in some `D`.
    rcases hHcd with rfl | rfl
    · classical
      have hcard : ({c, d} : Finset Atom).card < ((Finset.range 3).map a).card := by
        rw [Finset.card_map, Finset.card_range]
        exact (Finset.card_le_two).trans_lt (by decide)
      obtain ⟨_, hmem, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hmem
      have hj : j < 3 := Finset.mem_range.mp hj
      have hsingle : {a j} ∈ agreeSet c d := by
        rw [mem_agreeSet, Finset.mem_singleton, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact ⟨fun h => absurd h.symm hnot.1, fun h => absurd h.symm hnot.2⟩
      have hV' : {a j} ∈ V := hVsub _ hH𝒱 hsingle
      let m := if j = 0 then 0 else j - 1
      have hm : m < n - 1 := by simp only [m]; split_ifs <;> omega
      have hmem' : {a j} ∈ disagreeSet (a m) (a (m + 1)) := by
        rw [mem_disagreeSet, Finset.mem_singleton, Finset.mem_singleton, a.injective.eq_iff,
          a.injective.eq_iff]
        simp only [m]
        split_ifs <;> omega
      exact hnotU hV' (hmemU (disagreeSet_mem_chain hm)
        (fun h => agreeSet_ne_disagreeSet _ _ _ _ h.symm) hmem')
    · exact empty_notMem_disagreeSet _ _ hFH
  · -- Removed `D_{a i, a (i + 1)}`: `H` cannot be an `E` (they contain `∅ ∈ U`), and if
    -- `H = D_{c,d}` then `{c}, {d} ∈ V`, which forces `{c, d} = {a 0, a (n - 1)}` and
    -- `i = 0 = n - 2`.
    have hEU : agreeSet (a 0) (a (n - 1)) ⊆ U :=
      hmemU agreeSet_mem_chain (agreeSet_ne_disagreeSet _ _ _ _)
    rcases hHcd with rfl | rfl
    · exact hnotU (hVsub _ hH𝒱 (empty_mem_agreeSet c d)) (hEU (empty_mem_agreeSet _ _))
    · have hsingle : ∀ x : Atom, {x} ∈ V →
          (x = a 0 ∧ i = 0) ∨ (x = a (n - 1) ∧ i = n - 2) := by
        intro x hx
        have hxE : {x} ∉ agreeSet (a 0) (a (n - 1)) := fun h => hnotU hx (hEU h)
        have hxD : ∀ j < n - 1, j ≠ i → {x} ∉ disagreeSet (a j) (a (j + 1)) := fun j hj hji h =>
          hnotU hx (hmemU (disagreeSet_mem_chain hj)
            (fun hEq => hji (disagreeSet_injective (a := a) hEq)) h)
        rw [mem_agreeSet, Finset.mem_singleton, Finset.mem_singleton] at hxE
        by_cases hx0 : a 0 = x
        · refine Or.inl ⟨hx0.symm, ?_⟩
          by_contra hi0
          refine hxD 0 (by omega) (Ne.symm hi0) ?_
          rw [mem_disagreeSet, Finset.mem_singleton, Finset.mem_singleton, ← hx0,
            a.injective.eq_iff,
            a.injective.eq_iff]
          omega
        · have hxn : a (n - 1) = x := by tauto
          refine Or.inr ⟨hxn.symm, ?_⟩
          by_contra hin
          refine hxD (n - 2) (by omega) (fun h => hin h.symm) ?_
          rw [mem_disagreeSet, Finset.mem_singleton, Finset.mem_singleton, ← hxn,
            a.injective.eq_iff,
            a.injective.eq_iff]
          omega
      have hc := hsingle c (hVsub _ hH𝒱 (by
        rw [mem_disagreeSet, Finset.mem_singleton, Finset.mem_singleton]
        exact fun h => hcd (h.mp rfl).symm))
      have hd := hsingle d (hVsub _ hH𝒱 (by
        rw [mem_disagreeSet, Finset.mem_singleton, Finset.mem_singleton]
        exact fun h => hcd (h.mpr rfl)))
      rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> rcases hd with ⟨hd', hd⟩ | ⟨hd', hd⟩
      · exact hcd hd'.symm
      · omega
      · omega
      · exact hcd hd'.symm

/-- **Deleting the disagreement set at length two leaves a split.** Removing
`disagreeSet (a 0) (a 1)` from `chain a 2` leaves a union that forms a split of `family Atom` with
`disagreeSet (a 0) (a 1)`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7, for the chain construction;
this length-two boundary exception is a correction proved here. -/
theorem isSplit_sUnion_diff_chain_two :
    IsSplit (family Atom)
      (⋃₀ ((↑(chain a 2) : Set (Set (Finset Atom))) \ {disagreeSet (a 0) (a 1)}))
      (disagreeSet (a 0) (a 1)) := by
  have hrem : (↑(chain a 2) : Set (Set (Finset Atom))) \ {disagreeSet (a 0) (a 1)} =
      {agreeSet (a 0) (a 1)} := by
    ext H
    simp only [Set.mem_sdiff, Finset.mem_coe, mem_chain, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hH | ⟨i, hi, rfl⟩, hne⟩
      · exact hH
      · obtain rfl : i = 0 := by omega
        exact absurd rfl hne
    · rintro rfl
      exact ⟨Or.inl rfl, agreeSet_ne_disagreeSet _ _ _ _⟩
  rw [hrem, Set.sUnion_singleton]
  exact isSplit_agreeSet_disagreeSet (a.injective.ne (by decide))

/-- **Deleting the agreement set at length two leaves a split.** Removing `agreeSet (a 0) (a 1)`
from `chain a 2` leaves a union that forms a split of `family Atom` with `agreeSet (a 0) (a 1)`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7, for the chain construction;
this length-two boundary exception is a correction proved here. -/
theorem isSplit_sUnion_diff_chain_two' :
    IsSplit (family Atom)
      (⋃₀ ((↑(chain a 2) : Set (Set (Finset Atom))) \ {agreeSet (a 0) (a 1)}))
      (agreeSet (a 0) (a 1)) := by
  have hrem : (↑(chain a 2) : Set (Set (Finset Atom))) \ {agreeSet (a 0) (a 1)} =
      {disagreeSet (a 0) (a 1)} := by
    ext H
    simp only [Set.mem_sdiff, Finset.mem_coe, mem_chain, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hH | ⟨i, hi, rfl⟩, hne⟩
      · exact absurd hH hne
      · obtain rfl : i = 0 := by omega
        rfl
    · rintro rfl
      exact ⟨Or.inr ⟨0, by decide, rfl⟩, fun h => agreeSet_ne_disagreeSet _ _ _ _ h.symm⟩
  rw [hrem, Set.sUnion_singleton]
  exact (isSplit_agreeSet_disagreeSet (a.injective.ne (by decide))).symm

end Chain

/-! ### Minimal witnesses of the split `(X, ∅)` are orbit-infinite -/

variable (Atom) in
/-- The minimal witnesses of the split `(X, ∅)`: finite subfamilies `𝒰 ⊆ ℱ` covering `X` from
which no member can be removed without losing the cover. -/
def minimalCovers : Set (Set (Set (Finset Atom))) :=
  {𝒰 | 𝒰.Finite ∧ 𝒰 ⊆ family Atom ∧ ⋃₀ 𝒰 = Set.univ ∧ ∀ G ∈ 𝒰, ⋃₀ (𝒰 \ {G}) ≠ Set.univ}

/-- **Chains of length at least two are minimal covers.** For `n ≥ 2`, `chain a n` belongs to
`minimalCovers Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7. -/
theorem chain_mem_minimalCovers {a : ℕ ↪ Atom} {n : ℕ} (hn : 2 ≤ n) :
    (↑(chain a n) : Set (Set (Finset Atom))) ∈ minimalCovers Atom :=
  ⟨(chain a n).finite_toSet, chain_subset_family hn, sUnion_chain,
    fun _ hG => sUnion_diff_chain_ne_univ (Finset.mem_coe.mp hG)⟩

/-! ### Equivariance and orbits -/

section Action

variable [DecidableEq Atom]

theorem smul_agreeSet (π : Equiv.Perm Atom) (a b : Atom) :
    π • agreeSet a b = agreeSet (π a) (π b) := by
  ext F
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [mem_agreeSet, Finset.mem_inv_smul_finset_iff, Equiv.Perm.smul_def]

theorem smul_disagreeSet (π : Equiv.Perm Atom) (a b : Atom) :
    π • disagreeSet a b = disagreeSet (π a) (π b) := by
  rw [disagreeSet, disagreeSet, Set.smul_set_compl, smul_agreeSet]

/-! ### The family `ℱ`: equivariance, orbits, supports -/

/-- `ℱ` is equivariant. -/
theorem smul_mem_family (π : Equiv.Perm Atom) {G : Set (Finset Atom)} (hG : G ∈ family Atom) :
    π • G ∈ family Atom := by
  obtain ⟨a, b, hab, rfl | rfl⟩ := hG
  · exact ⟨π a, π b, π.injective.ne hab, Or.inl (smul_agreeSet π a b)⟩
  · exact ⟨π a, π b, π.injective.ne hab, Or.inr (smul_disagreeSet π a b)⟩

/-- Every member of `family Atom` has some two-element support. -/
theorem exists_support_family {G : Set (Finset Atom)} (hG : G ∈ family Atom) :
    ∃ S : Finset Atom, S.card = 2 ∧ MulAction.Supports (Equiv.Perm Atom) (↑S : Set Atom) G := by
  obtain ⟨a, b, hab, hG⟩ := hG
  refine ⟨{a, b}, Finset.card_pair hab, fun π hπ => ?_⟩
  have ha : π a = a := hπ (by simp)
  have hb : π b = b := hπ (by simp)
  rcases hG with rfl | rfl
  · rw [smul_agreeSet, ha, hb]
  · rw [smul_disagreeSet, ha, hb]

omit [DecidableEq Atom] in
/-- Permutations act transitively on pairs of distinct atoms. -/
theorem exists_perm_pair {a b c d : Atom} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ π : Equiv.Perm Atom, π a = c ∧ π b = d := by
  have hinj : ∀ {x y : Atom}, x ≠ y → Function.Injective ![x, y] := by
    intro x y hxy i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![a, b] ![c, d] (hinj hab) (hinj hcd)
  exact ⟨π, by simpa using hπ 0, by simpa using hπ 1⟩

omit [DecidableEq Atom] in
/-- For `n ≥ 1`, `chain a n` depends only on the values `a i` for `i < n`. -/
theorem chain_congr {a b : ℕ ↪ Atom} {n : ℕ} (hn : 1 ≤ n) (h : ∀ i < n, a i = b i) :
    chain a n = chain b n := by
  classical
  unfold chain
  rw [h 0 (by omega), h (n - 1) (by omega)]
  congr 1
  refine Finset.image_congr fun i hi => ?_
  have hi : i < n - 1 := Finset.mem_range.mp hi
  rw [h i (by omega), h (i + 1) (by omega)]

/-- Permuting the atoms moves `chain a n` to the chain of the permuted atoms. -/
theorem smul_chain (π : Equiv.Perm Atom) (a : ℕ ↪ Atom) (n : ℕ) :
    π • (↑(chain a n) : Set (Set (Finset Atom))) = ↑(chain (a.trans π.toEmbedding) n) := by
  rw [← Set.image_smul]
  ext G
  simp only [Set.mem_image, Finset.mem_coe, mem_chain]
  constructor
  · rintro ⟨H, rfl | ⟨i, hi, rfl⟩, rfl⟩
    · exact Or.inl (smul_agreeSet π _ _)
    · exact Or.inr ⟨i, hi, smul_disagreeSet π _ _⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨_, Or.inl rfl, smul_agreeSet π _ _⟩
    · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, smul_disagreeSet π _ _⟩

/-- **Orbit classification of chains by length.** For `n, m ≥ 2`, `chain b m` lies in the
`Equiv.Perm Atom`-orbit of `chain a n` if and only if `n = m`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7. -/
theorem chain_mem_orbit_iff (a b : ℕ ↪ Atom) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (↑(chain b m) : Set (Set (Finset Atom))) ∈
        MulAction.orbit (Equiv.Perm Atom) (↑(chain a n) : Set (Set (Finset Atom))) ↔ n = m := by
  constructor
  · rintro ⟨π, hπ⟩
    have h := congrArg Set.ncard hπ
    simp only at h
    rwa [Set.ncard_smul_set, Set.ncard_coe_finset, Set.ncard_coe_finset, card_chain (by omega),
      card_chain (by omega)] at h
  · rintro rfl
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin n => a i) (fun i => b i)
      (fun i j h => Fin.ext (a.injective h)) (fun i j h => Fin.ext (b.injective h))
    refine ⟨π, ?_⟩
    change π • (↑(chain a n) : Set (Set (Finset Atom))) = ↑(chain b n)
    rw [smul_chain, chain_congr (by omega) fun i hi => hπ ⟨i, hi⟩]

variable [Infinite Atom]

variable (Atom) in
/-- The `i`-th atom of a fixed sequence of pairwise distinct atoms. -/
noncomputable def baseAtom (i : ℕ) : Atom :=
  Infinite.natEmbedding Atom i

omit [DecidableEq Atom] in
theorem baseAtom_ne : baseAtom Atom 0 ≠ baseAtom Atom 1 :=
  (Infinite.natEmbedding Atom).injective.ne (by decide)

/-- **Two-orbit upper bound for the finite-set family.** Over an infinite atom type,
`family Atom` has at most two orbits under `Equiv.Perm Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7. -/
theorem hasAtMostOrbits_family : HasAtMostOrbits (Equiv.Perm Atom) (family Atom) 2 := by
  classical
  let a₀ := baseAtom Atom 0
  let b₀ := baseAtom Atom 1
  refine ⟨{agreeSet a₀ b₀, disagreeSet a₀ b₀}, Finset.card_le_two, ?_, ?_⟩
  · intro G hG
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hG
    rcases hG with rfl | rfl
    · exact ⟨a₀, b₀, baseAtom_ne, Or.inl rfl⟩
    · exact ⟨a₀, b₀, baseAtom_ne, Or.inr rfl⟩
  · intro G hG
    obtain ⟨a, b, hab, hG⟩ := hG
    obtain ⟨π, hπa, hπb⟩ := exists_perm_pair (baseAtom_ne (Atom := Atom)) hab
    rcases hG with rfl | rfl
    · refine ⟨agreeSet a₀ b₀, by simp, π, ?_⟩
      change π • agreeSet a₀ b₀ = agreeSet a b
      rw [smul_agreeSet, hπa, hπb]
    · refine ⟨disagreeSet a₀ b₀, by simp, π, ?_⟩
      change π • disagreeSet a₀ b₀ = disagreeSet a b
      rw [smul_disagreeSet, hπa, hπb]

/-- **Non-coverage of the finite-set family by one orbit.** Over an infinite atom type, one orbit
under `Equiv.Perm Atom` does not cover `family Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7. -/
theorem not_hasAtMostOrbits_family_one : ¬HasAtMostOrbits (Equiv.Perm Atom) (family Atom) 1 := by
  classical
  intro h
  have hinv : ∀ (π : Equiv.Perm Atom) (G : Set (Finset Atom)),
      decide ((∅ : Finset Atom) ∈ π • G) = decide ((∅ : Finset Atom) ∈ G) := by
    intro π G
    rw [Set.mem_smul_set_iff_inv_smul_mem, Finset.smul_finset_empty]
  have hcard := h.card_le_of_invariant (fun G => decide ((∅ : Finset Atom) ∈ G)) hinv
    (T := {true, false}) ?_
  · exact absurd hcard (by decide)
  · intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨_, ⟨_, _, baseAtom_ne, Or.inl rfl⟩, by simp [empty_mem_agreeSet]⟩
    · exact ⟨_, ⟨_, _, baseAtom_ne, Or.inr rfl⟩, by simp [empty_notMem_disagreeSet]⟩

/-- **No finite orbit bound on minimal covers.** Over an infinite atom type, no finite number `l`
of `Equiv.Perm Atom`-orbits covers `minimalCovers Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7. -/
theorem not_hasAtMostOrbits_minimalCovers (l : ℕ) :
    ¬HasAtMostOrbits (Equiv.Perm Atom) (minimalCovers Atom) l := by
  refine not_hasAtMostOrbits_of_infinite_image Set.ncard (fun π 𝒰 => Set.ncard_smul_set π 𝒰) ?_ l
  refine (Set.Ici_infinite 2).mono fun n hn => ?_
  exact ⟨_, chain_mem_minimalCovers (a := Infinite.natEmbedding Atom) hn, by
    rw [Set.ncard_coe_finset, card_chain (by simp only [Set.mem_Ici] at hn; omega)]⟩

/-- **Minimal covers are not orbit-finite.** Over an infinite atom type, `minimalCovers Atom` is
not orbit-finite under `Equiv.Perm Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 7. -/
theorem not_orbitFinite_minimalCovers :
    ¬OrbitFinite (Equiv.Perm Atom) Atom (minimalCovers Atom) :=
  not_orbitFinite_of_forall_not_hasAtMostOrbits not_hasAtMostOrbits_minimalCovers

end Action

end Cslib.Nominal.SplitExamples.FiniteSets
