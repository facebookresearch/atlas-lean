/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits

/-! # Normalized incompatibility lies in `(0, 1]`

The normalized incompatibility of a split system `S` on `n ≥ 2` taxa whose members
all have both sides nonempty (the empty system included), the least number of trees
displaying `S` divided by the universal incompatibility `U(n)`, lies in `(0, 1]`.

Sources: M. Hendriksen and N. Kapust, "On the comparison of incompatibility of split
systems across different numbers of taxa", Bulletin of Mathematical Biology 83 (2021), 78,
https://doi.org/10.1007/s11538-021-00911-6; numbering of arXiv:2004.00062, same in both,
https://doi.org/10.48550/arXiv.2004.00062: Theorem 2.1 (splits equivalence, quoted via
`splits_equivalence`), Section 2 (the incompatibility `κ(N)`) and Section 5 (the normalized
incompatibility `Norm(N)` and the `(0, 1]` bound).
-/

@[expose] public section

namespace WantedExt.Biology.UniversalTreeSetWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

/-- A family of `k` unrooted binary phylogenetic trees on `n` taxa is a **universal tree
set** when every split of the taxon set — every `A` with both sides `A` and `Aᶜ`
nonempty — is displayed by some tree, that is, when either side `A` or `Aᶜ` lies in its
edge splits. -/
def IsUniversalTreeSet (n k : ℕ) (trees : Fin k → UnrootedBinaryTree (Fin n)) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → Aᶜ.Nonempty →
    ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)

/-- The **universal incompatibility** `U(n)`: the minimum size of a universal tree set on
`n` taxa. -/
noncomputable def universalIncompatibility (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin n), IsUniversalTreeSet n k trees}

/-- The least number of trees needed to display every split of a split system `S`,
counted up to complement as in `IsUniversalTreeSet`. Following the source, a tree set
has size `k ≥ 1`, so the minimum is over `1 ≤ k`. -/
noncomputable def minTreesForSplitSystem (n : ℕ) (S : Finset (Finset (Fin n))) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
    ∀ A ∈ S, ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)}

/-- The **normalized incompatibility** of a split system `S` on `n` taxa: the least number
of trees displaying `S` divided by `U(n)`.

Source: Hendriksen and Kapust, Bulletin of Mathematical Biology 83 (2021), 78, Section 5
(`Norm(N)`). -/
noncomputable def normalizedIncompatibility (n : ℕ) (S : Finset (Finset (Fin n))) : ℝ :=
  (minTreesForSplitSystem n S : ℝ) / (universalIncompatibility n : ℝ)

/-- Every split is compatible with itself. -/
private theorem compatible_self (n : ℕ) (A : Finset (Fin n)) : Compatible A A := by
  unfold Compatible
  exact Or.inr (Or.inl disjoint_compl_right)

/-- On `n ≥ 2` taxa, `1 < Fintype.card (Fin n)`. -/
private theorem one_lt_card_fin (n : ℕ) (hn : 2 ≤ n) : 1 < Fintype.card (Fin n) := by
  rw [Fintype.card_fin]
  omega

/-- On `n ≥ 2` taxa there is a split with both sides nonempty. -/
private theorem exists_split_both_nonempty (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Finset (Fin n), A.Nonempty ∧ Aᶜ.Nonempty := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  let a : Fin n := ⟨0, h0⟩
  let b : Fin n := ⟨1, h1⟩
  have hab : a ≠ b := by
    intro h
    simp [a, b] at h
  refine ⟨{a}, Finset.singleton_nonempty a, ?_⟩
  have hb : b ∈ ({a} : Finset (Fin n))ᶜ := by
    rw [Finset.mem_compl, Finset.mem_singleton]
    exact Ne.symm hab
  exact ⟨b, hb⟩

/-- On `n ≥ 2` taxa, a split with both sides nonempty is displayed by some tree. -/
private theorem exists_tree_for_split (n : ℕ) (hn : 2 ≤ n) (A : Finset (Fin n))
    (hA : A.Nonempty ∧ Aᶜ.Nonempty) : ∃ T : UnrootedBinaryTree (Fin n), A ∈ edgeSplits T := by
  have hcard := one_lt_card_fin n hn
  have hne : ∀ B ∈ ({A} : Finset (Finset (Fin n))), B.Nonempty ∧ Bᶜ.Nonempty := by
    intro B hB
    rw [Finset.mem_singleton] at hB
    subst hB
    exact hA
  have hcomp : ∀ B ∈ ({A} : Finset (Finset (Fin n))),
      ∀ C ∈ ({A} : Finset (Finset (Fin n))), Compatible B C := by
    intro B hB C hC
    rw [Finset.mem_singleton] at hB hC
    subst hB
    subst hC
    apply compatible_self
  obtain ⟨T, hT⟩ := (splits_equivalence hcard {A} hne).mpr hcomp
  exact ⟨T, hT (Finset.mem_singleton_self A)⟩

/-- All splits on `n` taxa: those with both sides nonempty. -/
private noncomputable def allSplits (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun A => A.Nonempty ∧ Aᶜ.Nonempty)

/-- `A ∈ allSplits n` iff `A` has both sides nonempty. -/
private theorem mem_allSplits (n : ℕ) (A : Finset (Fin n)) :
    A ∈ allSplits n ↔ A.Nonempty ∧ Aᶜ.Nonempty := by
  unfold allSplits
  rw [Finset.mem_filter]
  simp

/-- A universal tree set exists on `n ≥ 2` taxa. -/
private theorem exists_universal_trees (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, ∃ trees : Fin k → UnrootedBinaryTree (Fin n), IsUniversalTreeSet n k trees := by
  have h_each : ∀ s : ↥(allSplits n), ∃ T : UnrootedBinaryTree (Fin n), s.val ∈ edgeSplits T := by
    intro s
    have hA : s.val.Nonempty ∧ s.valᶜ.Nonempty := (mem_allSplits n s.val).mp s.property
    exact exists_tree_for_split n hn s.val hA
  choose f hf using h_each
  have hcard_eq : Fintype.card ↥(allSplits n) = (allSplits n).card :=
    Fintype.card_coe (allSplits n)
  let e : ↥(allSplits n) ≃ Fin (allSplits n).card := Fintype.equivFinOfCardEq hcard_eq
  refine ⟨(allSplits n).card, fun i => f (e.symm i), ?_⟩
  intro A hA1 hA2
  have hmemA : A ∈ allSplits n := (mem_allSplits n A).mpr ⟨hA1, hA2⟩
  let s : ↥(allSplits n) := ⟨A, hmemA⟩
  refine ⟨e s, Or.inl ?_⟩
  have h : e.symm (e s) = s := Equiv.symm_apply_apply e s
  have hf_s : s.val ∈ edgeSplits (f s) := hf s
  simpa [s, h] using hf_s

/-- A universal tree set on `n ≥ 2` taxa has size `k ≥ 1`. -/
private theorem universal_ge_one (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (trees : Fin k → UnrootedBinaryTree (Fin n)) (h : IsUniversalTreeSet n k trees) :
    1 ≤ k := by
  by_contra hlt
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨A, hA1, hA2⟩ := exists_split_both_nonempty n hn
  obtain ⟨i, _⟩ := h A hA1 hA2
  exact Fin.elim0 i

/-- **Normalized incompatibility lies in `(0, 1]`.** On `n ≥ 2` taxa, for a split system `S`
whose members have both sides nonempty, the empty system included, the normalized
incompatibility of `S` lies in `(0, 1]`. Here a tree set has size `k ≥ 1`, as in the source.

Source: Hendriksen and Kapust, Bulletin of Mathematical Biology 83 (2021), 78, Sections 2
and 5 define the incompatibility `κ(N)` and `Norm(N) = κ(N)/U(|N|)`; the bound follows from
them, since `κ ≥ 1` (Section 2) and `κ ≤ U(n)`. -/
public theorem normalizedIncompatibility_pos_and_le_one :
    ∀ n : ℕ, ∀ S : Finset (Finset (Fin n)), 2 ≤ n →
      (∀ A ∈ S, A.Nonempty ∧ Aᶜ.Nonempty) →
      0 < normalizedIncompatibility n S ∧ normalizedIncompatibility n S ≤ 1 := by
  intro n S hn hS
  have hU_nonempty : {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
      IsUniversalTreeSet n k trees}.Nonempty := exists_universal_trees n hn
  have hU_mem : universalIncompatibility n ∈ {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
      IsUniversalTreeSet n k trees} := Nat.sInf_mem hU_nonempty
  obtain ⟨treesU, hUniv⟩ := hU_mem
  have hU_ge1 : 1 ≤ universalIncompatibility n := universal_ge_one n hn _ treesU hUniv
  have hU_in_S : universalIncompatibility n ∈ {k : ℕ | 1 ≤ k ∧
      ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
      ∀ A ∈ S, ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)} := by
    refine ⟨hU_ge1, treesU, ?_⟩
    intro A hA
    obtain ⟨hA1, hA2⟩ := hS A hA
    exact hUniv A hA1 hA2
  have hS_nonempty : {k : ℕ | 1 ≤ k ∧ ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
      ∀ A ∈ S, ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)}.Nonempty :=
    ⟨_, hU_in_S⟩
  have hS_mem : minTreesForSplitSystem n S ∈ {k : ℕ | 1 ≤ k ∧
      ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
      ∀ A ∈ S, ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)} :=
    Nat.sInf_mem hS_nonempty
  have hmin_ge1 : 1 ≤ minTreesForSplitSystem n S := hS_mem.1
  have hle : minTreesForSplitSystem n S ≤ universalIncompatibility n := Nat.sInf_le hU_in_S
  have hmin_pos_nat : 0 < minTreesForSplitSystem n S := by omega
  have hU_pos_nat : 0 < universalIncompatibility n := by omega
  have hmin_pos : (0 : ℝ) < (minTreesForSplitSystem n S : ℝ) := Nat.cast_pos.mpr hmin_pos_nat
  have hU_pos : (0 : ℝ) < (universalIncompatibility n : ℝ) := Nat.cast_pos.mpr hU_pos_nat
  have hdiv_pos : (0 : ℝ) < (minTreesForSplitSystem n S : ℝ) / (universalIncompatibility n : ℝ) :=
    div_pos hmin_pos hU_pos
  have hle_cast : (minTreesForSplitSystem n S : ℝ) ≤ (universalIncompatibility n : ℝ) :=
    Nat.cast_le.mpr hle
  have hdiv_le : (minTreesForSplitSystem n S : ℝ) / (universalIncompatibility n : ℝ) ≤ 1 :=
    (div_le_one hU_pos).mpr hle_cast
  unfold normalizedIncompatibility
  exact ⟨hdiv_pos, hdiv_le⟩

end WantedExt.Biology.UniversalTreeSetWanted
