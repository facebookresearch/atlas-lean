/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-12481-012`), CC BY 4.0.
# Refining partitions of `S_n` into `t`-cosets (Friedgut; OWR 18/2013)

E. Friedgut, open problem in Oberwolfach Report 18/2013 (Combinatorics and Probability): "A subset
`X` of `S_n` is called a `t`-coset if it is a coset of a stabilizer of `t` points. For example,
the set of all permutations that send 1 to itself and 3 to 7 is a 2-coset. Is it true that any
partition of `S_n` into `t`-cosets is a refinement of a partition into `(t − 1)`-cosets?"

A `t`-coset is the set of permutations taking `t` prescribed distinct points to `t` prescribed
distinct values; left cosets of pointwise stabilizers (`τ · Stab(i₁, …, i_t)`) and right cosets
(`Stab(j₁, …, j_t) · τ`) are exactly these sets.
-/
module

public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MathlibExt.Combinatorics.OWR12481Problem012Wanted

/-- `X ⊆ S_n` is a `t`-coset: `X = {σ | σ (i k) = j k for all k}` for injective
`i, j : Fin t → Fin n`. -/
def IsTCoset (n t : ℕ) (X : Set (Equiv.Perm (Fin n))) : Prop :=
  ∃ i j : Fin t → Fin n, Function.Injective i ∧ Function.Injective j ∧
    X = {σ | ∀ k, σ (i k) = j k}

/-- `P` is a partition of `S_n` into `t`-cosets: its blocks are `t`-cosets, pairwise disjoint,
and cover `S_n`. -/
def IsTCosetPartition (n t : ℕ) (P : Set (Set (Equiv.Perm (Fin n)))) : Prop :=
  (∀ X ∈ P, IsTCoset n t X) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ

/-- The partition `P` refines `Q`: every block of `P` lies in some block of `Q`. -/
def Refines {α : Type*} (P Q : Set (Set α)) : Prop :=
  ∀ X ∈ P, ∃ Y ∈ Q, X ⊆ Y

/-- Friedgut's question (OWR 18/2013), affirmative form: for `1 ≤ t ≤ n`, every partition of
`S_n` into `t`-cosets refines some partition of `S_n` into `(t − 1)`-cosets. -/
def conjecture : Prop :=
  ∀ n t : ℕ, 1 ≤ t → t ≤ n → ∀ P : Set (Set (Equiv.Perm (Fin n))),
    IsTCosetPartition n t P → ∃ Q, IsTCosetPartition n (t - 1) Q ∧ Refines P Q

private def twoCoset (i₀ i₁ j₀ j₁ : Fin 4) : Set (Equiv.Perm (Fin 4)) :=
  {σ | σ i₀ = j₀ ∧ σ i₁ = j₁}

private lemma twoCoset_isTCoset {i₀ i₁ j₀ j₁ : Fin 4} (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁) :
    IsTCoset 4 2 (twoCoset i₀ i₁ j₀ j₁) := by
  refine ⟨fun k => if k = 0 then i₀ else i₁, fun k => if k = 0 then j₀ else j₁, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · ext σ
    simp only [twoCoset, Set.mem_ofPred_eq, Fin.forall_fin_two]
    simp

private def counterexamplePartition : Set (Set (Equiv.Perm (Fin 4))) :=
  {X | (∃ j₀ j₁ : Fin 4, j₀ ≠ j₁ ∧ ¬ (j₀ = 2 ∧ j₁ = 3) ∧ ¬ (j₀ = 3 ∧ j₁ = 2) ∧
        X = twoCoset 0 1 j₀ j₁) ∨
      X = twoCoset 2 3 0 1 ∨ X = twoCoset 2 3 1 0}

private lemma mem_flipped_image_zero_one {σ : Equiv.Perm (Fin 4)}
    (h : (σ 2 = 0 ∧ σ 3 = 1) ∨ (σ 2 = 1 ∧ σ 3 = 0)) :
    (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) := by
  have h02 : σ 0 ≠ σ 2 := fun heq => absurd (σ.injective heq) (by decide)
  have h03 : σ 0 ≠ σ 3 := fun heq => absurd (σ.injective heq) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun heq => absurd (σ.injective heq) (by decide)
  have h13 : σ 1 ≠ σ 3 := fun heq => absurd (σ.injective heq) (by decide)
  have h01 : σ 0 ≠ σ 1 := fun heq => absurd (σ.injective heq) (by decide)
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
    (rw [h2] at h02 h12; rw [h3] at h03 h13; generalize σ 0 = a at h02 h03 h01 ⊢;
     generalize σ 1 = b at h12 h13 h01 ⊢; revert a b h02 h03 h12 h13 h01; decide)

private lemma mem_twoThree_image_two_three {σ : Equiv.Perm (Fin 4)}
    (h : (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2)) :
    (σ 2 = 0 ∧ σ 3 = 1) ∨ (σ 2 = 1 ∧ σ 3 = 0) := by
  have h02 : σ 0 ≠ σ 2 := fun heq => absurd (σ.injective heq) (by decide)
  have h03 : σ 0 ≠ σ 3 := fun heq => absurd (σ.injective heq) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun heq => absurd (σ.injective heq) (by decide)
  have h13 : σ 1 ≠ σ 3 := fun heq => absurd (σ.injective heq) (by decide)
  have h23 : σ 2 ≠ σ 3 := fun heq => absurd (σ.injective heq) (by decide)
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    (rw [h0] at h02 h03; rw [h1] at h12 h13; generalize σ 2 = a at h02 h12 h23 ⊢;
     generalize σ 3 = b at h03 h13 h23 ⊢; revert a b h02 h03 h12 h13 h23; decide)

private lemma counterexamplePartition_isTCosetPartition :
    IsTCosetPartition 4 2 counterexamplePartition := by
  refine ⟨?_, ?_, ?_⟩
  · rintro X (⟨j₀, j₁, hne, _, _, rfl⟩ | rfl | rfl)
    · exact twoCoset_isTCoset (by decide) hne
    · exact twoCoset_isTCoset (by decide) (by decide)
    · exact twoCoset_isTCoset (by decide) (by decide)
  · intro X hX Y hY hne
    rw [Function.onFun, id_eq, Set.disjoint_left]
    intro σ hσX hσY
    rcases hX with ⟨j₀, j₁, _, h23, h32, rfl⟩ | rfl | rfl <;>
      rcases hY with ⟨k₀, k₁, _, k23, k32, rfl⟩ | rfl | rfl
    · rcases hσX with ⟨h0, h1⟩
      rcases hσY with ⟨g0, g1⟩
      exact hne (by rw [← h0, ← h1, g0, g1])
    · have h := mem_flipped_image_zero_one (Or.inl hσY)
      rcases hσX with ⟨h0, h1⟩
      rw [h0, h1] at h
      exact h.elim h23 h32
    · have h := mem_flipped_image_zero_one (Or.inr hσY)
      rcases hσX with ⟨h0, h1⟩
      rw [h0, h1] at h
      exact h.elim h23 h32
    · have h := mem_flipped_image_zero_one (Or.inl hσX)
      rcases hσY with ⟨g0, g1⟩
      rw [g0, g1] at h
      exact h.elim k23 k32
    · exact hne rfl
    · exact absurd (hσX.1.symm.trans hσY.1) (by decide)
    · have h := mem_flipped_image_zero_one (Or.inr hσX)
      rcases hσY with ⟨g0, g1⟩
      rw [g0, g1] at h
      exact h.elim k23 k32
    · exact absurd (hσX.1.symm.trans hσY.1) (by decide)
    · exact hne rfl
  · ext σ
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases h : (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2)
    · rcases mem_twoThree_image_two_three h with h23 | h32
      · exact ⟨twoCoset 2 3 0 1, Or.inr (Or.inl rfl), h23⟩
      · exact ⟨twoCoset 2 3 1 0, Or.inr (Or.inr rfl), h32⟩
    · push Not at h
      refine ⟨twoCoset 0 1 (σ 0) (σ 1), Or.inl ⟨σ 0, σ 1, ?_, ?_, ?_, rfl⟩, rfl, rfl⟩
      · exact fun heq => absurd (σ.injective heq) (by decide)
      · exact fun h' => h.1 h'.1 h'.2
      · exact fun h' => h.2 h'.1 h'.2

private lemma isOneCoset_eq {Y : Set (Equiv.Perm (Fin 4))} (hY : IsTCoset 4 1 Y) :
    ∃ i j : Fin 4, Y = {σ | σ i = j} := by
  rcases hY with ⟨i, j, _, _, rfl⟩
  refine ⟨i 0, j 0, ?_⟩
  ext σ
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_one]

/-- Helper permutation `(0,1,2,3) ↦ (2,3,0,1)`. -/
private def perm2301 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3

/-- Helper permutation `(0,1,2,3) ↦ (3,2,0,1)`. -/
private def perm3201 : Equiv.Perm (Fin 4) :=
  perm2301 * Equiv.swap (0 : Fin 4) 1

/-- Helper permutation `(0,1,2,3) ↦ (2,1,0,3)`. -/
private def perm2103 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2

/-- Helper permutation `(0,1,2,3) ↦ (2,1,3,0)`. -/
private def perm2130 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3

/-- Helper permutation `(0,1,2,3) ↦ (0,2,1,3)`. -/
private def perm0213 : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) 2

/-- Helper permutation `(0,1,2,3) ↦ (0,2,3,1)`. -/
private def perm0231 : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3

/--
Claimed not to hold (unrefereed): refuted at n = 4, t = 2 (inside 1 <= t <= n), shown by
exhaustive enumeration.
Lean IsTCoset includes left and right stabilizer cosets, and t = 1 is trivially true (0-coset =
S_n), so the failure is at t = 2. This agrees with Friedgut 2016 (Tardos counterexample to the
weaker form). Single target, refuted. Gap: the OWR 2016 PDF did not open this pass (EMS landing
page only), so the textual quote rests on the earlier registry reading; the enumeration does not
depend on it. This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: E. Friedgut, Partitioning the symmetric group into cosets,
Oberwolfach Reports 13 (2016), Report 22/2016, p. 1217, https://doi.org/10.4171/owr/2016/22.
Moved from `OpenConjectures/Combinatorics/OWR12481Problem012`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro hconj
  obtain ⟨Q, ⟨hQ_coset, hQ_disj, _⟩, hRef⟩ :=
    hconj 4 2 (by omega) (by omega) counterexamplePartition
      counterexamplePartition_isTCosetPartition
  -- Block A: twoCoset 0 1 0 1
  have hA_mem : twoCoset 0 1 0 1 ∈ counterexamplePartition :=
    Or.inl ⟨0, 1, by decide, by decide, by decide, rfl⟩
  obtain ⟨YA, hYA_mem, hYA_sub⟩ := hRef _ hA_mem
  obtain ⟨iA, jA, rfl⟩ := isOneCoset_eq (hQ_coset _ hYA_mem)
  -- Block B: twoCoset 2 3 0 1
  have hB_mem : twoCoset 2 3 0 1 ∈ counterexamplePartition := Or.inr (Or.inl rfl)
  obtain ⟨YB, hYB_mem, hYB_sub⟩ := hRef _ hB_mem
  obtain ⟨iB, jB, rfl⟩ := isOneCoset_eq (hQ_coset _ hYB_mem)
  -- Block C: twoCoset 0 1 2 1
  have hC_mem : twoCoset 0 1 2 1 ∈ counterexamplePartition :=
    Or.inl ⟨2, 1, by decide, by decide, by decide, rfl⟩
  obtain ⟨YC, hYC_mem, hYC_sub⟩ := hRef _ hC_mem
  obtain ⟨iC, jC, rfl⟩ := isOneCoset_eq (hQ_coset _ hYC_mem)
  -- Block D: twoCoset 0 1 0 2
  have hD_mem : twoCoset 0 1 0 2 ∈ counterexamplePartition :=
    Or.inl ⟨0, 2, by decide, by decide, by decide, rfl⟩
  obtain ⟨YD, hYD_mem, hYD_sub⟩ := hRef _ hD_mem
  obtain ⟨iD, jD, rfl⟩ := isOneCoset_eq (hQ_coset _ hYD_mem)
  -- Pin down (iA, jA) from id and swap 2 3 ∈ twoCoset 0 1 0 1
  have hA1 : (Equiv.refl (Fin 4)) iA = jA := hYA_sub ⟨rfl, rfl⟩
  have hA2 : (Equiv.swap (2 : Fin 4) 3) iA = jA := hYA_sub ⟨by decide, by decide⟩
  have hA_cases : (iA = 0 ∧ jA = 0) ∨ (iA = 1 ∧ jA = 1) :=
    (by decide : ∀ i j : Fin 4, (Equiv.refl (Fin 4)) i = j →
      (Equiv.swap (2 : Fin 4) 3) i = j → (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) iA jA hA1 hA2
  -- Pin down (iB, jB) from perm2301 and perm3201 ∈ twoCoset 2 3 0 1
  have hB1 : perm2301 iB = jB := hYB_sub ⟨by decide, by decide⟩
  have hB2 : perm3201 iB = jB := hYB_sub ⟨by decide, by decide⟩
  have hB_cases : (iB = 2 ∧ jB = 0) ∨ (iB = 3 ∧ jB = 1) :=
    (by decide : ∀ i j : Fin 4, perm2301 i = j → perm3201 i = j →
      (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1)) iB jB hB1 hB2
  -- Pin down (iC, jC) from perm2103 and perm2130 ∈ twoCoset 0 1 2 1
  have hC1 : perm2103 iC = jC := hYC_sub ⟨by decide, by decide⟩
  have hC2 : perm2130 iC = jC := hYC_sub ⟨by decide, by decide⟩
  have hC_cases : (iC = 0 ∧ jC = 2) ∨ (iC = 1 ∧ jC = 1) :=
    (by decide : ∀ i j : Fin 4, perm2103 i = j → perm2130 i = j →
      (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1)) iC jC hC1 hC2
  -- Pin down (iD, jD) from perm0213 and perm0231 ∈ twoCoset 0 1 0 2
  have hD1 : perm0213 iD = jD := hYD_sub ⟨by decide, by decide⟩
  have hD2 : perm0231 iD = jD := hYD_sub ⟨by decide, by decide⟩
  have hD_cases : (iD = 0 ∧ jD = 0) ∨ (iD = 1 ∧ jD = 2) :=
    (by decide : ∀ i j : Fin 4, perm0213 i = j → perm0231 i = j →
      (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2)) iD jD hD1 hD2
  -- Helper: two 1-cosets in Q that differ on some perm must be disjoint
  have disj_of_mem {a b c d : Fin 4}
      (h1 : {σ : Equiv.Perm (Fin 4) | σ a = b} ∈ Q)
      (h2 : {σ : Equiv.Perm (Fin 4) | σ c = d} ∈ Q)
      (σ_diff : Equiv.Perm (Fin 4)) (hd1 : σ_diff a = b) (hd2 : σ_diff c ≠ d)
      (σ_both : Equiv.Perm (Fin 4)) (hb1 : σ_both a = b) (hb2 : σ_both c = d) : False := by
    have hne : ({σ : Equiv.Perm (Fin 4) | σ a = b} : Set _) ≠ {σ | σ c = d} := by
      intro heq
      have : σ_diff ∈ ({σ : Equiv.Perm (Fin 4) | σ c = d} : Set _) := heq ▸ hd1
      exact hd2 this
    exact Set.disjoint_left.mp (hQ_disj h1 h2 hne) hb1 hb2
  -- Eliminate all 4 × 2 × 2 cases cleanly!
  rcases hA_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hB_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- (0,0) and (2,0): use C ∈ {(0,2), (1,1)}
      rcases hC_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact disj_of_mem hYC_mem hYB_mem perm2130 (by decide) (by decide)
          perm2103 (by decide) (by decide)
      · exact disj_of_mem hYA_mem hYC_mem perm0213 (by decide) (by decide)
          (Equiv.refl _) rfl rfl
    · -- (0,0) and (3,1): overlap at Equiv.swap 1 3
      exact disj_of_mem hYA_mem hYB_mem (Equiv.refl _) rfl (by decide)
        (Equiv.swap (1 : Fin 4) 3) (by decide) (by decide)
  · rcases hB_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- (1,1) and (2,0): overlap at perm2103
      exact disj_of_mem hYA_mem hYB_mem (Equiv.refl _) rfl (by decide)
        perm2103 (by decide) (by decide)
    · -- (1,1) and (3,1): use D ∈ {(0,0), (1,2)}
      rcases hD_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact disj_of_mem hYD_mem hYA_mem perm0213 (by decide) (by decide)
          (Equiv.refl _) rfl rfl
      · exact disj_of_mem hYD_mem hYB_mem perm0213 (by decide) (by decide)
          perm0231 (by decide) (by decide)

end MathlibExt.Combinatorics.OWR12481Problem012Wanted
