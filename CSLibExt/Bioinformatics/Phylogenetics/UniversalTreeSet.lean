/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.SimpleGraph.KneserLovasz

/-! # Minimal size of a universal tree set

A *split* of a taxon set $X$ with $|X| = n$ is a bipartition $A \mid B$ into nonempty
parts, stored here by one side $A : \mathrm{Finset}\,(\mathrm{Fin}\, n)$ with both $A$ and $A^c$
nonempty. A phylogenetic $X$-tree *displays* a split when deleting some edge produces it; here a
tree is an unrooted binary phylogenetic tree (`UnrootedBinaryTree`) and it displays $A$ when
either side $A$ or $A^c$ is one of its edge splits (`edgeSplits`), so display does not
depend on which side of each edge `edgeSplits` stores. By the splits-equivalence theorem
(`splits_equivalence`: a family of splits is displayed by one binary tree exactly when
its members are pairwise `Compatible`), the minimum below is unchanged by restricting to
binary trees.

A *universal tree set* is a collection of $X$-trees that together display every split of
$X$, and the *universal incompatibility* $U(n)$ is the minimum size of such a collection
(`universalIncompatibility`). For $n = 2$ or $n \ge 4$, writing $n = 2m$ or $n = 2m + 1$,
$U(n) = \lceil \frac{1}{2} \binom{n}{m} \rceil$; for $n = 3$ every split is trivial and
the star tree displays all of them, so $U(3) = 1$ (the formula would give $2$). The
*normalized incompatibility* of a split system $S$ (`normalizedIncompatibility`), the
least number of trees displaying $S$ (at least one, following the source's convention
that a tree set has size $k \ge 1$) divided by $U(|X|)$, lies in $(0, 1]$ for split
systems whose members have both sides nonempty, the empty system included, and compares
split networks built on different numbers of taxa.

The proof combines:
1. A constructive symmetric chain decomposition (de Bruijn–Tengbergen–Kruyswijk 1951) of the
   Boolean lattice $\mathcal{P}(\mathrm{Fin}\, N)$ into $\binom{N}{\lfloor N/2 \rfloor}$
   symmetric chains;
2. Edge-connectivity of connected edge-transitive regular graphs via cut submodularity and
   minimum edge-cut atoms, combined with Tutte's theorem (`SimpleGraph.tutte`) to obtain a
   near-perfect matching in the odd graph $O_{m+1} = KG(2m+1, m)$ (Little–Grant–Holton 1975);
3. Pigeonhole lower bounds on the middle layer(s) and `splits_equivalence` upper bounds.

Sources: M. Hendriksen and N. Kapust, "On the comparison of incompatibility of split
systems across different numbers of taxa", Bulletin of Mathematical Biology 83 (2021), 78,
https://doi.org/10.1007/s11538-021-00911-6; numbering of arXiv:2004.00062, same in both,
https://doi.org/10.48550/arXiv.2004.00062: Theorem 2.1 (splits equivalence, quoted),
Theorems 3.1–3.2 and Corollary 3.1 (combinatorial tools), Theorem 4.1 (main theorem,
corrected for $n = 3$ by the remark after Lemma 3.2), Theorem 4.2 (Sperner, quoted) and
Section 5 (the normalized incompatibility $\mathrm{Norm}(N)$).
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

/-! ### Part 1: Symmetric chain decomposition of the Boolean lattice -/

/-- A symmetric chain in the Boolean lattice `Finset (Fin N)` of rank range `[r, N - r]`. -/
private def IsSymmChain (N : ℕ) (C : Finset (Finset (Fin N))) : Prop :=
  (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) ∧
  ∃ r : ℕ, 2 * r ≤ N ∧
    (∀ A ∈ C, r ≤ A.card ∧ A.card ≤ N - r) ∧
    (∀ j : ℕ, r ≤ j → j ≤ N - r → ∃ A ∈ C, A.card = j)

private lemma symmChain_unique_of_card {N : ℕ} {C : Finset (Finset (Fin N))}
    (hC : IsSymmChain N C) {A B : Finset (Fin N)}
    (hA : A ∈ C) (hB : B ∈ C) (hcard : A.card = B.card) : A = B := by
  rcases hC.1 A hA B hB with hsub | hsub
  · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm

private lemma symmChain_subset_of_card_le {N : ℕ} {C : Finset (Finset (Fin N))}
    (hC : IsSymmChain N C) {A B : Finset (Fin N)}
    (hA : A ∈ C) (hB : B ∈ C) (hle : A.card ≤ B.card) : A ⊆ B := by
  rcases hC.1 A hA B hB with hsub | hsub
  · exact hsub
  · have heq := Finset.eq_of_subset_of_card_le hsub hle
    exact heq.symm.subset

private def lift0 {N : ℕ} (A : Finset (Fin N)) : Finset (Fin (N + 1)) :=
  A.map Fin.castSuccEmb

private def lift1 {N : ℕ} (A : Finset (Fin N)) : Finset (Fin (N + 1)) :=
  insert (Fin.last N) (lift0 A)

private lemma last_notMem_lift0 {N : ℕ} (A : Finset (Fin N)) : Fin.last N ∉ lift0 A := by
  simp [lift0, Fin.castSucc_ne_last]

private lemma card_lift0 {N : ℕ} (A : Finset (Fin N)) : (lift0 A).card = A.card :=
  Finset.card_map _

private lemma card_lift1 {N : ℕ} (A : Finset (Fin N)) : (lift1 A).card = A.card + 1 := by
  rw [lift1, Finset.card_insert_of_notMem (last_notMem_lift0 A), card_lift0]

private lemma lift0_injective (N : ℕ) : Function.Injective (@lift0 N) :=
  Finset.map_injective Fin.castSuccEmb

private lemma lift1_injective (N : ℕ) : Function.Injective (@lift1 N) := by
  intro A B h
  have h0 : (lift1 A).erase (Fin.last N) = (lift1 B).erase (Fin.last N) :=
    congrArg (fun S => S.erase (Fin.last N)) h
  simp only [lift1, Finset.erase_insert (last_notMem_lift0 _)] at h0
  exact lift0_injective N h0

private lemma lift0_ne_lift1 {N : ℕ} (A B : Finset (Fin N)) : lift0 A ≠ lift1 B := by
  intro h
  have hmem : Fin.last N ∈ lift0 A := by rw [h]; exact Finset.mem_insert_self _ _
  exact last_notMem_lift0 A hmem

private lemma lift0_subset_lift0 {N : ℕ} {A B : Finset (Fin N)} (h : A ⊆ B) :
    lift0 A ⊆ lift0 B :=
  Finset.map_subset_map.mpr h

private lemma lift1_subset_lift1 {N : ℕ} {A B : Finset (Fin N)} (h : A ⊆ B) :
    lift1 A ⊆ lift1 B :=
  Finset.insert_subset_insert _ (lift0_subset_lift0 h)

private lemma lift0_subset_lift1 {N : ℕ} {A B : Finset (Fin N)} (h : A ⊆ B) :
    lift0 A ⊆ lift1 B :=
  (lift0_subset_lift0 h).trans (Finset.subset_insert _ _)

private lemma exists_lift0_or_lift1 {N : ℕ} (S : Finset (Fin (N + 1))) :
    ∃ A : Finset (Fin N), S = lift0 A ∨ S = lift1 A := by
  let A : Finset (Fin N) := Finset.univ.filter (fun i => i.castSucc ∈ S)
  refine ⟨A, ?_⟩
  by_cases hlast : Fin.last N ∈ S
  · right
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [lift1, hlast]
    · simp [lift1, lift0, A, Fin.castSucc_ne_last]
  · left
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [lift0, hlast, Fin.castSucc_ne_last]
    · simp [lift0, A]

/-- Existence of a symmetric chain decomposition of `Finset (Fin N)`. -/
private lemma exists_symmChainDecomp (N : ℕ) :
    ∃ P : Finset (Finset (Finset (Fin N))),
      (∀ C ∈ P, IsSymmChain N C) ∧
      (∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D) ∧
      (∀ A : Finset (Fin N), ∃ C ∈ P, A ∈ C) := by
  induction N with
  | zero =>
    refine ⟨{{∅}}, ?_, ?_, ?_⟩
    · intro C hC
      rw [Finset.mem_singleton] at hC
      subst hC
      refine ⟨fun A hA B hB => by simp_all, 0, by omega, ?_, ?_⟩
      · intro A hA; simp_all
      · intro j hj1 hj2; exact ⟨∅, Finset.mem_singleton_self _, by simp; omega⟩
    · intro C hC D hD hne
      rw [Finset.mem_singleton] at hC hD
      exact (hne (hC.trans hD.symm)).elim
    · intro A
      refine ⟨{∅}, Finset.mem_singleton_self _, ?_⟩
      rw [Finset.mem_singleton]
      exact Finset.eq_empty_of_isEmpty A
  | succ N ih =>
    obtain ⟨P, hP_symm, hP_disj, hP_cov⟩ := ih
    classical
    -- For each chain `C ∈ P`, pick its unique maximum-cardinality element `top C`.
    have htop_ex : ∀ C : Finset (Finset (Fin N)),
        C ∈ P → ∃ A ∈ C, ∀ B ∈ C, B.card ≤ A.card := by
      intro C hC
      obtain ⟨r, hr, hbounds, hhit⟩ := (hP_symm C hC).2
      obtain ⟨A, hA, hAcard⟩ := hhit (N - r) (by omega) le_rfl
      exact ⟨A, hA, fun B hB => by rw [hAcard]; exact (hbounds B hB).2⟩
    let c1 (C : Finset (Finset (Fin N))) : Finset (Finset (Fin (N + 1))) :=
      if h : C ∈ P then
        let Amax := Classical.choose (htop_ex C h)
        insert (lift1 Amax) (C.image lift0)
      else ∅
    let c2 (C : Finset (Finset (Fin N))) : Finset (Finset (Fin (N + 1))) :=
      if h : C ∈ P then
        let Amax := Classical.choose (htop_ex C h)
        (C.erase Amax).image lift1
      else ∅
    let P1 := P.image c1
    let P2 := (P.filter (fun C => (c2 C).Nonempty)).image c2
    have hc1_nonempty : ∀ C ∈ P, (c1 C).Nonempty := by
      intro C hC
      simp only [c1, hC, dite_true]
      exact Finset.insert_nonempty _ _
    have hc1_sub_union : ∀ C ∈ P, ∀ S ∈ c1 C,
        ∃ A ∈ C, S = lift0 A ∨ S = lift1 A := by
      intro C hC S hS
      simp only [c1, hC, dite_true, Finset.mem_insert, Finset.mem_image] at hS
      rcases hS with rfl | ⟨A, hA, rfl⟩
      · exact ⟨Classical.choose (htop_ex C hC), (Classical.choose_spec (htop_ex C hC)).1,
          Or.inr rfl⟩
      · exact ⟨A, hA, Or.inl rfl⟩
    have hc2_sub_union : ∀ C (hC : C ∈ P), ∀ S ∈ c2 C,
        ∃ A ∈ C, A ≠ Classical.choose (htop_ex C hC) ∧ S = lift1 A := by
      intro C hC S hS
      simp only [c2, hC, dite_true, Finset.mem_image, Finset.mem_erase] at hS
      obtain ⟨A, ⟨hne, hA⟩, rfl⟩ := hS
      exact ⟨A, hA, hne, rfl⟩
    have hc1_symm : ∀ C ∈ P, IsSymmChain (N + 1) (c1 C) := by
      intro C hC
      obtain ⟨hchain, r, hr, hbounds, hhit⟩ := hP_symm C hC
      set Amax := Classical.choose (htop_ex C hC)
      have hAmax_mem : Amax ∈ C := (Classical.choose_spec (htop_ex C hC)).1
      have hAmax_max : ∀ B ∈ C, B.card ≤ Amax.card := (Classical.choose_spec (htop_ex C hC)).2
      have hAmax_card : Amax.card = N - r := by
        obtain ⟨B, hB, hBcard⟩ := hhit (N - r) (by omega) le_rfl
        exact le_antisymm (hbounds Amax hAmax_mem).2 (hBcard ▸ hAmax_max B hB)
      refine ⟨?_, r, by omega, ?_, ?_⟩
      · intro S hS T hT
        simp only [c1, hC, dite_true, Finset.mem_insert, Finset.mem_image] at hS hT
        rcases hS with rfl | ⟨A, hA, rfl⟩
        · rcases hT with rfl | ⟨B, hB, rfl⟩
          · exact Or.inl subset_rfl
          · exact Or.inr (lift0_subset_lift1
              (symmChain_subset_of_card_le (hP_symm C hC) hB hAmax_mem (hAmax_max B hB)))
        · rcases hT with rfl | ⟨B, hB, rfl⟩
          · exact Or.inl (lift0_subset_lift1
              (symmChain_subset_of_card_le (hP_symm C hC) hA hAmax_mem (hAmax_max A hA)))
          · rcases hchain A hA B hB with hsub | hsub
            · exact Or.inl (lift0_subset_lift0 hsub)
            · exact Or.inr (lift0_subset_lift0 hsub)
      · intro S hS
        simp only [c1, hC, dite_true, Finset.mem_insert, Finset.mem_image] at hS
        rcases hS with rfl | ⟨A, hA, rfl⟩
        · rw [card_lift1, hAmax_card]; omega
        · rw [card_lift0]; have := hbounds A hA; omega
      · intro j hj1 hj2
        by_cases hjmax : j = N + 1 - r
        · refine ⟨lift1 Amax, ?_, ?_⟩
          · simp only [c1, hC, dite_true]; exact Finset.mem_insert_self _ _
          · rw [card_lift1, hAmax_card]; omega
        · obtain ⟨A, hA, hAcard⟩ := hhit j hj1 (by omega)
          refine ⟨lift0 A, ?_, by rw [card_lift0, hAcard]⟩
          simp only [c1, hC, dite_true]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA)
    have hc2_symm : ∀ C ∈ P, (c2 C).Nonempty → IsSymmChain (N + 1) (c2 C) := by
      intro C hC hne
      obtain ⟨hchain, r, hr, hbounds, hhit⟩ := hP_symm C hC
      set Amax := Classical.choose (htop_ex C hC)
      have hAmax_mem : Amax ∈ C := (Classical.choose_spec (htop_ex C hC)).1
      have hAmax_max : ∀ B ∈ C, B.card ≤ Amax.card := (Classical.choose_spec (htop_ex C hC)).2
      have hAmax_card : Amax.card = N - r := by
        obtain ⟨B, hB, hBcard⟩ := hhit (N - r) (by omega) le_rfl
        exact le_antisymm (hbounds Amax hAmax_mem).2 (hBcard ▸ hAmax_max B hB)
      obtain ⟨S0, hS0⟩ := hne
      obtain ⟨A0, hA0_mem, hA0_ne, _⟩ := hc2_sub_union C hC S0 hS0
      have hA0_lt : A0.card < N - r := by
        have hle := (hbounds A0 hA0_mem).2
        by_contra hge
        have heq : A0.card = Amax.card := by omega
        exact hA0_ne (symmChain_unique_of_card (hP_symm C hC) hA0_mem hAmax_mem heq)
      have hr2 : 2 * (r + 1) ≤ N + 1 := by
        have := (hbounds A0 hA0_mem).1; omega
      refine ⟨?_, r + 1, hr2, ?_, ?_⟩
      · intro S hS T hT
        obtain ⟨A, hA, _, rfl⟩ := hc2_sub_union C hC S hS
        obtain ⟨B, hB, _, rfl⟩ := hc2_sub_union C hC T hT
        rcases hchain A hA B hB with hsub | hsub
        · exact Or.inl (lift1_subset_lift1 hsub)
        · exact Or.inr (lift1_subset_lift1 hsub)
      · intro S hS
        obtain ⟨A, hA, hAne, rfl⟩ := hc2_sub_union C hC S hS
        rw [card_lift1]
        have hle := hbounds A hA
        have hlt : A.card < N - r := by
          by_contra hge
          have hcard_eq : A.card = Amax.card := by rw [hAmax_card]; omega
          exact hAne (symmChain_unique_of_card (hP_symm C hC) hA hAmax_mem hcard_eq)
        omega
      · intro j hj1 hj2
        obtain ⟨A, hA, hAcard⟩ := hhit (j - 1) (by omega) (by omega)
        have hAne : A ≠ Amax := by
          intro heq; rw [heq, hAmax_card] at hAcard; omega
        refine ⟨lift1 A, ?_, by rw [card_lift1]; omega⟩
        simp only [c2, hC, dite_true]
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hAne, hA⟩)
    -- Disjointness between any two chains in `P1 ∪ P2`
    have hdisj_c1_c2 : ∀ C ∈ P, ∀ D ∈ P, Disjoint (c1 C) (c2 D) := by
      intro C hC D hD
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨A, hA, hSA⟩ := hc1_sub_union C hC S hS1
      obtain ⟨B, hB, hBne, hSB⟩ := hc2_sub_union D hD S hS2
      rcases hSA with rfl | rfl
      · exact lift0_ne_lift1 A B hSB
      · have hAB : A = B := lift1_injective N hSB
        subst hAB
        have hCD : C = D := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj C hC D hD hne) hA hB
        subst hCD
        simp only [c1, hC, dite_true, Finset.mem_insert, Finset.mem_image] at hS1
        rcases hS1 with hEq | ⟨E, _, hE⟩
        · exact hBne (lift1_injective N hEq)
        · exact lift0_ne_lift1 E A hE
    have hdisj_c1_c1 : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint (c1 C) (c1 D) := by
      intro C hC D hD hne
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨A, hA, hSA⟩ := hc1_sub_union C hC S hS1
      obtain ⟨B, hB, hSB⟩ := hc1_sub_union D hD S hS2
      have hAB : A = B := by
        rcases hSA with rfl | rfl <;> rcases hSB with hEq | hEq
        · exact lift0_injective N hEq
        · exact (lift0_ne_lift1 A B hEq).elim
        · exact (lift0_ne_lift1 B A hEq.symm).elim
        · exact lift1_injective N hEq
      subst hAB
      exact Finset.disjoint_left.mp (hP_disj C hC D hD hne) hA hB
    have hdisj_c2_c2 : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint (c2 C) (c2 D) := by
      intro C hC D hD hne
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨A, hA, _, hSA⟩ := hc2_sub_union C hC S hS1
      obtain ⟨B, hB, _, hSB⟩ := hc2_sub_union D hD S hS2
      have hAB : A = B := lift1_injective N (hSA.symm.trans hSB)
      subst hAB
      exact Finset.disjoint_left.mp (hP_disj C hC D hD hne) hA hB
    refine ⟨P1 ∪ P2, ?_, ?_, ?_⟩
    · intro X hX
      rw [Finset.mem_union] at hX
      rcases hX with hX1 | hX2
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX1
        exact hc1_symm C hC
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX2
        rw [Finset.mem_filter] at hC
        exact hc2_symm C hC.1 hC.2
    · intro X hX Y hY hne
      rw [Finset.mem_union] at hX hY
      rcases hX with hX1 | hX2 <;> rcases hY with hY1 | hY2
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX1
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hY1
        exact hdisj_c1_c1 C hC D hD (fun h => hne (by rw [h]))
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX1
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hY2
        exact hdisj_c1_c2 C hC D (Finset.mem_filter.mp hD).1
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX2
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hY1
        exact (hdisj_c1_c2 D hD C (Finset.mem_filter.mp hC).1).symm
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX2
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hY2
        exact hdisj_c2_c2 C (Finset.mem_filter.mp hC).1 D (Finset.mem_filter.mp hD).1
          (fun h => hne (by rw [h]))
    · intro S
      obtain ⟨A, hS⟩ := exists_lift0_or_lift1 S
      obtain ⟨C, hC, hA⟩ := hP_cov A
      rcases hS with rfl | rfl
      · refine ⟨c1 C, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hC), ?_⟩
        simp only [c1, hC, dite_true]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA)
      · by_cases htop : A = Classical.choose (htop_ex C hC)
        · refine ⟨c1 C, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hC), ?_⟩
          simp only [c1, hC, dite_true, htop]
          exact Finset.mem_insert_self _ _
        · have hmem2 : lift1 A ∈ c2 C := by
            simp only [c2, hC, dite_true]
            exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨htop, hA⟩)
          refine ⟨c2 C, Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, ⟨_, hmem2⟩⟩)), hmem2⟩

/-- Every symmetric chain decomposition of `Finset (Fin N)` has cardinality `N.choose (N / 2)`. -/
private lemma card_symmChainDecomp {N : ℕ} {P : Finset (Finset (Finset (Fin N)))}
    (hP_symm : ∀ C ∈ P, IsSymmChain N C)
    (hP_disj : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D)
    (hP_cov : ∀ A : Finset (Fin N), ∃ C ∈ P, A ∈ C) :
    P.card = N.choose (N / 2) := by
  classical
  let mid : Finset (Finset (Fin N)) := Finset.univ.powersetCard (N / 2)
  have hmid_card : mid.card = N.choose (N / 2) := by
    simp [mid, Finset.card_powersetCard, Finset.card_univ]
  rw [← hmid_card]
  have hex : ∀ C ∈ P, ∃ A ∈ C, A.card = N / 2 := by
    intro C hC
    obtain ⟨r, hr, _, hhit⟩ := (hP_symm C hC).2
    exact hhit (N / 2) (by omega) (by omega)
  refine Finset.card_bij (fun C hC => Classical.choose (hex C hC)) ?_ ?_ ?_
  · intro C hC
    have hspec := Classical.choose_spec (hex C hC)
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hspec.2⟩
  · intro C hC D hD heq
    by_contra hne
    have h1 := (Classical.choose_spec (hex C hC)).1
    have h2 := (Classical.choose_spec (hex D hD)).1
    rw [heq] at h1
    exact Finset.disjoint_left.mp (hP_disj C hC D hD hne) h1 h2
  · intro A hA
    have hAcard : A.card = N / 2 := (Finset.mem_powersetCard.mp hA).2
    obtain ⟨C, hC, hAC⟩ := hP_cov A
    refine ⟨C, hC, ?_⟩
    have hspec := Classical.choose_spec (hex C hC)
    exact symmChain_unique_of_card (hP_symm C hC) hspec.1 hAC (hspec.2.trans hAcard.symm)

/-! ### Part 2: Edge-connectivity and near-perfect matchings in the odd graph -/

section Matching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of directed edges of `G` leaving `A` (i.e. `(u, v)` with `u ∈ A`, `v ∉ A`, `G.Adj u
v`). -/
private def cutCard (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  ∑ u ∈ A, ((G.neighborFinset u).filter (fun v => v ∉ A)).card

private lemma cutCard_compl (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutCard G Aᶜ = cutCard G A := by
  classical
  have h1 : ∀ S : Finset V, cutCard G S =
      ((Finset.univ : Finset (V × V)).filter
        (fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card := by
    intro S
    rw [cutCard, ← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx
      simp [hx.1, hx.2.2, hx.2.1]
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      cases h; rfl
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨⟨u, v⟩, ?_, rfl⟩
      simp [hp.1, hp.2.1, hp.2.2]
  rw [h1 Aᶜ, h1 A]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp ⊢
    exact ⟨not_not.mp hp.2.1, hp.1, hp.2.2.symm⟩
  · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
    cases h; rfl
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(v, u), ?_, rfl⟩
    simp [hp.1, hp.2.1, hp.2.2.symm]

/-- Submodularity of the cut function `cutCard`. -/
private lemma cutCard_submodular (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cutCard G (A ∩ B) + cutCard G (A ∪ B) ≤ cutCard G A + cutCard G B := by
  classical
  have hpair : ∀ S : Finset V, cutCard G S =
      ∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then 1 else 0 := by
    intro S
    rw [cutCard]
    have h0 : ∀ u : V, ((G.neighborFinset u).filter (fun v => v ∉ S)).card =
        ∑ v : V, if v ∉ S ∧ G.Adj u v then 1 else 0 := by
      intro u
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1
      ext v
      simp [and_comm]
    simp_rw [h0]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ u : V, (∑ v : V, if u ∈ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0) =
        if u ∈ S then ∑ v : V, if v ∉ S ∧ G.Adj u v then 1 else 0 else 0 := by
      intro u
      by_cases hu : u ∈ S <;> simp [hu]
    simp_rw [hsplit, ← Finset.sum_filter]
    congr 1
    ext u
    simp
  simp_rw [hpair, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.1 ∈ B <;>
    by_cases h3 : p.2 ∈ A <;> by_cases h4 : p.2 ∈ B <;>
    by_cases hadj : G.Adj p.1 p.2 <;> simp [h1, h2, h3, h4, hadj]

private lemma cutCard_map_aut (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G) (A : Finset V) :
    cutCard G (A.map φ.toEquiv.toEmbedding) = cutCard G A := by
  classical
  unfold cutCard
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.card_bij (fun v _ => φ.symm v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_map,
      Equiv.coe_toEmbedding] at hv ⊢
    refine ⟨?_, ?_⟩
    · have := φ.symm.map_rel_iff.mpr hv.1
      simpa using this
    · intro hmem
      exact hv.2 ⟨φ.symm v, hmem, by simp⟩
  · intro v1 _ v2 _ h
    exact φ.symm.injective h
  · intro v hv
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
    refine ⟨φ v, ?_, by simp⟩
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨φ.map_rel_iff.mpr hv.1, ?_⟩
    rintro ⟨w, hw, hEq⟩
    exact hv.2 (φ.injective hEq ▸ hw)

/-- Every connected edge-transitive `d`-regular finite graph has cut size at least `d` on every
nonempty proper vertex subset (Mader / Watkins atom argument). -/
private lemma cutCard_ge_of_edgeTransitive (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hreg : G.IsRegularOfDegree d) (hconn : G.Connected)
    (hetrans : ∀ u1 v1 u2 v2 : V, G.Adj u1 v1 → G.Adj u2 v2 →
      ∃ φ : G ≃g G, (φ u1 = u2 ∧ φ v1 = v2) ∨ (φ u1 = v2 ∧ φ v1 = u2))
    (A : Finset V) (hA_ne : A.Nonempty) (hA_lt : A.card < Fintype.card V) :
    d ≤ cutCard G A := by
  classical
  by_contra hlt
  push Not at hlt
  -- Consider all nonempty proper subsets with `cutCard G S < d`
  let bad : Finset (Finset V) :=
    Finset.univ.filter (fun S => S.Nonempty ∧ S.card < Fintype.card V ∧ cutCard G S < d)
  have hbad_ne : bad.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_ne, hA_lt, hlt⟩⟩
  -- Pick minimum cut size `cMin`, and among those, minimum cardinality `B`
  let cMin : ℕ := bad.inf' hbad_ne (cutCard G)
  let minCut : Finset (Finset V) := bad.filter (fun S => cutCard G S = cMin)
  have hminCut_ne : minCut.Nonempty := by
    obtain ⟨S, hS, hSc⟩ := Finset.exists_mem_eq_inf' hbad_ne (cutCard G)
    exact ⟨S, Finset.mem_filter.mpr ⟨hS, hSc.symm⟩⟩
  obtain ⟨B, hB_mem, hB_min⟩ := Finset.exists_min_image minCut Finset.card hminCut_ne
  have hB_bad : B ∈ bad := (Finset.mem_filter.mp hB_mem).1
  have hB_cut : cutCard G B = cMin := (Finset.mem_filter.mp hB_mem).2
  have hB_ne : B.Nonempty := (Finset.mem_filter.mp hB_bad).2.1
  have hB_lt : B.card < Fintype.card V := (Finset.mem_filter.mp hB_bad).2.2.1
  have hB_cut_lt : cutCard G B < d := (Finset.mem_filter.mp hB_bad).2.2.2
  -- Note `cMin ≤ cutCard G S` for all nonempty proper `S`
  have hcMin_le : ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V → cMin ≤ cutCard G S := by
    intro S hSne hSlt
    by_cases hS : cutCard G S < d
    · exact Finset.inf'_le (cutCard G)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hSlt, hS⟩)
    · omega
  -- `Bᶜ` is also a minimum cut, so `B.card ≤ Bᶜ.card`, hence `2 * B.card ≤ Fintype.card V`
  have hBc_in : Bᶜ ∈ minCut := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · rw [Finset.nonempty_iff_ne_empty]
      intro h; have := congrArg Finset.card h
      rw [Finset.card_compl, Finset.card_empty] at this; omega
    · rw [Finset.card_compl]; have := Finset.card_pos.mpr hB_ne; omega
    · rw [cutCard_compl]; exact hB_cut_lt
    · rw [cutCard_compl]; exact hB_cut
  have hB_half : 2 * B.card ≤ Fintype.card V := by
    have hle := hB_min Bᶜ hBc_in
    rw [Finset.card_compl] at hle
    omega
  -- Key atom property: for any `φ : G ≃g G`, either `φ(B) = B` or `Disjoint B (φ(B))`
  have hatom : ∀ φ : G ≃g G,
      B.map φ.toEquiv.toEmbedding = B ∨ Disjoint B (B.map φ.toEquiv.toEmbedding) := by
    intro φ
    set B' := B.map φ.toEquiv.toEmbedding
    have hB'_card : B'.card = B.card := Finset.card_map _
    have hB'_cut : cutCard G B' = cMin := by rw [cutCard_map_aut, hB_cut]
    by_cases hdisj : Disjoint B B'
    · exact Or.inr hdisj
    · left
      rw [Finset.not_disjoint_iff] at hdisj
      have hInt_ne : (B ∩ B').Nonempty := by
        obtain ⟨x, hx1, hx2⟩ := hdisj
        exact ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
      by_contra hne
      have hInt_lt : (B ∩ B').card < B.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
        intro heq
        have hsub : B ⊆ B' := heq ▸ Finset.inter_subset_right
        exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hB'_card)).symm
      have hUnion_lt : (B ∪ B').card < Fintype.card V := by
        have h1 := Finset.card_union_add_card_inter B B'
        have h2 := Finset.card_pos.mpr hInt_ne
        omega
      have hUnion_ne : (B ∪ B').Nonempty := hB_ne.mono Finset.subset_union_left
      have hUnion_cut : cMin ≤ cutCard G (B ∪ B') := hcMin_le _ hUnion_ne hUnion_lt
      have hInt_cut : cMin ≤ cutCard G (B ∩ B') :=
        hcMin_le _ hInt_ne (lt_trans hInt_lt hB_lt)
      have hsubm := cutCard_submodular G B B'
      have hInt_eq : cutCard G (B ∩ B') = cMin := by omega
      have hInt_in : B ∩ B' ∈ minCut :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInt_ne,
          lt_trans hInt_lt hB_lt, by omega⟩, hInt_eq⟩
      have := hB_min (B ∩ B') hInt_in
      omega
  -- There exists an edge leaving `B` (by connectedness)
  have hex_out : ∃ u ∈ B, ∃ v ∉ B, G.Adj u v := by
    obtain ⟨u0, hu0⟩ := hB_ne
    have hBc_ne : Bᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; have := congrArg Finset.card h
      rw [Finset.card_compl, Finset.card_empty] at this; omega
    obtain ⟨v0, hv0⟩ := hBc_ne
    obtain ⟨p⟩ := hconn u0 v0
    have hwalk : ∀ {a b : V} (w : G.Walk a b), a ∈ B → b ∉ B → ∃ u ∈ B, ∃ v ∉ B, G.Adj u v := by
      intro a b w
      induction w with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons x y z hxy w ih =>
        intro hx hz
        by_cases hy : y ∈ B
        · exact ih hy hz
        · exact ⟨x, hx, y, hy, hxy⟩
    exact hwalk p hu0 (Finset.mem_compl.mp hv0)
  -- There exists an edge inside `B` (since `cutCard G B < d` and every `u ∈ B` has degree `d`)
  have hex_in : ∃ x ∈ B, ∃ y ∈ B, G.Adj x y := by
    obtain ⟨x, hx⟩ := hB_ne
    have hdeg : (G.neighborFinset x).card = d := hreg x
    have hout_le : ((G.neighborFinset x).filter (fun v => v ∉ B)).card ≤ cutCard G B :=
      Finset.single_le_sum (f := fun u => ((G.neighborFinset u).filter (fun v => v ∉ B)).card)
        (fun _ _ => Nat.zero_le _) hx
    have hpart : ((G.neighborFinset x).filter (fun v => v ∈ B)).card +
        ((G.neighborFinset x).filter (fun v => v ∉ B)).card = (G.neighborFinset x).card :=
      Finset.card_filter_add_card_filter_not (fun v => v ∈ B)
    have hin_pos : 0 < ((G.neighborFinset x).filter (fun v => v ∈ B)).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hin_pos
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
    exact ⟨x, hx, y, hy.2, hy.1⟩
  -- Edge-transitivity maps the internal edge `{x, y}` to the boundary edge `{u, v}`, contradiction!
  obtain ⟨u, hu, v, hv, huv⟩ := hex_out
  obtain ⟨x, hx, y, hy, hxy⟩ := hex_in
  obtain ⟨φ, hφ⟩ := hetrans x y u v hxy huv
  have hmem_map : u ∈ B.map φ.toEquiv.toEmbedding ∧ v ∈ B.map φ.toEquiv.toEmbedding := by
    rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Finset.mem_map.mpr ⟨x, hx, h1⟩, Finset.mem_map.mpr ⟨y, hy, h2⟩⟩
    · exact ⟨Finset.mem_map.mpr ⟨y, hy, h2⟩, Finset.mem_map.mpr ⟨x, hx, h1⟩⟩
  rcases hatom φ with heq | hdisj
  · rw [heq] at hmem_map
    exact hv hmem_map.2
  · exact Finset.disjoint_left.mp hdisj hu hmem_map.1

/-- From `d`-edge-connectivity (`d ≥ 1`) of a `d`-regular connected graph `G`, for any nonempty
`U ⊆ V`, the number of connected components of `G - U` is at most `U.ncard`. -/
private lemma oddComponents_le_of_edgeConnected (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    (hcut : ∀ A : Finset V, A.Nonempty → A.card < Fintype.card V → d ≤ cutCard G A)
    (U : Set V) (hU_ne : U.Nonempty) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts U).coe
  let Ufin : Finset V := U.toFinset
  have hU_card : U.ncard = Ufin.card := Set.ncard_eq_toFinset_card' U
  rw [hU_card]
  -- Embed each odd component `c` into its vertex finset `compVerts c ⊆ V \ Ufin`
  let compVerts (c : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter (fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts U).verts,
      H.connectedComponentMk ⟨v, hv⟩ = c)
  have hcomp_ne : ∀ c : H.ConnectedComponent, (compVerts c).Nonempty := by
    intro c
    obtain ⟨⟨v, hv⟩, rfl⟩ := c.exists_rep
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩
  have hcomp_disj_U : ∀ c : H.ConnectedComponent, Disjoint (compVerts c) Ufin := by
    intro c
    rw [Finset.disjoint_left]
    intro v hv hU
    obtain ⟨hmem, _⟩ := (Finset.mem_filter.mp hv).2
    simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
      Set.mem_sdiff, Set.mem_univ, true_and] at hmem
    exact hmem (Set.mem_toFinset.mp hU)
  have hcomp_lt : ∀ c : H.ConnectedComponent, (compVerts c).card < Fintype.card V := by
    intro c
    obtain ⟨u0, hu0⟩ := hU_ne
    have hnot : u0 ∉ compVerts c := fun h =>
      Finset.disjoint_left.mp (hcomp_disj_U c) h (Set.mem_toFinset.mpr hu0)
    have hsub : compVerts c ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hnot (h ▸ Finset.mem_univ _)⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hsub
  have hcomp_disj : ∀ c1 c2 : H.ConnectedComponent, c1 ≠ c2 →
      Disjoint (compVerts c1) (compVerts c2) := by
    intro c1 c2 hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨hv1, hc1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨hv2, hc2⟩ := (Finset.mem_filter.mp h2).2
    exact hne (hc1.symm.trans hc2)
  -- Every edge leaving `compVerts c` must land in `Ufin`
  have hcomp_to_U : ∀ c : H.ConnectedComponent, ∀ x ∈ compVerts c, ∀ y,
      G.Adj x y → y ∉ compVerts c → y ∈ Ufin := by
    intro c x hx y hxy hy
    by_contra hyU
    obtain ⟨hxV, hxc⟩ := (Finset.mem_filter.mp hx).2
    have hyV : y ∈ ((⊤ : G.Subgraph).deleteVerts U).verts := by
      simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
        Set.mem_sdiff, Set.mem_univ, true_and]
      exact fun h => hyU (Set.mem_toFinset.mpr h)
    have hadjH : H.Adj ⟨x, hxV⟩ ⟨y, hyV⟩ := by
      have hx' : x ∉ U := by simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hxV
      have hy' : y ∉ U := by simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hyV
      exact SimpleGraph.Subgraph.deleteVerts_adj.mpr
        ⟨Set.mem_univ _, hx', Set.mem_univ _, hy', hxy⟩
    have heq : H.connectedComponentMk ⟨y, hyV⟩ = c :=
      (SimpleGraph.ConnectedComponent.eq.mpr hadjH.symm.reachable).trans hxc
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyV, heq⟩)
  -- Count directed edges from `⋃ c ∈ oddC, compVerts c` to `Ufin`
  let oddC : Finset H.ConnectedComponent := H.oddComponents.toFinset
  have hodd_card : H.oddComponents.ncard = oddC.card := Set.ncard_eq_toFinset_card' _
  rw [hodd_card]
  have hsum_ge : oddC.card * d ≤ ∑ c ∈ oddC, cutCard G (compVerts c) := by
    calc oddC.card * d = ∑ _c ∈ oddC, d := by simp
      _ ≤ ∑ c ∈ oddC, cutCard G (compVerts c) :=
        Finset.sum_le_sum fun c _ => hcut _ (hcomp_ne c) (hcomp_lt c)
  -- Each `cutCard G (compVerts c)` counts edges from `compVerts c` to `Ufin`
  have hcut_eq : ∀ c : H.ConnectedComponent, cutCard G (compVerts c) =
      ∑ x ∈ compVerts c, ((G.neighborFinset x).filter (fun y => y ∈ Ufin)).card := by
    intro c
    unfold cutCard
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1
    ext y
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hxy, hy⟩ => ⟨hxy, hcomp_to_U c x hx y hxy hy⟩,
      fun ⟨hxy, hyU⟩ => ⟨hxy, fun hy => Finset.disjoint_left.mp (hcomp_disj_U c) hy hyU⟩⟩
  have hsum_le : ∑ c ∈ oddC, cutCard G (compVerts c) ≤ Ufin.card * d := by
    simp_rw [hcut_eq]
    rw [← Finset.sum_biUnion (fun c1 _ c2 _ hne => hcomp_disj c1 c2 hne)]
    set W := oddC.biUnion compVerts
    calc ∑ x ∈ W, ((G.neighborFinset x).filter (fun y => y ∈ Ufin)).card
        = ∑ x ∈ W, ∑ y ∈ Ufin, if G.Adj x y then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext y
          simp [and_comm]
      _ = ∑ y ∈ Ufin, ∑ x ∈ W, if G.Adj x y then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ y ∈ Ufin, (G.neighborFinset y).card := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          refine Finset.card_le_card fun x hx => ?_
          rw [Finset.mem_filter] at hx
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hx.2.symm
      _ = Ufin.card * d := by
          have : ∀ y : V, (G.neighborFinset y).card = d := fun y => hreg y
          simp [this]
  exact Nat.le_of_mul_le_mul_right (hsum_ge.trans hsum_le) hd

/-- Connected `d`-regular `d`-edge-connected finite graph (`d ≥ 1`) with even vertex count has a
perfect matching (via `SimpleGraph.tutte`). -/
private lemma exists_perfectMatching_of_even_edgeConnected (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (hconn : G.Connected)
    (heven : Even (Fintype.card V))
    (hcut : ∀ A : Finset V, A.Nonempty → A.card < Fintype.card V → d ≤ cutCard G A) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro U hviol
  rw [SimpleGraph.IsTutteViolator] at hviol
  by_cases hU : U.Nonempty
  · have hle := oddComponents_le_of_edgeConnected G d hd hreg hcut U hU
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hU
    subst hU
    -- `G - ∅` is isomorphic to `G`, hence connected with even vertex count, so 0 odd components
    let H := ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).coe
    have : Nonempty ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).verts :=
      ⟨⟨hconn.nonempty.some, by simp⟩⟩
    have hH_conn : H.Connected := by
      refine ⟨fun ⟨a, _⟩ ⟨b, _⟩ => ?_⟩
      obtain ⟨p⟩ := hconn a b
      have hwalk : ∀ {x y : V} (w : G.Walk x y) (hx : x ∈ ((⊤ : G.Subgraph).deleteVerts ∅).verts)
          (hy : y ∈ ((⊤ : G.Subgraph).deleteVerts ∅).verts), H.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y w
        induction w with
        | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
        | @cons u v z huv w ih =>
          intro hu hz
          have hv : v ∈ ((⊤ : G.Subgraph).deleteVerts ∅).verts := by simp
          have hadj : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by simp [H, huv]
          exact hadj.reachable.trans (ih hv hz)
      exact hwalk p (by simp) (by simp)
    have hodd_empty : H.oddComponents = ∅ := by
      ext c
      simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hodd
      have hsupp : c.supp = Set.univ := by
        ext x
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
        obtain ⟨y, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr (hH_conn x y)
      rw [hsupp, Set.ncard_univ] at hodd
      have hcardH : Nat.card ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).verts = Fintype.card V := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        simp
      rw [hcardH] at hodd
      exact Nat.not_even_iff_odd.mpr hodd heven
    change (∅ : Set V).ncard < H.oddComponents.ncard at hviol
    simp [hodd_empty] at hviol

/-- Adding an apex vertex `none` to `G` (adjacent to every `some v`). -/
private def addApex (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
    | none, none => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h.symm | simp_all⟩
  loopless := ⟨fun a => by cases a <;> simp⟩

/-- Connected `d`-regular `d`-edge-connected finite graph (`d ≥ 1`) with odd vertex count has a
near-perfect matching (covering all vertices except one, via `addApex` + `SimpleGraph.tutte`). -/
private lemma exists_nearPerfectMatching_of_odd_edgeConnected (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (hconn : G.Connected)
    (hoddV : Odd (Fintype.card V))
    (hcut : ∀ A : Finset V, A.Nonempty → A.card < Fintype.card V → d ≤ cutCard G A) :
    ∃ (v0 : V) (M : G.Subgraph), M.IsMatching ∧ M.verts = {v0}ᶜ := by
  classical
  let G' := addApex G
  have hG'_pm : ∃ M' : G'.Subgraph, M'.IsPerfectMatching := by
    rw [SimpleGraph.tutte]
    intro U' hviol
    rw [SimpleGraph.IsTutteViolator] at hviol
    let H' := ((⊤ : G'.Subgraph).deleteVerts U').coe
    by_cases hnone : (none : Option V) ∈ U'
    · -- `none ∈ U'`: `H'` is isomorphic to `G - U` where `U = {v | some v ∈ U'}`
      let U : Set V := {v | some v ∈ U'}
      let H := ((⊤ : G.Subgraph).deleteVerts U).coe
      have hU'_card : U'.ncard = U.ncard + 1 := by
        have h1 : U' = insert none (Option.some '' U) := by
          ext x
          cases x with
          | none => simp [hnone]
          | some v => simp [U]
        rw [h1, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Option.some_injective V)]
      -- Graph isomorphism `H ≃g H'`
      let iso : H ≃g H' :=
        { toFun := fun ⟨v, hv⟩ => ⟨some v, by
            simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
              Set.mem_sdiff, Set.mem_univ, true_and] at hv ⊢
            exact hv⟩
          invFun := fun ⟨x, hx⟩ => match x, hx with
            | none, hx => by
              simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, true_and] at hx
              exact (hx hnone).elim
            | some v, hx => ⟨v, by
              simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, true_and] at hx ⊢
              exact hx⟩
          left_inv := fun ⟨v, _⟩ => rfl
          right_inv := fun ⟨x, hx⟩ => by
            cases x with
            | none =>
              simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, true_and] at hx
              exact (hx hnone).elim
            | some v => rfl
          map_rel_iff' := by
            intro ⟨u, hu⟩ ⟨v, hv⟩
            have hu' : u ∉ U := by simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hu
            have hv' : v ∉ U := by simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hv
            change H'.Adj ⟨some u, _⟩ ⟨some v, _⟩ ↔ H.Adj ⟨u, hu⟩ ⟨v, hv⟩
            dsimp only [H, H']
            rw [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.coe_adj,
              SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.deleteVerts_adj]
            simp only [SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and,
              SimpleGraph.Subgraph.top_adj]
            change (some u ∉ U' ∧ some v ∉ U' ∧ G.Adj u v) ↔ (u ∉ U ∧ v ∉ U ∧ G.Adj u v)
            exact ⟨fun ⟨_, _, h⟩ => ⟨hu', hv', h⟩, fun ⟨_, _, h⟩ => ⟨hu', hv', h⟩⟩ }
      have hodd_eq : H'.oddComponents.ncard = H.oddComponents.ncard := by
        have hbij : H'.oddComponents = iso.connectedComponentEquiv '' H.oddComponents := by
          ext c'
          constructor
          · intro hc'
            refine ⟨iso.connectedComponentEquiv.symm c', ?_, by simp⟩
            have hsupp : c'.supp = iso '' (iso.connectedComponentEquiv.symm c').supp := by
              ext y
              simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
              constructor
              · intro hy
                refine ⟨iso.symm y, ?_, by simp⟩
                have := congrArg iso.connectedComponentEquiv.symm hy
                simpa using this
              · rintro ⟨x, hx, rfl⟩
                have := congrArg iso.connectedComponentEquiv hx
                simpa using this
            rw [SimpleGraph.oddComponents, Set.mem_ofPred_eq] at hc' ⊢
            rw [hsupp, Set.ncard_image_of_injective _ iso.injective] at hc'
            exact hc'
          · rintro ⟨c, hc, rfl⟩
            have hsupp : (iso.connectedComponentEquiv c).supp = iso '' c.supp := by
              ext y
              simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
              constructor
              · intro hy
                refine ⟨iso.symm y, ?_, by simp⟩
                have := congrArg iso.connectedComponentEquiv.symm hy
                simpa using this
              · rintro ⟨x, hx, rfl⟩
                have := congrArg iso.connectedComponentEquiv hx
                simpa using this
            rw [SimpleGraph.oddComponents, Set.mem_ofPred_eq] at hc ⊢
            rw [hsupp, Set.ncard_image_of_injective _ iso.injective]
            exact hc
        rw [hbij, Set.ncard_image_of_injective _ iso.connectedComponentEquiv.injective]
      change U'.ncard < H'.oddComponents.ncard at hviol
      rw [hU'_card, hodd_eq] at hviol
      by_cases hU : U = ∅
      · -- `H` is connected, so `H.oddComponents.ncard ≤ 1`
        have hsub : Subsingleton H.ConnectedComponent := by
          refine ⟨fun c1 c2 => ?_⟩
          obtain ⟨⟨a, ha⟩, rfl⟩ := c1.exists_rep
          obtain ⟨⟨b, hb⟩, rfl⟩ := c2.exists_rep
          obtain ⟨p⟩ := hconn a b
          have hwalk : ∀ {x y : V} (w : G.Walk x y)
              (hx : x ∈ ((⊤ : G.Subgraph).deleteVerts U).verts)
              (hy : y ∈ ((⊤ : G.Subgraph).deleteVerts U).verts),
              H.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
            intro x y w
            induction w with
            | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
            | @cons u v z huv w ih =>
              intro hu hz
              have hv : v ∈ ((⊤ : G.Subgraph).deleteVerts U).verts := by simp [hU]
              have hu' : u ∉ U := by simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hu
              have hv' : v ∉ U := by simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hv
              have hadj : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
                SimpleGraph.Subgraph.deleteVerts_adj.mpr
                  ⟨Set.mem_univ _, hu', Set.mem_univ _, hv', huv⟩
              exact hadj.reachable.trans (ih hv hz)
          exact SimpleGraph.ConnectedComponent.eq.mpr (hwalk p ha hb)
        have hle1 : H.oddComponents.ncard ≤ 1 := by
          calc H.oddComponents.ncard ≤ Set.univ.ncard := Set.ncard_le_ncard (Set.subset_univ _)
            _ = Nat.card H.ConnectedComponent := Set.ncard_univ _
            _ ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
        omega
      · have hUne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hU
        have hle : H.oddComponents.ncard ≤ U.ncard :=
          oddComponents_le_of_edgeConnected G d hd hreg hcut U hUne
        omega
    · -- `none ∉ U'`: `H'` is connected (every vertex is adjacent to `none`)
      have hnone_mem : (none : Option V) ∈ ((⊤ : G'.Subgraph).deleteVerts U').verts := by
        simp [hnone]
      have : Nonempty ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨⟨none, hnone_mem⟩⟩
      have hH'_conn : H'.Connected := by
        refine ⟨fun x y => ?_⟩
        have hreach_none : ∀ z : ((⊤ : G'.Subgraph).deleteVerts U').verts,
            H'.Reachable z ⟨none, hnone_mem⟩ := by
          rintro ⟨z, hz⟩
          cases z with
          | none => exact SimpleGraph.Reachable.refl _
          | some v =>
            have hadj : H'.Adj ⟨some v, hz⟩ ⟨none, hnone_mem⟩ := by
              have hz' : some v ∉ U' := by simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hz
              exact SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨Set.mem_univ _, hz', Set.mem_univ _, hnone, trivial⟩
            exact hadj.reachable
        exact (hreach_none x).trans (hreach_none y).symm
      by_cases hU'_ne : U'.Nonempty
      · have hU'_pos : 1 ≤ U'.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hU'_ne
        have hsub : Subsingleton H'.ConnectedComponent :=
          ⟨fun c1 c2 => by
            obtain ⟨a, rfl⟩ := c1.exists_rep
            obtain ⟨b, rfl⟩ := c2.exists_rep
            exact SimpleGraph.ConnectedComponent.eq.mpr (hH'_conn a b)⟩
        have hle1 : H'.oddComponents.ncard ≤ 1 := by
          calc H'.oddComponents.ncard ≤ Set.univ.ncard := Set.ncard_le_ncard (Set.subset_univ _)
            _ = Nat.card H'.ConnectedComponent := Set.ncard_univ _
            _ ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
        change U'.ncard < H'.oddComponents.ncard at hviol
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hU'_ne
        subst hU'_ne
        have hodd_empty : H'.oddComponents = ∅ := by
          ext c
          simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          intro hodd
          have hsupp : c.supp = Set.univ := by
            ext x
            simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
            obtain ⟨y, rfl⟩ := c.exists_rep
            exact SimpleGraph.ConnectedComponent.eq.mpr (hH'_conn x y)
          rw [hsupp, Set.ncard_univ] at hodd
          have hcardH' : Nat.card ((⊤ : G'.Subgraph).deleteVerts (∅ : Set (Option V))).verts =
              Fintype.card V + 1 := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            simp [Fintype.card_option]
          rw [hcardH'] at hodd
          have heven : Even (Fintype.card V + 1) := hoddV.add_odd odd_one
          exact Nat.not_even_iff_odd.mpr hodd heven
        change (∅ : Set (Option V)).ncard < H'.oddComponents.ncard at hviol
        simp [hodd_empty] at hviol
  -- Restrict the perfect matching `M'` of `G'` by removing `none` and its matched partner `v0`
  obtain ⟨M', hM'⟩ := hG'_pm
  obtain ⟨x0, hx0, hx0_uniq⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM') none
  cases x0 with
  | none => exact (M'.loopless.irrefl none hx0).elim
  | some v0 =>
    refine ⟨v0,
      { verts := {v0}ᶜ
        Adj := fun u v => M'.Adj (some u) (some v)
        adj_sub := fun {u v} h => by
          have := M'.adj_sub h
          simpa [G', addApex] using this
        edge_vert := fun {u v} h => by
          intro hEq
          simp only [Set.mem_singleton_iff] at hEq
          subst hEq
          obtain ⟨w, _, hw_uniq⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM') (some u)
          have heq1 : none = w := hw_uniq none hx0.symm
          have heq2 : some v = w := hw_uniq (some v) h
          exact Option.some_ne_none v (heq2.trans heq1.symm)
        symm := ⟨fun _ _ h => h.symm⟩ }, ?_, rfl⟩
    intro u hu
    obtain ⟨w, hw, hw_uniq⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM') (some u)
    cases w with
    | none =>
      have heq : some u = some v0 := hx0_uniq (some u) hw.symm
      exact (hu (Option.some.inj heq)).elim
    | some v =>
      refine ⟨v, hw, fun y hy => Option.some.inj (hw_uniq (some y) hy)⟩

omit [DecidableEq V] in
/-- Any connected edge-transitive `d`-regular finite graph (`d ≥ 1`) has a partition of its vertex
set into `⌈|V| / 2⌉₊` subsets of size at most `2`, where every subset of size `2` is an edge. -/
private lemma exists_edgePairing_of_edgeTransitive (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (hconn : G.Connected)
    (hetrans : ∀ u1 v1 u2 v2 : V, G.Adj u1 v1 → G.Adj u2 v2 →
      ∃ φ : G ≃g G, (φ u1 = u2 ∧ φ v1 = v2) ∨ (φ u1 = v2 ∧ φ v1 = u2)) :
    ∃ (k : ℕ) (pair : Fin k → Finset V),
      k = ⌈(Fintype.card V : ℝ) / 2⌉₊ ∧
      (∀ v : V, ∃ i, v ∈ pair i) ∧
      (∀ i, ∀ u ∈ pair i, ∀ v ∈ pair i, u = v ∨ G.Adj u v) := by
  classical
  have hcut : ∀ A : Finset V, A.Nonempty → A.card < Fintype.card V → d ≤ cutCard G A :=
    cutCard_ge_of_edgeTransitive G d hreg hconn hetrans
  -- Helper: from a matching `M` on `S ⊆ V`, extract `|M.verts| / 2` pairs covering `M.verts`
  have hmatch_pairs : ∀ (M : G.Subgraph), M.IsMatching →
      ∃ (edges : Finset (Finset V)),
        2 * edges.card = M.verts.toFinset.card ∧
        (∀ e ∈ edges, ∀ u ∈ e, ∀ v ∈ e, u = v ∨ G.Adj u v) ∧
        (∀ v ∈ M.verts, ∃ e ∈ edges, v ∈ e) := by
    intro M hM
    -- Map each `v ∈ M.verts` to its unique partner `partner v`, and take `{v, partner v}`
    have hpart : ∀ v ∈ M.verts, ∃! w, M.Adj v w := fun v hv => hM hv
    let pairOf (v : V) : Finset V :=
      if hv : v ∈ M.verts then {v, Classical.choose (hpart v hv)} else ∅
    let edges : Finset (Finset V) := M.verts.toFinset.image pairOf
    have hpartner_mem : ∀ v (hv : v ∈ M.verts),
        Classical.choose (hpart v hv) ∈ M.verts := fun v hv =>
      M.edge_vert (Classical.choose_spec (hpart v hv)).1.symm
    have hpartner_adj : ∀ v (hv : v ∈ M.verts),
        M.Adj v (Classical.choose (hpart v hv)) := fun v hv =>
      (Classical.choose_spec (hpart v hv)).1
    have hpartner_invol : ∀ v (hv : v ∈ M.verts),
        Classical.choose (hpart (Classical.choose (hpart v hv)) (hpartner_mem v hv)) = v := by
      intro v hv
      have huniq := (Classical.choose_spec (hpart _ (hpartner_mem v hv))).2
      exact (huniq v (hpartner_adj v hv).symm).symm
    have hpair_card : ∀ e ∈ edges, e.card = 2 := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      have hv' : v ∈ M.verts := Set.mem_toFinset.mp hv
      simp only [pairOf, hv', dite_true]
      exact Finset.card_pair (M.adj_sub (hpartner_adj v hv')).ne
    have hpair_eq : ∀ u (hu : u ∈ M.verts) v (hv : v ∈ M.verts),
        pairOf u = pairOf v ↔ v = u ∨ v = Classical.choose (hpart u hu) := by
      intro u hu v hv
      simp only [pairOf, hu, dite_true, hv, dite_true]
      constructor
      · intro h
        have hvmem : v ∈ ({u, Classical.choose (hpart u hu)} : Finset V) := by
          rw [h]; exact Finset.mem_insert_self _ _
        simpa using hvmem
      · rintro (rfl | rfl)
        · rfl
        · rw [hpartner_invol u hu, Finset.pair_comm]
    have hcard_eq : 2 * edges.card = M.verts.toFinset.card := by
      have hsum : M.verts.toFinset.card = ∑ e ∈ edges, (M.verts.toFinset.filter
        (fun v => pairOf v = e)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f :=
          pairOf) (t := edges) (fun v hv => Finset.mem_image_of_mem _ hv)]
      rw [hsum]
      have hfib : ∀ e ∈ edges, (M.verts.toFinset.filter (fun v => pairOf v = e)).card = 2 := by
        intro e he
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
        have hu' : u ∈ M.verts := Set.mem_toFinset.mp hu
        have hset : M.verts.toFinset.filter (fun v => pairOf v = pairOf u) =
            {u, Classical.choose (hpart u hu')} := by
          ext v
          simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ⟨hv, heq⟩
            exact (hpair_eq u hu' v hv).mp heq.symm
          · rintro (rfl | rfl)
            · exact ⟨hu', rfl⟩
            · exact ⟨hpartner_mem u hu',
              ((hpair_eq u hu' _ (hpartner_mem u hu')).mpr (Or.inr rfl)).symm⟩
        rw [hset]
        exact Finset.card_pair (M.adj_sub (hpartner_adj u hu')).ne
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    refine ⟨edges, hcard_eq, ?_, ?_⟩
    · intro e he x hx y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      have hu' : u ∈ M.verts := Set.mem_toFinset.mp hu
      simp only [pairOf, hu', dite_true, Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hadj_u := M.adj_sub (hpartner_adj u hu')
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hadj_u
      · exact Or.inr hadj_u.symm
      · exact Or.inl rfl
    · intro v hv
      refine ⟨pairOf v, Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hv), ?_⟩
      simp only [pairOf, hv, dite_true]
      exact Finset.mem_insert_self _ _
  by_cases heven : Even (Fintype.card V)
  · obtain ⟨M, hM⟩ := exists_perfectMatching_of_even_edgeConnected G d hd hreg hconn heven hcut
    obtain ⟨edges, hcard, hadj, hcov⟩ := hmatch_pairs M hM.1
    have hverts : M.verts.toFinset.card = Fintype.card V := by
      have hspan : M.verts = Set.univ := Set.eq_univ_iff_forall.mpr hM.2
      rw [hspan]; simp
    rw [hverts] at hcard
    have hk : edges.card = ⌈(Fintype.card V : ℝ) / 2⌉₊ := by
      have hdiv : (Fintype.card V : ℝ) / 2 = (edges.card : ℝ) := by
        have h2 : (2 * edges.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcard
        linarith
      rw [hdiv, Nat.ceil_natCast]
    let eEquiv := edges.equivFin
    refine ⟨edges.card, fun i => (eEquiv.symm i).1, hk, ?_, ?_⟩
    · intro v
      obtain ⟨e, he, hv⟩ := hcov v (hM.2 v)
      exact ⟨eEquiv ⟨e, he⟩, by simpa using hv⟩
    · intro i u hu v hv
      exact hadj _ (eEquiv.symm i).2 u hu v hv
  · have hoddV : Odd (Fintype.card V) := Nat.not_even_iff_odd.mp heven
    obtain ⟨v0, M, hM, hMverts⟩ :=
      exists_nearPerfectMatching_of_odd_edgeConnected G d hd hreg hconn hoddV hcut
    obtain ⟨edges, hcard, hadj, hcov⟩ := hmatch_pairs M hM
    have hverts : M.verts.toFinset.card = Fintype.card V - 1 := by
      have hset : M.verts.toFinset = (Finset.univ : Finset V).erase v0 := by
        ext x; simp [hMverts]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [hverts] at hcard
    have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    have hk : edges.card + 1 = ⌈(Fintype.card V : ℝ) / 2⌉₊ := by
      symm
      rw [Nat.ceil_eq_iff (by positivity)]
      have h2' : (Fintype.card V : ℝ) = 2 * edges.card + 1 := by
        have : 2 * edges.card + 1 = Fintype.card V := by omega
        exact_mod_cast this.symm
      constructor <;> push_cast <;> linarith
    let eEquiv := edges.equivFin
    refine ⟨edges.card + 1, fun i =>
        if h : i.1 < edges.card then (eEquiv.symm ⟨i.1, h⟩).1 else {v0}, hk, ?_, ?_⟩
    · intro v
      by_cases hv : v = v0
      · subst hv
        refine ⟨⟨edges.card, Nat.lt_succ_self _⟩, ?_⟩
        simp
      · have hvM : v ∈ M.verts := by rw [hMverts]; exact hv
        obtain ⟨e, he, hve⟩ := hcov v hvM
        let j := eEquiv ⟨e, he⟩
        refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_⟩
        simp [j, j.2, hve]
    · intro i u hu v hv
      by_cases h : i.1 < edges.card
      · simp only [h, dite_true] at hu hv
        exact hadj _ (eEquiv.symm ⟨i.1, h⟩).2 u hu v hv
      · simp only [h, dite_false, Finset.mem_singleton] at hu hv
        exact Or.inl (hu.trans hv.symm)

open MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted in
private lemma oddGraph_card (m : ℕ) :
    Fintype.card (KneserVertex (2 * m + 1) m) = (2 * m + 1).choose m := by
  classical
  rw [Fintype.card_subtype]
  have hset : (Finset.univ.filter fun A : Finset (Fin (2 * m + 1)) => A.card = m) =
      (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard m := by
    ext A; simp [Finset.mem_powersetCard]
  rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

open MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted in
private lemma oddGraph_regular (m : ℕ) (hm : 1 ≤ m) :
    (kneserGraph (2 * m + 1) m).IsRegularOfDegree (m + 1) := by
  intro A
  have hcompl_card : A.1ᶜ.card = m + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, A.2]; omega
  rw [SimpleGraph.degree]
  have hbij : ((kneserGraph (2 * m + 1) m).neighborFinset A).card =
      (A.1ᶜ.powersetCard m).card := by
    refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
    · intro B hB
      rw [SimpleGraph.mem_neighborFinset] at hB
      exact Finset.mem_powersetCard.mpr ⟨Finset.disjoint_left.mp hB.1 |> fun h =>
        fun x hx => Finset.mem_compl.mpr (fun hxA => h hxA hx), B.2⟩
    · intro B1 _ B2 _ h
      exact Subtype.ext h
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hdisj : Disjoint A.1 S := Finset.disjoint_left.mpr fun x hxA hxS =>
        (Finset.mem_compl.mp (hS.1 hxS)) hxA
      have hne : A ≠ ⟨S, hS.2⟩ := by
        intro heq
        have hself : Disjoint A.1 A.1 := by simpa [heq] using hdisj
        have hempty : A.1 = ∅ := disjoint_self.mp hself
        have := A.2; rw [hempty, Finset.card_empty] at this; omega
      exact ⟨⟨S, hS.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hdisj, hne⟩, rfl⟩
  rw [hbij, Finset.card_powersetCard, hcompl_card, Nat.choose_succ_self_right]

open MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted in
private lemma oddGraph_connected (m : ℕ) (hm : 1 ≤ m) :
    (kneserGraph (2 * m + 1) m).Connected := by
  classical
  have : Nonempty (KneserVertex (2 * m + 1) m) := by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq
      (show m ≤ (Finset.univ : Finset (Fin (2 * m + 1))).card by simp; omega)
    exact ⟨⟨S, hS.2⟩⟩
  refine ⟨fun A B => ?_⟩
  -- Induct on `(A.1 \ B.1).card`
  suffices ∀ d (A B : KneserVertex (2 * m + 1) m),
      (A.1 \ B.1).card = d → (kneserGraph (2 * m + 1) m).Reachable A B from
    this _ A B rfl
  intro d
  induction d with
  | zero =>
    intro A B h0
    have hsub : A.1 ⊆ B.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have heq : A = B := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2]))
    rw [heq]
  | succ d ih =>
    intro A B hd
    have hAB_ne : (A.1 \ B.1).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hAB_ne
    rw [Finset.mem_sdiff] at hx
    have hBA_ne : (B.1 \ A.1).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_sdiff_add_card_inter A.1 B.1
      have h2 := Finset.card_sdiff_add_card_inter B.1 A.1
      rw [Finset.inter_comm] at h2
      have := A.2; have := B.2
      omega
    obtain ⟨y, hy⟩ := hBA_ne
    rw [Finset.mem_sdiff] at hy
    let A1set : Finset (Fin (2 * m + 1)) := insert y (A.1.erase x)
    have hA1_card : A1set.card = m := by
      rw [Finset.card_insert_of_notMem (fun h => hy.2 (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hx.1, A.2]
      omega
    let A1 : KneserVertex (2 * m + 1) m := ⟨A1set, hA1_card⟩
    -- Common neighbor `C := (A.1 ∪ A1.1)ᶜ` has card `m` and is disjoint from both `A` and `A1`
    have hunion : A.1 ∪ A1.1 = insert y A.1 := by
      ext z
      simp only [A1, A1set, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; simp [hx.1]
      · tauto
    have hunion_card : (A.1 ∪ A1.1).card = m + 1 := by
      rw [hunion, Finset.card_insert_of_notMem hy.2, A.2]
    let Cset : Finset (Fin (2 * m + 1)) := (A.1 ∪ A1.1)ᶜ
    have hC_card : Cset.card = m := by
      rw [Finset.card_compl, Fintype.card_fin, hunion_card]; omega
    let C : KneserVertex (2 * m + 1) m := ⟨Cset, hC_card⟩
    have hAC_disj : Disjoint A.1 C.1 :=
      Finset.disjoint_left.mpr fun z hzA hzC =>
        (Finset.mem_compl.mp hzC) (Finset.mem_union_left _ hzA)
    have hA1C_disj : Disjoint A1.1 C.1 :=
      Finset.disjoint_left.mpr fun z hzA1 hzC =>
        (Finset.mem_compl.mp hzC) (Finset.mem_union_right _ hzA1)
    have hAC_ne : A ≠ C := by
      intro heq
      have hself : Disjoint A.1 A.1 := by simpa [heq] using hAC_disj
      have hempty : A.1 = ∅ := disjoint_self.mp hself
      have := A.2; rw [hempty, Finset.card_empty] at this; omega
    have hCA1_ne : C ≠ A1 := by
      intro heq
      have hself : Disjoint A1.1 A1.1 := by simpa [heq] using hA1C_disj
      have hempty : A1.1 = ∅ := disjoint_self.mp hself
      have := A1.2; rw [hempty, Finset.card_empty] at this; omega
    have hstep1 : (kneserGraph (2 * m + 1) m).Adj A C := ⟨hAC_disj, hAC_ne⟩
    have hstep2 : (kneserGraph (2 * m + 1) m).Adj C A1 := ⟨hA1C_disj.symm, hCA1_ne⟩
    have hdiff : A1.1 \ B.1 = (A.1 \ B.1).erase x := by
      ext z
      simp only [A1, A1set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hzy : z = y
      · subst hzy; simp [hy.1]
      · tauto
    have hcard_d : (A1.1 \ B.1).card = d := by
      rw [hdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx), hd]
      omega
    exact (hstep1.reachable.trans hstep2.reachable).trans (ih A1 B hcard_d)

open MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted in
private lemma oddGraph_edgeTransitive (m : ℕ) :
    ∀ A1 B1 A2 B2 : KneserVertex (2 * m + 1) m,
      (kneserGraph (2 * m + 1) m).Adj A1 B1 → (kneserGraph (2 * m + 1) m).Adj A2 B2 →
      ∃ φ : kneserGraph (2 * m + 1) m ≃g kneserGraph (2 * m + 1) m,
        (φ A1 = A2 ∧ φ B1 = B2) ∨ (φ A1 = B2 ∧ φ B1 = A2) := by
  classical
  intro A1 B1 A2 B2 h1 h2
  -- Build a permutation `π : Equiv.Perm (Fin (2 * m + 1))` sending `A1 ↦ A2`, `B1 ↦ B2`
  let C1 : Finset (Fin (2 * m + 1)) := (A1.1 ∪ B1.1)ᶜ
  let C2 : Finset (Fin (2 * m + 1)) := (A2.1 ∪ B2.1)ᶜ
  have hC1_card : C1.card = 1 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint h1.1, Fintype.card_fin, A1.2, B1.2]; omega
  have hC2_card : C2.card = 1 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint h2.1, Fintype.card_fin, A2.2, B2.2]; omega
  let eA : (A1.1 : Set (Fin (2 * m + 1))) ≃ (A2.1 : Set (Fin (2 * m + 1))) :=
    Fintype.equivOfCardEq (by simp [A1.2, A2.2])
  let eB : (B1.1 : Set (Fin (2 * m + 1))) ≃ (B2.1 : Set (Fin (2 * m + 1))) :=
    Fintype.equivOfCardEq (by simp [B1.2, B2.2])
  let eC : (C1 : Set (Fin (2 * m + 1))) ≃ (C2 : Set (Fin (2 * m + 1))) :=
    Fintype.equivOfCardEq (by simp [hC1_card, hC2_card])
  have hcov1 : ∀ x : Fin (2 * m + 1), x ∈ A1.1 ∨ x ∈ B1.1 ∨ x ∈ C1 := by
    intro x
    by_cases hxA : x ∈ A1.1
    · exact Or.inl hxA
    · by_cases hxB : x ∈ B1.1
      · exact Or.inr (Or.inl hxB)
      · exact Or.inr (Or.inr (Finset.mem_compl.mpr (by simp [hxA, hxB])))
  have hcov2 : ∀ x : Fin (2 * m + 1), x ∈ A2.1 ∨ x ∈ B2.1 ∨ x ∈ C2 := by
    intro x
    by_cases hxA : x ∈ A2.1
    · exact Or.inl hxA
    · by_cases hxB : x ∈ B2.1
      · exact Or.inr (Or.inl hxB)
      · exact Or.inr (Or.inr (Finset.mem_compl.mpr (by simp [hxA, hxB])))
  let f : Fin (2 * m + 1) → Fin (2 * m + 1) := fun x =>
    if hxA : x ∈ A1.1 then (eA ⟨x, hxA⟩).1
    else if hxB : x ∈ B1.1 then (eB ⟨x, hxB⟩).1
    else (eC ⟨x, Finset.mem_compl.mpr (by simp [hxA, hxB])⟩).1
  let g : Fin (2 * m + 1) → Fin (2 * m + 1) := fun y =>
    if hyA : y ∈ A2.1 then (eA.symm ⟨y, hyA⟩).1
    else if hyB : y ∈ B2.1 then (eB.symm ⟨y, hyB⟩).1
    else (eC.symm ⟨y, Finset.mem_compl.mpr (by simp [hyA, hyB])⟩).1
  have hgf : ∀ x, g (f x) = x := by
    intro x
    by_cases hxA : x ∈ A1.1
    · have hfx : f x = (eA ⟨x, hxA⟩).1 := by simp [f, hxA]
      have hmem : f x ∈ A2.1 := hfx ▸ (eA ⟨x, hxA⟩).2
      have hsub : (⟨f x, hmem⟩ : (A2.1 : Set _)) = eA ⟨x, hxA⟩ := Subtype.ext hfx
      simp only [g, hmem, dite_true, hsub, Equiv.symm_apply_apply]
    · by_cases hxB : x ∈ B1.1
      · have hfx : f x = (eB ⟨x, hxB⟩).1 := by simp [f, hxA, hxB]
        have hmemB : f x ∈ B2.1 := hfx ▸ (eB ⟨x, hxB⟩).2
        have hnotA : f x ∉ A2.1 := fun h => Finset.disjoint_left.mp h2.1 h hmemB
        have hsub : (⟨f x, hmemB⟩ : (B2.1 : Set _)) = eB ⟨x, hxB⟩ := Subtype.ext hfx
        simp only [g, hnotA, hmemB, dite_false, dite_true, hsub, Equiv.symm_apply_apply]
      · have hxC : x ∈ C1 := Finset.mem_compl.mpr (by simp [hxA, hxB])
        have hfx : f x = (eC ⟨x, hxC⟩).1 := by simp [f, hxA, hxB]
        have hmemC : f x ∈ C2 := hfx ▸ (eC ⟨x, hxC⟩).2
        have hnotA : f x ∉ A2.1 := fun h => (Finset.mem_compl.mp hmemC) (Finset.mem_union_left _ h)
        have hnotB : f x ∉ B2.1 := fun h => (Finset.mem_compl.mp hmemC) (Finset.mem_union_right _ h)
        have hsub : (⟨f x, hmemC⟩ : (C2 : Set _)) = eC ⟨x, hxC⟩ := Subtype.ext hfx
        simp only [g, hnotA, hnotB, dite_false, hsub, Equiv.symm_apply_apply]
  have hfg : ∀ y, f (g y) = y := by
    intro y
    by_cases hyA : y ∈ A2.1
    · have hgy : g y = (eA.symm ⟨y, hyA⟩).1 := by simp [g, hyA]
      have hmem : g y ∈ A1.1 := hgy ▸ (eA.symm ⟨y, hyA⟩).2
      have hsub : (⟨g y, hmem⟩ : (A1.1 : Set _)) = eA.symm ⟨y, hyA⟩ := Subtype.ext hgy
      simp only [f, hmem, dite_true, hsub, Equiv.apply_symm_apply]
    · by_cases hyB : y ∈ B2.1
      · have hgy : g y = (eB.symm ⟨y, hyB⟩).1 := by simp [g, hyA, hyB]
        have hmemB : g y ∈ B1.1 := hgy ▸ (eB.symm ⟨y, hyB⟩).2
        have hnotA : g y ∉ A1.1 := fun h => Finset.disjoint_left.mp h1.1 h hmemB
        have hsub : (⟨g y, hmemB⟩ : (B1.1 : Set _)) = eB.symm ⟨y, hyB⟩ := Subtype.ext hgy
        simp only [f, hnotA, hmemB, dite_false, dite_true, hsub, Equiv.apply_symm_apply]
      · have hyC : y ∈ C2 := Finset.mem_compl.mpr (by simp [hyA, hyB])
        have hgy : g y = (eC.symm ⟨y, hyC⟩).1 := by simp [g, hyA, hyB]
        have hmemC : g y ∈ C1 := hgy ▸ (eC.symm ⟨y, hyC⟩).2
        have hnotA : g y ∉ A1.1 := fun h => (Finset.mem_compl.mp hmemC) (Finset.mem_union_left _ h)
        have hnotB : g y ∉ B1.1 := fun h => (Finset.mem_compl.mp hmemC) (Finset.mem_union_right _ h)
        have hsub : (⟨g y, hmemC⟩ : (C1 : Set _)) = eC.symm ⟨y, hyC⟩ := Subtype.ext hgy
        simp only [f, hnotA, hnotB, dite_false, hsub, Equiv.apply_symm_apply]
  let π : Equiv.Perm (Fin (2 * m + 1)) := ⟨f, g, hgf, hfg⟩
  let φEquiv : KneserVertex (2 * m + 1) m ≃ KneserVertex (2 * m + 1) m :=
    { toFun := fun S => ⟨S.1.map π.toEmbedding, by rw [Finset.card_map, S.2]⟩
      invFun := fun S => ⟨S.1.map π.symm.toEmbedding, by rw [Finset.card_map, S.2]⟩
      left_inv := fun S => Subtype.ext (by ext x; simp)
      right_inv := fun S => Subtype.ext (by ext x; simp) }
  let φ : kneserGraph (2 * m + 1) m ≃g kneserGraph (2 * m + 1) m :=
    { toEquiv := φEquiv
      map_rel_iff' := by
        intro S T
        simp only [kneserGraph_adj_iff, φEquiv, Equiv.coe_fn_mk, ne_eq, Subtype.mk.injEq,
          Finset.disjoint_left, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨hdisj, hne⟩
          refine ⟨fun x hxS hxT => hdisj ⟨x, hxS, rfl⟩ ⟨x, hxT, rfl⟩,
            fun h => hne (by rw [h])⟩
        · rintro ⟨hdisj, hne⟩
          refine ⟨?_, fun h => hne (Subtype.ext (Finset.map_injective _ h))⟩
          rintro y ⟨x1, hx1, rfl⟩ ⟨x2, hx2, hEq⟩
          exact hdisj hx1 (π.injective hEq ▸ hx2) }
  refine ⟨φ, Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · ext y
    simp only [φ, φEquiv, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [π, Equiv.coe_fn_mk, f, hx, dite_true]
      exact (eA ⟨x, hx⟩).2
    · intro hy
      have hmemA : (eA.symm ⟨y, hy⟩).1 ∈ A1.1 := (eA.symm ⟨y, hy⟩).2
      refine ⟨(eA.symm ⟨y, hy⟩).1, hmemA, ?_⟩
      simp only [π, Equiv.coe_fn_mk, f, hmemA, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]
  · ext y
    simp only [φ, φEquiv, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hnotA : x ∉ A1.1 := fun h => Finset.disjoint_left.mp h1.1 h hx
      simp only [π, Equiv.coe_fn_mk, f, hnotA, hx, dite_false, dite_true]
      exact (eB ⟨x, hx⟩).2
    · intro hy
      have hmemB : (eB.symm ⟨y, hy⟩).1 ∈ B1.1 := (eB.symm ⟨y, hy⟩).2
      have hnotA : (eB.symm ⟨y, hy⟩).1 ∉ A1.1 := fun h => Finset.disjoint_left.mp h1.1 h hmemB
      refine ⟨(eB.symm ⟨y, hy⟩).1, hmemB, ?_⟩
      simp only [π, Equiv.coe_fn_mk, f, hnotA, hmemB, dite_false, dite_true, Subtype.coe_eta,
        Equiv.apply_symm_apply]

open MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted in
/-- Near-perfect disjoint pairing of all `m`-subsets of `Fin (2 * m + 1)` (`m ≥ 1`). -/
private lemma exists_disjoint_pairing_odd (m : ℕ) (hm : 1 ≤ m) :
    ∃ (k : ℕ) (pair : Fin k → Finset (Finset (Fin (2 * m + 1)))),
      k = ⌈((2 * m + 1).choose m : ℝ) / 2⌉₊ ∧
      (∀ A : Finset (Fin (2 * m + 1)), A.card = m → ∃ i, A ∈ pair i) ∧
      (∀ i, ∀ A ∈ pair i, A.card = m) ∧
      (∀ i, ∀ A ∈ pair i, ∀ B ∈ pair i, A = B ∨ Disjoint A B) := by
  classical
  obtain ⟨k, pairV, hk, hcov, hadj⟩ :=
    exists_edgePairing_of_edgeTransitive (kneserGraph (2 * m + 1) m) (m + 1) (by omega)
      (oddGraph_regular m hm) (oddGraph_connected m hm) (oddGraph_edgeTransitive m)
  rw [oddGraph_card m] at hk
  refine ⟨k, fun i => (pairV i).image Subtype.val, hk, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨i, hi⟩ := hcov ⟨A, hA⟩
    exact ⟨i, Finset.mem_image_of_mem _ hi⟩
  · intro i A hA
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA
    exact B.2
  · intro i A hA B hB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    rcases hadj i A' hA' B' hB' with rfl | hdisj
    · exact Or.inl rfl
    · exact Or.inr hdisj.1

end Matching

/-! ### Part 3: Exact formula for `universalIncompatibility` -/

/-- Any two splits displayed by the same tree are compatible. -/
private lemma compatible_of_displayed {n : ℕ} {T : UnrootedBinaryTree (Fin n)}
    {A B : Finset (Fin n)}
    (hA : A ∈ edgeSplits T ∨ Aᶜ ∈ edgeSplits T)
    (hB : B ∈ edgeSplits T ∨ Bᶜ ∈ edgeSplits T) : Compatible A B := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact compatible_of_mem_edgeSplits hA hB
  · exact compatible_compl_right.mp (compatible_of_mem_edgeSplits hA hB)
  · exact compatible_compl_left.mp (compatible_of_mem_edgeSplits hA hB)
  · exact compatible_compl_left.mp (compatible_compl_right.mp (compatible_of_mem_edgeSplits hA hB))

private lemma two_mul_choose_pred (m : ℕ) (hm : 1 ≤ m) :
    2 * (2 * m - 1).choose (m - 1) = (2 * m).choose m := by
  cases m with
  | zero => omega
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h2, h1, Nat.choose_succ_succ]
    rw [Nat.succ_eq_add_one, Nat.choose_symm_half m]
    simp only [Nat.add_sub_cancel]
    omega

private lemma choose_even_ceil_div_two (m : ℕ) (hm : 1 ≤ m) :
    ⌈((2 * m).choose m : ℝ) / 2⌉₊ = (2 * m - 1).choose (m - 1) := by
  have h2 := two_mul_choose_pred m hm
  have h2r : ((2 * m).choose m : ℝ) / 2 = ((2 * m - 1).choose (m - 1) : ℝ) := by
    have : ((2 * m).choose m : ℝ) = 2 * ((2 * m - 1).choose (m - 1) : ℝ) := by
      exact_mod_cast h2.symm
    linarith
  rw [h2r, Nat.ceil_natCast]

/-- Universal incompatibility for `n = 2`. -/
private lemma universalIncompatibility_two : universalIncompatibility 2 = 1 := by
  have h1 : ∃ trees : Fin 1 → UnrootedBinaryTree (Fin 2), IsUniversalTreeSet 2 1 trees := by
    have hcompat : ∀ A ∈ ({({(0 : Fin 2)} : Finset (Fin 2))} : Finset (Finset (Fin 2))),
        ∀ B ∈ ({({(0 : Fin 2)} : Finset (Fin 2))} : Finset (Finset (Fin 2))), Compatible A B := by
      intro A hA B hB
      rw [Finset.mem_singleton] at hA hB
      subst hA hB
      exact Or.inr (Or.inl disjoint_compl_right)
    obtain ⟨T, hT⟩ := (splits_equivalence (X := Fin 2) (by decide)
      {({(0 : Fin 2)} : Finset (Fin 2))} (fun A hA => by
        rw [Finset.mem_singleton] at hA; subst hA
        exact ⟨⟨0, by simp⟩, ⟨1, by decide⟩⟩)).mpr hcompat
    refine ⟨fun _ => T, fun A hA hAc => ⟨0, ?_⟩⟩
    have h0mem : ({(0 : Fin 2)} : Finset (Fin 2)) ∈ edgeSplits T :=
      hT (Finset.mem_singleton_self _)
    by_cases h0 : (0 : Fin 2) ∈ A
    · left
      have h1not : (1 : Fin 2) ∉ A := by
        intro h1
        obtain ⟨x, hx⟩ := hAc
        fin_cases x <;> simp_all
      have hAeq : A = {0} := by
        ext x; fin_cases x <;> simp [h0, h1not]
      rw [hAeq]; exact h0mem
    · right
      have h1in : (1 : Fin 2) ∈ A := by
        obtain ⟨x, hx⟩ := hA
        fin_cases x
        · exact (h0 hx).elim
        · exact hx
      have hAceq : Aᶜ = {0} := by
        ext x; fin_cases x <;> simp [h0, h1in]
      rw [hAceq]; exact h0mem
  have hle : universalIncompatibility 2 ≤ 1 := Nat.sInf_le h1
  have hge : 1 ≤ universalIncompatibility 2 := by
    have hmem := Nat.sInf_mem (s := {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin 2),
      IsUniversalTreeSet 2 k trees}) ⟨1, h1⟩
    obtain ⟨trees, htrees⟩ := hmem
    by_contra hlt
    have h0 : sInf {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin 2),
        IsUniversalTreeSet 2 k trees} = 0 := by
      change universalIncompatibility 2 = 0; omega
    obtain ⟨i, _⟩ := htrees {0} ⟨0, by simp⟩ ⟨1, by decide⟩
    exact absurd i.isLt (by omega)
  omega

/-- Universal incompatibility for `n = 3`. -/
private lemma universalIncompatibility_three : universalIncompatibility 3 = 1 := by
  let F : Finset (Finset (Fin 3)) := {{0}, {1}, {2}}
  have h1 : ∃ trees : Fin 1 → UnrootedBinaryTree (Fin 3), IsUniversalTreeSet 3 1 trees := by
    have hne : ∀ A ∈ F, A.Nonempty ∧ Aᶜ.Nonempty := by
      intro A hA
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact ⟨⟨0, by simp⟩, ⟨1, by decide⟩⟩
      · exact ⟨⟨1, by simp⟩, ⟨0, by decide⟩⟩
      · exact ⟨⟨2, by simp⟩, ⟨0, by decide⟩⟩
    have hcompat : ∀ A ∈ F, ∀ B ∈ F, Compatible A B := by
      intro A hA B hB
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
      · exact Or.inr (Or.inl disjoint_compl_right)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl disjoint_compl_right)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl disjoint_compl_right)
    obtain ⟨T, hT⟩ := (splits_equivalence (X := Fin 3) (by decide) F hne).mpr hcompat
    refine ⟨fun _ => T, fun A hA hAc => ⟨0, ?_⟩⟩
    have hcard_sum : A.card + Aᶜ.card = 3 := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have h1A : 1 ≤ A.card := Finset.card_pos.mpr hA
    have h1Ac : 1 ≤ Aᶜ.card := Finset.card_pos.mpr hAc
    by_cases hc : A.card = 1
    · left
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      apply hT
      fin_cases x <;> simp [F]
    · right
      have hc' : Aᶜ.card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc'
      rw [hx]
      apply hT
      fin_cases x <;> simp [F]
  have hle : universalIncompatibility 3 ≤ 1 := Nat.sInf_le h1
  have hge : 1 ≤ universalIncompatibility 3 := by
    have hmem := Nat.sInf_mem (s := {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin 3),
      IsUniversalTreeSet 3 k trees}) ⟨1, h1⟩
    obtain ⟨trees, htrees⟩ := hmem
    by_contra hlt
    have h0 : sInf {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin 3),
        IsUniversalTreeSet 3 k trees} = 0 := by
      change universalIncompatibility 3 = 0; omega
    obtain ⟨i, _⟩ := htrees {0} ⟨0, by simp⟩ ⟨1, by decide⟩
    exact absurd i.isLt (by omega)
  omega

/-- Universal incompatibility for even `n = 2 * m` with `m ≥ 2`. -/
private lemma universalIncompatibility_even (m : ℕ) (hm : 2 ≤ m) :
    universalIncompatibility (2 * m) = (2 * m - 1).choose (m - 1) := by
  classical
  have hn : 1 < Fintype.card (Fin (2 * m)) := by simp; omega
  -- Upper bound via symmetric chain decomposition of `Fin (2 * m - 1)` avoiding `eLast`
  have hupper : ∃ trees : Fin ((2 * m - 1).choose (m - 1)) → UnrootedBinaryTree (Fin (2 * m)),
      IsUniversalTreeSet (2 * m) ((2 * m - 1).choose (m - 1)) trees := by
    obtain ⟨P, hP_symm, hP_disj, hP_cov⟩ := exists_symmChainDecomp (2 * m - 1)
    have hP_card : P.card = (2 * m - 1).choose (m - 1) := by
      have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
      rw [card_symmChainDecomp hP_symm hP_disj hP_cov, hdiv]
    -- Embed `Fin (2 * m - 1)` into `Fin (2 * m)` via `Fin.castLE` (missing `Fin.last (2 * m - 1)`)
    let eLast : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    let emb : Fin (2 * m - 1) ↪ Fin (2 * m) :=
      ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heLast_not : ∀ A : Finset (Fin (2 * m - 1)), eLast ∉ A.map emb := by
      intro A hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
      have : i.1 = 2 * m - 1 := congrArg Fin.val hi
      omega
    -- For each chain `C ∈ P`, map its nonempty elements via `emb` and build a tree
    have htree_of_chain : ∀ C ∈ P, ∃ T : UnrootedBinaryTree (Fin (2 * m)),
        ∀ A ∈ C, A.Nonempty → A.map emb ∈ edgeSplits T := by
      intro C hC
      let F : Finset (Finset (Fin (2 * m))) := (C.filter Finset.Nonempty).image (Finset.map emb)
      have hne : ∀ S ∈ F, S.Nonempty ∧ Sᶜ.Nonempty := by
        intro S hS
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
        rw [Finset.mem_filter] at hA
        exact ⟨hA.2.map, ⟨eLast, Finset.mem_compl.mpr (heLast_not A)⟩⟩
      have hcompat : ∀ S ∈ F, ∀ T ∈ F, Compatible S T := by
        intro S hS T hT
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
        rw [Finset.mem_filter] at hA hB
        rw [compatible_iff_nested_or_disjoint (heLast_not A) (heLast_not B)]
        rcases (hP_symm C hC).1 A hA.1 B hB.1 with hsub | hsub
        · exact Or.inl (Finset.map_subset_map.mpr hsub)
        · exact Or.inr (Or.inl (Finset.map_subset_map.mpr hsub))
      obtain ⟨T, hT⟩ := (splits_equivalence hn F hne).mpr hcompat
      refine ⟨T, fun A hAC hAne => hT (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hAC,
        hAne⟩))⟩
    let pEquiv := P.equivFin.trans (finCongr hP_card)
    refine ⟨fun i => Classical.choose (htree_of_chain (pEquiv.symm i).1 (pEquiv.symm i).2), ?_⟩
    intro A hA hAc
    -- Pick the side `B ∈ {A, Aᶜ}` that does NOT contain `eLast`
    have hside : ∀ S : Finset (Fin (2 * m)), S.Nonempty → eLast ∉ S →
        ∃ i, S ∈ edgeSplits
          (Classical.choose (htree_of_chain (pEquiv.symm i).1 (pEquiv.symm i).2)) := by
      intro S hSne hnot
      let S0 : Finset (Fin (2 * m - 1)) := Finset.univ.filter (fun j => emb j ∈ S)
      have hS0_map : S0.map emb = S := by
        ext x
        simp only [Finset.mem_map, S0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          have hlt : x.1 < 2 * m - 1 := by
            have : x ≠ eLast := fun h => hnot (h ▸ hx)
            have : x.1 ≠ 2 * m - 1 := fun h => this (Fin.ext h)
            omega
          have hEq : emb ⟨x.1, hlt⟩ = x := Fin.ext rfl
          exact ⟨⟨x.1, hlt⟩, by rwa [hEq], hEq⟩
      have hS0_ne : S0.Nonempty := by
        obtain ⟨x, hx⟩ := hSne
        rw [← hS0_map, Finset.mem_map] at hx
        obtain ⟨j, hj, _⟩ := hx
        exact ⟨j, hj⟩
      obtain ⟨C, hCP, hS0C⟩ := hP_cov S0
      let i := pEquiv ⟨C, hCP⟩
      refine ⟨i, ?_⟩
      have hspec := Classical.choose_spec (htree_of_chain (pEquiv.symm i).1 (pEquiv.symm i).2)
      have hCeq : (pEquiv.symm i).1 = C := by simp [i]
      rw [← hS0_map]
      exact hspec S0 (hCeq ▸ hS0C) hS0_ne
    by_cases hmem : eLast ∈ A
    · obtain ⟨i, hi⟩ := hside Aᶜ hAc (by simp [hmem])
      exact ⟨i, Or.inr hi⟩
    · obtain ⟨i, hi⟩ := hside A hA hmem
      exact ⟨i, Or.inl hi⟩
  -- Lower bound: no two distinct `m`-subsets avoiding `0` are compatible
  have hlower : ∀ k, (∃ trees : Fin k → UnrootedBinaryTree (Fin (2 * m)),
      IsUniversalTreeSet (2 * m) k trees) → (2 * m - 1).choose (m - 1) ≤ k := by
    rintro k ⟨trees, htrees⟩
    let e0 : Fin (2 * m) := ⟨0, by omega⟩
    let M : Finset (Finset (Fin (2 * m))) :=
      (Finset.univ.erase e0).powersetCard m
    have hM_card : M.card = (2 * m - 1).choose (m - 1) := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      have hsymm := Nat.choose_symm (show m - 1 ≤ 2 * m - 1 by omega)
      have hsub : 2 * m - 1 - (m - 1) = m := by omega
      rw [hsub] at hsymm
      exact hsymm
    have hM_displ : ∀ A ∈ M, ∃ i : Fin k, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i) := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine htrees A (Finset.card_pos.mp (by omega)) ?_
      exact ⟨e0, Finset.mem_compl.mpr (fun h0 => (Finset.mem_erase.mp (hA.1 h0)).1 rfl)⟩
    let f : Finset (Fin (2 * m)) → Fin k := fun A =>
      if h : A ∈ M then Classical.choose (hM_displ A h) else ⟨0, by
        have hM_ne : M.Nonempty := Finset.card_pos.mp (by
          rw [hM_card]; exact Nat.choose_pos (by omega))
        obtain ⟨A0, hA0⟩ := hM_ne
        exact lt_of_le_of_lt (Nat.zero_le _) (Classical.choose (hM_displ A0 hA0)).isLt⟩
    have hf_inj : Set.InjOn f M := by
      intro A hA B hB hEq
      have hA' : A ∈ M := hA
      have hB' : B ∈ M := hB
      simp only [f, hA', hB', dite_true] at hEq
      have hA_disp := Classical.choose_spec (hM_displ A hA)
      have hB_disp := Classical.choose_spec (hM_displ B hB)
      rw [← hEq] at hB_disp
      have hcompat := compatible_of_displayed hA_disp hB_disp
      rw [Finset.mem_powersetCard] at hA' hB'
      have h0A : e0 ∉ A := fun h => (Finset.mem_erase.mp (hA'.1 h)).1 rfl
      have h0B : e0 ∉ B := fun h => (Finset.mem_erase.mp (hB'.1 h)).1 rfl
      rw [compatible_iff_nested_or_disjoint h0A h0B] at hcompat
      rcases hcompat with hsub | hsub | hdisj
      · exact Finset.eq_of_subset_of_card_le hsub (by omega)
      · exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · have hcard := Finset.card_union_of_disjoint hdisj
        have hle : (A ∪ B).card ≤ (Finset.univ.erase e0).card :=
          Finset.card_le_card (Finset.union_subset hA'.1 hB'.1)
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
        omega
    calc (2 * m - 1).choose (m - 1) = M.card := hM_card.symm
      _ = (M.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  have hmem := Nat.sInf_mem (s := {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin (2 * m)),
    IsUniversalTreeSet (2 * m) k trees}) ⟨(2 * m - 1).choose (m - 1), hupper⟩
  exact le_antisymm (Nat.sInf_le hupper) (hlower _ hmem)

/-- Universal incompatibility for odd `n = 2 * m + 1` with `m ≥ 2`. -/
private lemma universalIncompatibility_odd (m : ℕ) (hm : 2 ≤ m) :
    universalIncompatibility (2 * m + 1) = ⌈((2 * m + 1).choose m : ℝ) / 2⌉₊ := by
  classical
  have hn : 1 < Fintype.card (Fin (2 * m + 1)) := by simp; omega
  -- Upper bound: pair lower halves of an SCD of `Fin (2 * m + 1)` using `oddGraph`
  have hupper : ∃ trees : Fin ⌈((2 * m + 1).choose m : ℝ) / 2⌉₊ →
      UnrootedBinaryTree (Fin (2 * m + 1)),
      IsUniversalTreeSet (2 * m + 1) ⌈((2 * m + 1).choose m : ℝ) / 2⌉₊ trees := by
    obtain ⟨P, hP_symm, hP_disj, hP_cov⟩ := exists_symmChainDecomp (2 * m + 1)
    obtain ⟨k, pair, hk, hpair_cov, hpair_card, hpair_disj⟩ :=
      exists_disjoint_pairing_odd m (by omega)
    -- Map each `m`-subset `A` to the unique chain `chainOf A ∈ P` containing `A`
    let chainOf (A : Finset (Fin (2 * m + 1))) : Finset (Finset (Fin (2 * m + 1))) :=
      Classical.choose (hP_cov A)
    have hchainOf_mem : ∀ A, chainOf A ∈ P := fun A => (Classical.choose_spec (hP_cov A)).1
    have hA_in_chainOf : ∀ A, A ∈ chainOf A := fun A => (Classical.choose_spec (hP_cov A)).2
    -- Lower half of `chainOf A`: nonempty elements of card ≤ m (all are subsets of `A`!)
    let lowerHalf (A : Finset (Fin (2 * m + 1))) : Finset (Finset (Fin (2 * m + 1))) :=
      (chainOf A).filter (fun S => S.Nonempty ∧ S.card ≤ m)
    have hlower_sub : ∀ A, A.card = m → ∀ S ∈ lowerHalf A, S ⊆ A := by
      intro A hA S hS
      rw [Finset.mem_filter] at hS
      exact symmChain_subset_of_card_le (hP_symm _ (hchainOf_mem A)) hS.1 (hA_in_chainOf A)
        (by omega)
    -- For each `i : Fin k`, merge `lowerHalf A` for all `A ∈ pair i`: pairwise compatible!
    have htree_of_pair : ∀ i : Fin k, ∃ T : UnrootedBinaryTree (Fin (2 * m + 1)),
        ∀ A ∈ pair i, ∀ S ∈ lowerHalf A, S ∈ edgeSplits T := by
      intro i
      let F : Finset (Finset (Fin (2 * m + 1))) := (pair i).biUnion lowerHalf
      have hne : ∀ S ∈ F, S.Nonempty ∧ Sᶜ.Nonempty := by
        intro S hS
        obtain ⟨A, _, hSL⟩ := Finset.mem_biUnion.mp hS
        rw [Finset.mem_filter] at hSL
        refine ⟨hSL.2.1, Finset.card_pos.mp ?_⟩
        rw [Finset.card_compl, Fintype.card_fin]; omega
      have hcompat : ∀ S ∈ F, ∀ T ∈ F, Compatible S T := by
        intro S hS T hT
        obtain ⟨A, hA, hSL⟩ := Finset.mem_biUnion.mp hS
        obtain ⟨B, hB, hTL⟩ := Finset.mem_biUnion.mp hT
        rcases hpair_disj i A hA B hB with rfl | hdisj
        · rw [Finset.mem_filter] at hSL hTL
          rcases (hP_symm _ (hchainOf_mem A)).1 S hSL.1 T hTL.1 with hsub | hsub
          · exact Or.inr (Or.inl (disjoint_compl_right.mono_left hsub))
          · exact Or.inr (Or.inr (Or.inl (disjoint_compl_left.mono_right hsub)))
        · exact Or.inl (hdisj.mono (hlower_sub A (hpair_card i A hA) S hSL)
            (hlower_sub B (hpair_card i B hB) T hTL))
      obtain ⟨T, hT⟩ := (splits_equivalence hn F hne).mpr hcompat
      exact ⟨T, fun A hA S hSL => hT (Finset.mem_biUnion.mpr ⟨A, hA, hSL⟩)⟩
    subst hk
    refine ⟨fun i => Classical.choose (htree_of_pair i), ?_⟩
    -- Every split `S | Sᶜ` has a side `B` with `1 ≤ B.card ≤ m`
    have hside : ∀ B : Finset (Fin (2 * m + 1)), B.Nonempty → B.card ≤ m →
        ∃ i, B ∈ edgeSplits (Classical.choose (htree_of_pair i)) := by
      intro B hBne hBle
      obtain ⟨C, hCP, hBC⟩ := hP_cov B
      obtain ⟨r, hr, _, hhit⟩ := (hP_symm C hCP).2
      obtain ⟨A, hAC, hAcard⟩ := hhit m (by omega) (by omega)
      have hCeq : chainOf A = C := by
        by_contra hneC
        exact Finset.disjoint_left.mp (hP_disj _ (hchainOf_mem A) C hCP hneC)
          (hA_in_chainOf A) hAC
      obtain ⟨i, hi⟩ := hpair_cov A hAcard
      refine ⟨i, Classical.choose_spec (htree_of_pair i) A hi B ?_⟩
      rw [Finset.mem_filter, hCeq]
      exact ⟨hBC, hBne, hBle⟩
    intro S hS hSc
    by_cases hle : S.card ≤ m
    · obtain ⟨i, hi⟩ := hside S hS hle
      exact ⟨i, Or.inl hi⟩
    · have hcle : Sᶜ.card ≤ m := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      obtain ⟨i, hi⟩ := hside Sᶜ hSc hcle
      exact ⟨i, Or.inr hi⟩
  -- Lower bound: each tree displays at most 2 sets of size `m`
  have hlower : ∀ k, (∃ trees : Fin k → UnrootedBinaryTree (Fin (2 * m + 1)),
      IsUniversalTreeSet (2 * m + 1) k trees) → ⌈((2 * m + 1).choose m : ℝ) / 2⌉₊ ≤ k := by
    rintro k ⟨trees, htrees⟩
    let M : Finset (Finset (Fin (2 * m + 1))) := Finset.univ.powersetCard m
    have hM_card : M.card = (2 * m + 1).choose m := by
      simp [M, Finset.card_powersetCard, Finset.card_univ]
    -- Each tree `trees i` displays at most 2 elements of `M`
    have hfiber_le : ∀ i : Fin k,
        (M.filter (fun A => A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i))).card ≤ 2 := by
      intro i
      set F := M.filter (fun A => A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i))
      -- Any two distinct elements of `F` are disjoint!
      have hpair_disj : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B := by
        intro A hA B hB hne
        rw [Finset.mem_filter] at hA hB
        have hAcard : A.card = m := (Finset.mem_powersetCard.mp hA.1).2
        have hBcard : B.card = m := (Finset.mem_powersetCard.mp hB.1).2
        have hcompat := compatible_of_displayed hA.2 hB.2
        rcases hcompat with h1 | h2 | h3 | h4
        · exact h1
        · have hsub : A ⊆ B := Finset.subset_iff.mpr fun x hx => by
            by_contra hxB
            exact Finset.disjoint_left.mp h2 hx (Finset.mem_compl.mpr hxB)
          exact (hne (Finset.eq_of_subset_of_card_le hsub (by omega))).elim
        · have hsub : B ⊆ A := Finset.subset_iff.mpr fun x hx => by
            by_contra hxA
            exact Finset.disjoint_left.mp h3 (Finset.mem_compl.mpr hxA) hx
          exact (hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm).elim
        · have huniv : A ∪ B = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            by_contra hnot
            push Not at hnot
            exact Finset.disjoint_left.mp h4 (Finset.mem_compl.mpr hnot.1)
              (Finset.mem_compl.mpr hnot.2)
          have hle := Finset.card_union_le A B
          rw [huniv, Finset.card_univ, Fintype.card_fin] at hle
          omega
      by_contra hgt
      push Not at hgt
      -- Pick 3 distinct elements of `F`; their disjoint union has card `3 * m > 2 * m + 1`
      have h3 : 3 ≤ F.card := hgt
      obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      obtain ⟨B, hB⟩ := Finset.card_pos.mp (show 0 < (F.erase A).card by
        rw [Finset.card_erase_of_mem hA]; omega)
      have hB_ne : B ≠ A := (Finset.mem_erase.mp hB).1
      have hB_F : B ∈ F := (Finset.mem_erase.mp hB).2
      obtain ⟨C, hC⟩ := Finset.card_pos.mp (show 0 < ((F.erase A).erase B).card by
        rw [Finset.card_erase_of_mem hB, Finset.card_erase_of_mem hA]; omega)
      have hC_neB : C ≠ B := (Finset.mem_erase.mp hC).1
      have hC_neA : C ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).1
      have hC_F : C ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).2
      have hAB := hpair_disj A hA B hB_F hB_ne.symm
      have hAC := hpair_disj A hA C hC_F hC_neA.symm
      have hBC := hpair_disj B hB_F C hC_F hC_neB.symm
      have hABC_disj : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
      have hcard3 : (A ∪ B ∪ C).card = 3 * m := by
        rw [Finset.card_union_of_disjoint hABC_disj, Finset.card_union_of_disjoint hAB]
        have h1 : A.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
        have h2 : B.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB_F).1).2
        have h3 : C.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC_F).1).2
        omega
      have hle_univ : (A ∪ B ∪ C).card ≤ 2 * m + 1 := by
        simpa using Finset.card_le_univ (A ∪ B ∪ C)
      omega
    -- Cover `M` by the union of the `k` fibers
    have hcovM : M ⊆ (Finset.univ : Finset (Fin k)).biUnion
        (fun i => M.filter (fun A => A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i))) := by
      intro A hA
      have hAcard : A.card = m := (Finset.mem_powersetCard.mp hA).2
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hAcne : Aᶜ.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_compl, Fintype.card_fin]; omega)
      obtain ⟨i, hi⟩ := htrees A hAne hAcne
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hA, hi⟩⟩
    have h2k : (2 * m + 1).choose m ≤ 2 * k := by
      calc (2 * m + 1).choose m = M.card := hM_card.symm
        _ ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun i =>
              M.filter (fun A => A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)))).card :=
          Finset.card_le_card hcovM
        _ ≤ ∑ i : Fin k,
              (M.filter (fun A => A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i))).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum fun i _ => hfiber_le i
        _ = 2 * k := by simp [mul_comm]
    rw [Nat.ceil_le]
    have h2kr : ((2 * m + 1).choose m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
    linarith
  have hmem := Nat.sInf_mem (s := {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin (2 * m + 1)),
    IsUniversalTreeSet (2 * m + 1) k trees}) ⟨⌈((2 * m + 1).choose m : ℝ) / 2⌉₊, hupper⟩
  exact le_antisymm (Nat.sInf_le hupper) (hlower _ hmem)

/-- **Minimal size of a universal tree set** (Hendriksen and Kapust 2020, Theorem 4.1):
for `n = 2` or `n ≥ 4`, writing `n = 2 * m` or `n = 2 * m + 1`, the universal
incompatibility is `U(n) = ⌈(1 / 2) * C(n, m)⌉`. For `n = 3` every split is trivial and
the star tree displays all of them, so `U(3) = 1` (the formula would give `2`); this
corrects the printed Theorem 4.1, which states the formula for every `n ≥ 2`, by the
source's own remark after Lemma 3.2.

Source: Hendriksen and Kapust, Bulletin of Mathematical Biology 83 (2021), 78, Theorem 4.1
and the remark after Lemma 3.2. -/
public theorem universalIncompatibility_eq :
    (∀ n m : ℕ, (n = 2 ∨ 4 ≤ n) → (n = 2 * m ∨ n = 2 * m + 1) →
      universalIncompatibility n = ⌈(n.choose m : ℝ) / 2⌉₊)
      ∧ universalIncompatibility 3 = 1 := by
  refine ⟨?_, universalIncompatibility_three⟩
  intro n m hn hnm
  rcases hn with rfl | h4
  · have hm : m = 1 := by omega
    subst hm
    rw [universalIncompatibility_two, choose_even_ceil_div_two 1 le_rfl]
    norm_num
  · rcases hnm with rfl | rfl
    · have hm : 2 ≤ m := by omega
      rw [universalIncompatibility_even m hm, choose_even_ceil_div_two m (by omega)]
    · have hm : 2 ≤ m := by omega
      exact universalIncompatibility_odd m hm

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
  -- First show `1 ≤ universalIncompatibility n` and existence of an optimal universal tree set
  have hU_pos : 1 ≤ universalIncompatibility n := by
    by_cases h3 : n = 3
    · subst h3; rw [universalIncompatibility_three]
    · have h24 : n = 2 ∨ 4 ≤ n := by omega
      have hnm : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
      rw [universalIncompatibility_eq.1 n (n / 2) h24 hnm]
      have hch : 0 < n.choose (n / 2) := Nat.choose_pos (by omega)
      have hpos : (0 : ℝ) < (n.choose (n / 2) : ℝ) / 2 := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))
  have hU_nonempty : {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
      IsUniversalTreeSet n k trees}.Nonempty := by
    by_contra hempty
    have h0 : universalIncompatibility n = 0 := by
      simp [universalIncompatibility, Set.not_nonempty_iff_eq_empty.mp hempty]
    omega
  obtain ⟨treesU, htreesU⟩ := Nat.sInf_mem hU_nonempty
  -- `U(n)` belongs to the feasible set for `minTreesForSplitSystem n S`
  have hU_in : universalIncompatibility n ∈
      {k : ℕ | 1 ≤ k ∧ ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
        ∀ A ∈ S, ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)} :=
    ⟨hU_pos, treesU, fun A hA => htreesU A (hS A hA).1 (hS A hA).2⟩
  have hmin_le : minTreesForSplitSystem n S ≤ universalIncompatibility n := Nat.sInf_le hU_in
  have hmin_ge : 1 ≤ minTreesForSplitSystem n S :=
    (Nat.sInf_mem ⟨universalIncompatibility n, hU_in⟩).1
  have hUr_pos : (0 : ℝ) < (universalIncompatibility n : ℝ) := by exact_mod_cast hU_pos
  have hminr_pos : (0 : ℝ) < (minTreesForSplitSystem n S : ℝ) := by exact_mod_cast hmin_ge
  have hminr_le : (minTreesForSplitSystem n S : ℝ) ≤ (universalIncompatibility n : ℝ) := by
    exact_mod_cast hmin_le
  unfold normalizedIncompatibility
  exact ⟨div_pos hminr_pos hUr_pos, (div_le_one hUr_pos).mpr hminr_le⟩

end WantedExt.Biology.UniversalTreeSetWanted

