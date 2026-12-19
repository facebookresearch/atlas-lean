/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.SorgenfreyAntidiagonal.Classification
import Mathlib.Tactic

/-!
# Simultaneous neighborhoods for many colors on the antidiagonal
-/

public noncomputable section
open Function Set Topology Counterexample.SorgenfreyLine
open scoped SorgenfreyLine Function
namespace Topology.SorgenfreyAntidiagonal

private def others {ι X : Type*} (A : ι → Set X) (i : ι) := ⋃ j : {j // j ≠ i}, A j.val

private lemma rest_union {ι X : Type*} (A : ι → Set X) (i : ι) :
    A i ∪ others A i = ⋃ j, A j := by
  ext x; constructor
  · rintro (h | h); · exact mem_iUnion.mpr ⟨_, h⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨_, hj⟩
  · rintro h; obtain ⟨j, hj⟩ := mem_iUnion.mp h; by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, e⟩, hj⟩)

private lemma disjoint_rest {ι X : Type*} {A : ι → Set X} (h : Pairwise (Disjoint on A)) (i : ι) :
    Disjoint (A i) (others A i) := by
  apply disjoint_left.mpr; intro x hx hr; obtain ⟨j, hj⟩ := mem_iUnion.mp hr
  exact disjoint_left.mp (h j.property.symm) hx hj

private lemma other_relative {ι : Type*} [Countable ι] {A : ι → Set ℝ} {S : Set ℝ}
    (h : ∀ i, relativeFσ S (A i)) (i : ι) : relativeFσ S (others A i) := by
  unfold relativeFσ others; rw [preimage_iUnion, compl_iUnion]; exact .iInter fun j => h j.val

-- Number the classes. A new open neighborhood must avoid only finitely many earlier ones.
private lemma simultaneous {ι X : Type*} [Countable ι] [TopologicalSpace X] (F : ι → Set X)
    (h : ∀ i, SeparatedNhds (F i) (others F i)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ F i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  classical
  choose P Q hP hQ subP subQ dis using h
  obtain ⟨n, inj⟩ := Countable.exists_injective_nat ι
  let cut (i : ι) := {j | n j < n i}
  have fin (i) : (cut i).Finite := (finite_lt_nat (n i)).preimage inj.injOn
  let U (i : ι) := P i ∩ ⋂ j ∈ cut i, Q j
  refine ⟨U, fun i => ⟨(hP i).inter ((fin i).isOpen_biInter fun j _ => hQ j), ?_⟩, ?_⟩
  · intro x hx; refine ⟨subP i hx, mem_iInter₂.mpr fun j hj => subQ j ?_⟩
    exact mem_iUnion.mpr ⟨⟨i, fun e => (show n j < n i from hj).ne (congrArg n e.symm)⟩, hx⟩
  · have before (i j : ι) (e : n i < n j) : Disjoint (U i) (U j) := by
      apply disjoint_left.mpr; intro x hx hy
      exact disjoint_left.mp (dis i) hx.1 (mem_iInter₂.mp hy.2 i e)
    intro i j ne; rcases lt_or_gt_of_ne (inj.ne ne) with e | e
    · exact before i j e
    · exact (before j i e).symm

/-- **Simultaneous antidiagonal separation detects countably many relative F-sigma colors.**
Partition any subset $S$ of the usual real line into nonempty color classes. In the Sorgenfrey
plane the colored sets of points $(x,c-x)$ have pairwise disjoint open neighborhoods exactly when
there are at most countably many colors and each color is a countable union of closed subsets
of $S$ in its usual Euclidean topology.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. -/
theorem colors_iff {ι : Type*} (c : ℝ) (A : ι → Set ℝ) (hne : ∀ i, (A i).Nonempty)
    (dis : Pairwise (Disjoint on A)) :
    (∃ U : ι → Set (ℝₗ × ℝₗ), (∀ i, IsOpen (U i) ∧ point c '' A i ⊆ U i) ∧
      Pairwise (Disjoint on U)) ↔ Countable ι ∧ ∀ i, relativeFσ (⋃ j, A j) (A i) := by
  constructor
  · rintro ⟨U, ho, hd⟩; refine ⟨hd.countable_of_isOpen_disjoint (fun i => (ho i).1)
      (fun i => ((hne i).image _).mono (ho i).2), ?_⟩
    intro i; rw [← rest_union A i]
    apply ((separation_iff c (disjoint_rest dis i)).mp ?_).1
    refine ⟨U i, others U i, (ho i).1, isOpen_iUnion (fun j => (ho j.val).1), (ho i).2, ?_,
      disjoint_rest hd i⟩
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j, (ho j.val).2 (mem_image_of_mem _ hj)⟩
  · rintro ⟨hi, hA⟩; apply simultaneous (fun i => point c '' A i); intro i
    have h := (separation_iff c (disjoint_rest dis i)).mpr (by
      rw [rest_union]; exact ⟨hA i, other_relative hA i⟩)
    simpa only [others, image_iUnion] using h

end Topology.SorgenfreyAntidiagonal
