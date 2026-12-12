/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Certificates for a bipartite graph in the edge-table model -/

@[expose] public section
namespace Biprobe
open Finset

/-- **A cut forbids all unordered pairs of distinct vertices lying on the same side.**
Edges are two-element sets, so the table has neither loops nor orientation choices.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies the Boolean probe
model. The cut encoding is local. Defined here. -/
def sameSide {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :=
  S.powersetCard 2 ∪ Sᶜ.powersetCard 2

/-- **A proper cut excludes every same-side pair from the present edges.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives input tables. The
graph predicate is local. Defined here. -/
def Bip {V : Type*} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) :=
  ∃ S : Finset V,Disjoint G (sameSide S)

/-- **A certificate fixes the bipartiteness verdict on all graphs agreeing at the probed edges.**
Only unordered pairs of distinct vertices represent mutable edge-table locations.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines input certificates.
The table locations are local. Defined here. -/
def Cert {V : Type*} [Fintype V] [DecidableEq V] (G P : Finset (Finset V)) :=
  ∀ H ⊆ (univ : Finset V).powersetCard 2,(∀ e ∈ P,e ∈ H ↔ e ∈ G) → (Bip H ↔ Bip G)

/-- **Optimal positive certificates are the within-side pairs of cheapest proper cuts.**
In a bipartite input every certificate contains all same-side pairs of a proper cut.
The number to check for a cut is the sum of the two binomial pair counts. Minimizing
over proper cuts is attained, and every optimal certificate contains no extra probes.
At a negative input, the observed present edges themselves must be nonbipartite.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines certificates. The
optimal probes and the negative test are local. Proved here. -/
theorem characterize {V : Type*} [Fintype V] [DecidableEq V] (G : Finset (Finset V))
    (simple : G ⊆ (univ : Finset V).powersetCard 2) :
    let cost := fun S : Finset V => S.card.choose 2+(Fintype.card V-S.card).choose 2
    let cheap := fun S : Finset V => Disjoint G (sameSide S) ∧
      ∀ T,Disjoint G (sameSide T) → cost S ≤ cost T
    (Bip G → (∀ P,Cert G P ↔ ∃ S,Disjoint G (sameSide S) ∧ sameSide S ⊆ P) ∧
      (∃ S,cheap S) ∧ ∀ P,(Cert G P ∧ ∀ Q,Cert G Q → P.card ≤ Q.card) ↔
        ∃ S,cheap S ∧ P=sameSide S ∧ P.card=cost S) ∧
    (¬Bip G → ∀ P,Cert G P ↔ ¬Bip (G ∩ P)) := by
  classical
  intro cost cheap
  let E := (univ : Finset V).powersetCard 2
  have sub (S : Finset V) : sameSide S ⊆ E := by
    intro e em; obtain m|m := mem_union.mp em <;>
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp m).2⟩
  have count (S : Finset V) : (sameSide S).card=cost S := by
    have sep : Disjoint (S.powersetCard 2) (Sᶜ.powersetCard 2) := by
      apply disjoint_left.mpr; intro e lm rm
      obtain ⟨l,sz⟩ := mem_powersetCard.mp lm; obtain ⟨r,_⟩ := mem_powersetCard.mp rm
      have ne : e.Nonempty := card_pos.mp (by omega); obtain ⟨i,im⟩ := ne
      exact (mem_compl.mp (r im)) (l im)
    simp only [sameSide,card_union_of_disjoint sep,card_powersetCard,card_compl,cost]
  have monot {H K : Finset (Finset V)} (sub : H ⊆ K) : Bip K → Bip H :=
    fun ⟨S,ok⟩ => ⟨S,ok.mono_left sub⟩
  constructor
  · intro yes
    have law (P) : Cert G P ↔ ∃ S,Disjoint G (sameSide S) ∧ sameSide S ⊆ P := by
      constructor
      · intro h; let H := G ∪ (E \ P)
        have maxOk : Bip H := (h H (union_subset simple sdiff_subset) (by
          intro e em; simp [H,em])).2 yes
        obtain ⟨S,ok⟩ := maxOk; refine ⟨S,ok.mono_left subset_union_left,?_⟩
        intro e sm; by_contra miss
        exact (disjoint_left.mp ok) (mem_union_right _ (mem_sdiff.mpr ⟨sub S sm,miss⟩)) sm
      · rintro ⟨S,ok,all'⟩ H _ agree; refine ⟨fun _ => yes,fun _ => ⟨S,?_⟩⟩
        apply disjoint_left.mpr; intro e he sm
        exact (disjoint_left.mp ok) ((agree e (all' sm)).1 he) sm
    have own {S} (proper : Disjoint G (sameSide S)) : Cert G (sameSide S) :=
      (law _).2 ⟨S,proper,Subset.rfl⟩
    let K := (univ : Finset (Finset V)).filter (fun S => Disjoint G (sameSide S))
    obtain ⟨start,hs⟩ := yes
    obtain ⟨best,bm,min'⟩ := exists_min_image K cost ⟨start,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    refine ⟨law,⟨best,(mem_filter.mp bm).2,fun S h => min' S (mem_filter.mpr ⟨mem_univ _,h⟩)⟩,?_⟩
    intro P; constructor
    · rintro ⟨c,minP⟩; obtain ⟨S,ok,le⟩ := (law P).1 c
      have eq := eq_of_subset_of_card_le le (minP _ (own ok)); subst P
      exact ⟨S,⟨ok,fun T h => by simpa only [←count] using minP _ (own h)⟩,rfl,count S⟩
    · rintro ⟨S,⟨ok,low⟩,rfl,_⟩; refine ⟨own ok,?_⟩; intro Q c
      obtain ⟨T,h,sub'⟩ := (law Q).1 c; rw [count]
      exact (low T h).trans (by simpa only [count] using card_le_card sub')
  · intro no P; constructor
    · intro c yes; apply no; apply (c (G ∩ P) (inter_subset_left.trans simple) ?_).1 yes
      intro e m; simp [m]
    · intro bad H _ eq; constructor
      · intro yes; apply False.elim; apply bad; apply monot _ yes
        intro e m; exact (eq e (mem_inter.mp m).2).2 (mem_inter.mp m).1
      · exact fun h => (no h).elim

end Biprobe
