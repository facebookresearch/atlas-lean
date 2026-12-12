/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Exact fibers of positive and negative nested OR reports -/

@[expose] public section
namespace NestedPools
open Finset

/-- **The blocks are the inclusion-minimal positive pools after forbidden sites are removed.**
An empty positive pool is retained and makes the observations impossible.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary observations, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the binary query
setting. Defined here. -/
def blocks {A : Type*} [DecidableEq A] (U : Finset A) (P : Finset (Finset A)) :=
  let C := P.image (fun p => p ∩ U)
  C.filter (fun b => ∀ c ∈ C,¬c ⊂ b)

/-- **Minimal positive pools give independent choices and identify every forced site.**
The possible sites $U$ exclude all sites occurring in negative reports. Positive
pools are laminar: two are nested or disjoint. Each minimal reduced pool needs a
nonempty marked subset, and every other possible site is free. Thus the number of
supports factors, with a zero factor for an impossible observation. For feasible
reports, exactly the singleton minimal blocks force individual sites to be marked.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary observations, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes binary observations;
pooled tests are specified here. Proved here. -/
theorem fibers {A : Type*} [DecidableEq A] (U : Finset A) (P : Finset (Finset A))
    (nested : ∀ p ∈ P, ∀ q ∈ P, p ⊆ q ∨ q ⊆ p ∨ Disjoint p q) :
    let B := blocks U P; let free := U \ B.biUnion id
    let fits := fun S : Finset A => S ⊆ U ∧ ∀ p ∈ P,(p ∩ S).Nonempty
    let F := U.powerset.filter fits
    F.card=2^free.card*∏ b ∈ B,(2^b.card-1) ∧
    (F.Nonempty ↔ ∀ p ∈ P,(p ∩ U).Nonempty) ∧
    (F.Nonempty → ∀ a,(∀ S ∈ F,a ∈ S) ↔ {a} ∈ B) := by
  classical
  intro B free fits F
  let C := P.image (fun p => p ∩ U)
  have bm (b) : b ∈ B ↔ b ∈ C ∧ ∀ c ∈ C,¬c ⊂ b := by simp [B,blocks,C]
  have subU {b} (h : b ∈ C) : b ⊆ U := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp h; exact inter_subset_right
  have smaller {c} (h : c ∈ C) : ∃ b ∈ B,b ⊆ c := by
    let D := C.filter (· ⊆ c)
    obtain ⟨b,m,low⟩ := exists_min_image D card ⟨c,mem_filter.mpr ⟨h,Subset.rfl⟩⟩
    obtain ⟨bc,sub⟩ := mem_filter.mp m; refine ⟨b,(bm _).2 ⟨bc,?_⟩,sub⟩; intro d dc ds
    have le := low d (mem_filter.mpr ⟨dc,ds.subset.trans sub⟩); have lt := card_lt_card ds; omega
  have dis {a b} (ma : a ∈ B) (mb : b ∈ B) (ne : a≠b) : Disjoint a b := by
    obtain ⟨ac,am⟩ := (bm a).1 ma; obtain ⟨bc,bm'⟩ := (bm b).1 mb
    obtain ⟨p,pm,ep⟩ := mem_image.mp ac; obtain ⟨q,qm,eq⟩ := mem_image.mp bc
    rcases nested p pm q qm with l|r|d
    · exact (bm' a ac (Finset.ssubset_iff_subset_ne.mpr
        ⟨by rw [←ep,←eq]; exact inter_subset_inter_right l,ne⟩)).elim
    · exact (am b bc (Finset.ssubset_iff_subset_ne.mpr
        ⟨by rw [←ep,←eq]; exact inter_subset_inter_right r,Ne.symm ne⟩)).elim
    · rw [←ep,←eq]; exact d.mono inter_subset_left inter_subset_left
  have test (S : Finset A) : S ∈ F ↔ S ⊆ U ∧ ∀ b ∈ B,(b ∩ S).Nonempty := by
    dsimp only [F,fits]; rw [mem_filter,mem_powerset]; constructor
    · rintro ⟨su,_,good⟩; refine ⟨su,?_⟩; intro b mb
      obtain ⟨p,pm,rfl⟩ := mem_image.mp ((bm _).1 mb).1; obtain ⟨x,xm⟩ := good p pm
      obtain ⟨xp,xs⟩ := mem_inter.mp xm; exact ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xp,su xs⟩,xs⟩⟩
    · rintro ⟨su,good⟩; refine ⟨su,su,?_⟩; intro p pm
      obtain ⟨b,mb,le⟩ := smaller (mem_image_of_mem (fun q => q ∩ U) pm)
      obtain ⟨x,xm⟩ := good _ mb
      exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp (le (mem_inter.mp xm).1)).1,(mem_inter.mp xm).2⟩⟩
  let D := fun b : B => b.val.powerset.erase ∅
  let E := (↥(free.powerset)) × ((b : B) → ↥(D b))
  let pack (e : E) := e.1.val ∪ univ.biUnion (fun b : B => (e.2 b).val)
  have piece (e : E) (b : B) : (e.2 b).val ⊆ b.val :=
    mem_powerset.mp (mem_erase.mp (e.2 b).property).2
  have non (e : E) (b : B) : (e.2 b).val.Nonempty :=
    nonempty_iff_ne_empty.mpr (mem_erase.mp (e.2 b).property).1
  have fs (e : E) : e.1.val ⊆ free := mem_powerset.mp e.1.property
  have fdis {a b} (fa : a ∈ free) (mb : b ∈ B) : a ∉ b := fun ab =>
    (mem_sdiff.mp fa).2 (mem_biUnion.mpr ⟨b,mb,ab⟩)
  have takeB (e : E) (b : B) : b.val ∩ pack e=(e.2 b).val := by
    ext x; constructor
    · intro m; obtain ⟨xb,xp⟩ := mem_inter.mp m; rcases mem_union.mp xp with xf|xu
      · exact (fdis (fs e xf) b.property xb).elim
      · obtain ⟨c,_,xc⟩ := mem_biUnion.mp xu; by_cases eq : c=b; · subst c; exact xc
        have sep := dis c.property b.property (fun h => eq (Subtype.ext h))
        exact (disjoint_left.mp sep (piece e c xc) xb).elim
    · intro m
      exact mem_inter.mpr ⟨piece e b m,mem_union_right _ (mem_biUnion.mpr ⟨b,mem_univ _,m⟩)⟩
  have takeF (e : E) : free ∩ pack e=e.1.val := by
    ext x; constructor
    · intro m; obtain ⟨xf,xp⟩ := mem_inter.mp m; rcases mem_union.mp xp with ok|b; · exact ok
      obtain ⟨b,_,xb⟩ := mem_biUnion.mp b; exact (fdis xf b.property (piece e b xb)).elim
    · intro m; exact mem_inter.mpr ⟨fs e m,mem_union_left _ m⟩
  have packOK (e : E) : pack e ∈ F := by
    apply (test _).2; constructor
    · intro x xm; rcases mem_union.mp xm with f|u; · exact (mem_sdiff.mp (fs e f)).1
      obtain ⟨b,_,m⟩ := mem_biUnion.mp u; exact subU ((bm _).1 b.property).1 (piece e b m)
    · intro b mb; rw [takeB e ⟨b,mb⟩]; exact non e _
  let enc (s : F) : E := (⟨free ∩ s.val,mem_powerset.mpr inter_subset_left⟩,
    fun b => ⟨b.val ∩ s.val,mem_erase.mpr
      ⟨nonempty_iff_ne_empty.mp (((test _).1 s.property).2 _ b.property),
      mem_powerset.mpr inter_subset_left⟩⟩)
  let e : E ≃ F := {
    toFun := fun z => ⟨pack z,packOK z⟩
    invFun := enc
    left_inv := by intro z; apply Prod.ext
                   · exact Subtype.ext (takeF z)
                   · funext b; exact Subtype.ext (takeB z b)
    right_inv := by
      intro s; apply Subtype.ext; ext x; constructor
      · intro m; rcases mem_union.mp m with xf|xu; · exact (mem_inter.mp xf).2
        obtain ⟨b,_,m⟩ := mem_biUnion.mp xu; exact (mem_inter.mp m).2
      · intro m; by_cases xf : x ∈ free; · exact mem_union_left _ (mem_inter.mpr ⟨xf,m⟩)
        have xu := ((test _).1 s.property).1 m
        have bu : x ∈ B.biUnion id := by by_contra no; exact xf (mem_sdiff.mpr ⟨xu,no⟩)
        obtain ⟨b,mb,xb⟩ := mem_biUnion.mp bu
        exact mem_union_right _ (mem_biUnion.mpr ⟨⟨b,mb⟩,mem_univ _,mem_inter.mpr ⟨xb,m⟩⟩) }
  have possible : F.Nonempty ↔ ∀ p ∈ P,(p ∩ U).Nonempty := by
    constructor
    · rintro ⟨s,sm⟩ p pm; obtain ⟨su,good⟩ := (mem_filter.mp sm).2; obtain ⟨a,am⟩ := good p pm
      exact ⟨a,mem_inter.mpr ⟨(mem_inter.mp am).1,su (mem_inter.mp am).2⟩⟩
    · intro h; exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Subset.rfl,h⟩⟩
  refine ⟨?_,possible,?_⟩
  · have eq := Fintype.card_congr e.symm
    rw [←prod_attach B (fun b => 2^b.card-1)]
    simpa [E,D,Fintype.card_prod,Fintype.card_pi,card_erase_of_mem] using eq
  · intro feasible a; constructor
    · intro forced; by_contra no
      apply notMem_erase a U (forced (U.erase a) ((test _).2 ⟨erase_subset ..,?_⟩))
      intro b mb; obtain ⟨s,sm⟩ := feasible; obtain ⟨x,xm⟩ := ((test _).1 sm).2 b mb
      have nonempty : b.Nonempty := ⟨x,(mem_inter.mp xm).1⟩; have su := subU ((bm _).1 mb).1
      by_contra! empty; have eq : b={a} := by
        ext j; simp [Finset.eq_empty_iff_forall_notMem] at empty; grind
      exact no (eq ▸ mb)
    · intro ma s sm; obtain ⟨x,xm⟩ := ((test _).1 sm).2 _ ma; have v := mem_inter.mp xm
      exact (mem_singleton.mp v.1) ▸ v.2

end NestedPools
