/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Exact local-minimum sets under one random vertex order -/

@[expose] public section
namespace LocalMinOrder
open Finset

/-- **A vertex is a local minimum if it occurs before every neighbor in the priority list.**
All previous vertices count, even ones that were not themselves minima.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite choices. The
minimum-set readout is local. Defined here. -/
def minima {I : Type*} [DecidableEq I] (N : I → Finset I) (seen : Finset I) : List I → Finset I
  | [] => ∅ | i::w => (if Disjoint (N i) seen then {i} else ∅) ∪ minima N (insert i seen) w

/-- **Ready next choices have exactly the minimum status required by the target.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite probabilistic
paths. This target-order recurrence is local. Defined here. -/
def ways {I : Type*} [Fintype I] [DecidableEq I] (N : I → Finset I) (S : Finset I) :
    Nat → Finset I → Nat
  | 0,U => if U=∅ then 1 else 0
  | k+1,U => ∑ i ∈ U.filter (fun i => (i ∈ S) ↔ Disjoint (N i) Uᶜ),ways N S k (U.erase i)

/-- **Every independent set meeting all connected components is a possible exact minimum set.**
The component condition says that every nonempty neighbor-closed set meets the target.
Necessity follows by looking at its first vertex. For sufficiency put the target
vertices first, then repeatedly add a vertex with a previously visited neighbor.
Partitioning successful lists by their next vertex gives the stated exact numerator
for a uniform random permutation of named vertices.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies uniform finite
choices. The support and joint count are local. Proved here. -/
theorem fibers {I : Type*} [Fintype I] [DecidableEq I] (N : I → Finset I)
    (sym : ∀ i j, i ∈ N j ↔ j ∈ N i) (loop : ∀ i, i ∉ N i) (S : Finset I) :
    let good := (∀ i ∈ S,Disjoint (N i) S) ∧
      ∀ U : Finset I,U.Nonempty → (∀ i ∈ U,N i ⊆ U) → (S ∩ U).Nonempty
    ∃ W : Finset (List I),(∀ w,w ∈ W ↔ w.Nodup ∧ w.toFinset=univ ∧ minima N ∅ w=S) ∧
      W.card=ways N S (Fintype.card I) univ ∧ (W.Nonempty ↔ good) := by
  classical
  intro good
  have cover (U : Finset I) : ∃ W : Finset (List I),(∀ w,w ∈ W ↔
      w.Nodup ∧ w.toFinset=U ∧ minima N Uᶜ w=S ∩ U) ∧ W.card=ways N S U.card U := by
    induction U using Finset.strongInductionOn with | _ U rec =>
      by_cases emp : U=∅
      · subst U; exact ⟨{[]},fun w => by cases w <;> simp [minima],by simp [ways]⟩
      have ne := nonempty_iff_ne_empty.mpr emp
      let K := U.filter (fun i => (i ∈ S) ↔ Disjoint (N i) Uᶜ)
      let V (i : I) (m : i ∈ U) := (rec (U.erase i) (erase_ssubset m)).choose
      have spec i (m : i ∈ U) := (rec (U.erase i) (erase_ssubset m)).choose_spec
      have bounded (H : Finset I) (w : List I) : minima N H w ⊆ w.toFinset := by
        induction w generalizing H with
        | nil => rfl
        | cons i w ih => intro j jm; simp only [minima,mem_union] at jm
                         rcases jm with h|h
                         · split_ifs at h <;> simp_all
                         · apply List.mem_toFinset.mpr
                           exact List.mem_cons_of_mem _ (List.mem_toFinset.mp (ih _ h))
      let A (i : I) := if h : i ∈ U then V i h else ∅
      have next {i} (m : i ∈ U) : (U.erase i)ᶜ=insert i Uᶜ := by ext j; simp
      have step {i} (m : i ∈ U) (w : List I) (all' : w.toFinset=U.erase i) :
          minima N Uᶜ (i::w)=S ∩ U ↔
            ((i ∈ S ↔ Disjoint (N i) Uᶜ) ∧ minima N (U.erase i)ᶜ w=S ∩ U.erase i) := by
        have inside := bounded (insert i Uᶜ) w; rw [all'] at inside
        have miss : i ∉ minima N (insert i Uᶜ) w := fun e => notMem_erase _ _ (inside e)
        rw [minima,next m]
        let L := minima N (insert i Uᶜ) w
        let d := Disjoint (N i) Uᶜ
        change (if d then {i} else ∅) ∪ L=S ∩ U ↔ _ ∧ L=S ∩ U.erase i
        constructor
        · intro e
          have atI := Finset.ext_iff.mp e i
          have bit : i ∈ S ↔ d := by
            by_cases yes : d <;> simp [yes,L,miss,m] at atI ⊢ <;> tauto
          refine ⟨bit,?_⟩; ext j; by_cases ji : j=i
          · subst j; simp [L,miss]
          · have h := Finset.ext_iff.mp e j
            by_cases b : d <;> simpa [b,ji] using h
        · rintro ⟨bit,eq⟩; rw [eq]; ext j; by_cases ji : j=i
          · subst j; by_cases b : d
            · simp [b,m,bit.mpr b]
            · have off : i ∉ S := fun si => b (bit.mp si)
              simp [b,m,off]
          · by_cases b : d <;> simp [b,ji]
      refine ⟨K.biUnion (fun i => (A i).image (i::·)),?_,?_⟩
      · intro w; cases w with
        | nil => simp [emp,eq_comm]
        | cons i w => simp only [mem_biUnion,mem_image,List.cons.injEq]; constructor
                      · rintro ⟨j,m,v,vm,rfl,rfl⟩; obtain ⟨ju,tok⟩ := mem_filter.mp m
                        have mv : v ∈ V j ju := by simpa [A,ju] using vm
                        obtain ⟨nd,sv,e⟩ := ((spec j ju).1 v).1 mv
                        have no : j ∉ v := fun h => notMem_erase _ _ (sv ▸ List.mem_toFinset.mpr h)
                        exact ⟨List.nodup_cons.mpr ⟨no,nd⟩,by simp [sv,insert_erase ju],
                          (step ju v sv).2 ⟨tok,e⟩⟩
                      · rintro ⟨nd,all',e⟩; have m : i ∈ U := all' ▸ by simp
                        have sv : w.toFinset=U.erase i := by
                          rw [←all',List.toFinset_cons,
                            erase_insert (by simpa using (List.nodup_cons.mp nd).1)]
                        obtain ⟨tok,rest⟩ := (step m w sv).1 e
                        have pass := ((spec i m).1 w).2 ⟨(List.nodup_cons.mp nd).2,sv,rest⟩
                        exact ⟨i,mem_filter.mpr ⟨m,tok⟩,w,by simpa [A,V,m] using pass,rfl,rfl⟩
      · rw [card_biUnion]; rotate_left
        · intro i _ j _ ne; apply disjoint_left.mpr; intro w m h; obtain ⟨v,_,rfl⟩ := mem_image.mp m
          obtain ⟨v,_,e⟩ := mem_image.mp h; exact ne (List.cons.inj e).1.symm
        have len : U.card=U.card-1+1 := by have := card_pos.mpr ne; omega
        rw [show ways N S U.card U=∑ i ∈ K,ways N S (U.card-1) (U.erase i) by
          nth_rw 1 [len]; exact rfl]; apply sum_congr rfl; intro i im
        have m := (mem_filter.mp im).1; rw [card_image_of_injective _ List.cons_injective]
        simpa [A,V,m,card_erase_of_mem m] using (spec i m).2
  obtain ⟨W,member,size⟩ := cover univ
  have eq (w) : w ∈ W ↔ w.Nodup ∧ w.toFinset=univ ∧ minima N ∅ w=S := by simpa using member w
  refine ⟨W,eq,by simpa using size,?_⟩
  have scan (w : List I) (seen : Finset I) :
      (∀ i ∈ minima N seen w,Disjoint (N i) (seen ∪ minima N seen w)) ∧
      ∀ U : Finset I,(∀ i ∈ U,N i ⊆ U) → Disjoint seen U → (w.toFinset ∩ U).Nonempty →
        (minima N seen w ∩ U).Nonempty := by
    induction w generalizing seen with
    | nil => simp [minima]
    | cons j w ih =>
      obtain ⟨ind,hit⟩ := ih (insert j seen)
      constructor
      · intro i m; simp only [minima,mem_union] at m; rcases m with m|m
        · split_ifs at m with dj; · obtain rfl := mem_singleton.mp m
                                    apply disjoint_left.mpr; intro k km kn
                                    simp only [minima,ite_eq_left dj,mem_union,mem_singleton] at kn
                                    rcases kn with g|(rfl|g)
                                    · exact disjoint_left.mp dj km g
                                    · exact loop _ km
                                    · exact disjoint_left.mp (ind _ g)
                                        ((sym ..).1 km) (mem_union_left _ (mem_insert_self ..))
          simp at m
        · apply disjoint_left.mpr; intro k km kn; have off := disjoint_left.mp (ind _ m) km
          simp only [minima,mem_union] at kn; rcases kn with h|(h|h)
          · exact off (mem_union_left _ (mem_insert_of_mem h))
          · split_ifs at h <;> simp_all
          · exact off (mem_union_right _ h)
      · intro U closed dis present; by_cases jm : j ∈ U
        · have dj : Disjoint (N j) seen :=
            disjoint_left.mpr (fun _ m v => disjoint_left.mp dis v (closed _ jm m))
          exact ⟨j,mem_inter.mpr ⟨by simp [minima,dj],jm⟩⟩
        · have d : Disjoint (insert j seen) U := by simp [jm,dis]
          obtain ⟨i,m⟩ := hit U closed d (by simpa [jm] using present)
          exact ⟨i,mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp m).1,(mem_inter.mp m).2⟩⟩
  constructor
  · rintro ⟨w,wm⟩; obtain ⟨_,all',m⟩ := (eq w).1 wm
    have ⟨ind,hit⟩ := scan w ∅; rw [m] at ind hit
    exact ⟨fun i im => by simpa using ind i im,
      fun U non closed => hit U closed (by simp) (by simpa [all'] using non)⟩
  · rintro ⟨ind,hit⟩
    have make (U : Finset I) (phase : Uᶜ ⊆ S ∨ S ⊆ Uᶜ) : ∃ w : List I,
        w.Nodup ∧ w.toFinset=U ∧ minima N Uᶜ w=S ∩ U := by
      induction U using Finset.strongInductionOn with | _ U rec =>
        by_cases empty : U=∅; · subst U; exact ⟨[],by simp,by simp,by simp [minima]⟩
        have non := nonempty_iff_ne_empty.mpr empty
        have ready : ∃ i ∈ U,((i ∈ S ↔ Disjoint (N i) Uᶜ) ∧
            ((U.erase i)ᶜ ⊆ S ∨ S ⊆ (U.erase i)ᶜ)) := by
          by_cases left : (S ∩ U).Nonempty
          · obtain ⟨i,m⟩ := left; obtain ⟨si,ui⟩ := mem_inter.mp m
            have pre : Uᶜ ⊆ S := phase.resolve_right (fun all' => mem_compl.mp (all' si) ui)
            refine ⟨i,ui,⟨fun _ => (ind _ si).mono_right pre,fun _ => si⟩,Or.inl ?_⟩
            intro j jm; by_cases same : j=i; · exact same ▸ si
            exact pre (by simpa [same] using jm)
          · have all' : S ⊆ Uᶜ := fun i m => mem_compl.mpr (fun v => left ⟨i,mem_inter.mpr ⟨m,v⟩⟩)
            have out : ∃ i ∈ U,¬Disjoint (N i) Uᶜ := by
              by_contra! closed; apply left; apply hit U non; intro i m j v; by_contra miss
              exact disjoint_left.mp (closed i m) v (mem_compl.mpr miss)
            obtain ⟨i,m,no⟩ := out
            exact ⟨i,m,⟨fun s => (mem_compl.mp (all' s) m).elim,fun d => (no d).elim⟩,
              Or.inr (fun j sj => mem_compl.mpr
                (fun jm => (mem_compl.mp (all' sj)) (mem_of_mem_erase jm)))⟩
        obtain ⟨i,m,tok,phase'⟩ := ready; obtain ⟨w,nd,all',sum⟩ := rec _ (erase_ssubset m) phase'
        have no : i ∉ w := fun z => notMem_erase _ _ (all' ▸ List.mem_toFinset.mpr z)
        refine ⟨i::w,List.nodup_cons.mpr ⟨no,nd⟩,by simp [all',insert_erase m],?_⟩
        have complement : insert i Uᶜ=(U.erase i)ᶜ := by ext; simp
        rw [minima,complement,sum]
        by_cases si : i ∈ S <;> simp [tok.symm,si,Finset.ext_iff] <;> grind
    obtain ⟨w,nd,all',m⟩ := make univ (by simp); exact ⟨w,(member w).2 ⟨nd,all',m⟩⟩

end LocalMinOrder
