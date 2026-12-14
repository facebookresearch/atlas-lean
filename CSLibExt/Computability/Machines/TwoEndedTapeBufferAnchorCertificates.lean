/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # All possible last records of a two-ended reordering schedule -/

@[expose] public section
namespace EndBuffers
open Finset

/-- **Each record depends on the records farther from the anchor on its side.**
On a finite indexed tape take an anchor, a proposed prerequisite and the record to be read.
The last is between the prerequisite and the anchor, endpoints included, precisely when the
prerequisite must already have been consumed or is the record itself. The anchor therefore
depends on every record, and the two open sides of the anchor are otherwise independent.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape coordinates. The last-anchor prerequisite is local. Defined here. -/
abbrev dep {n : ℕ} (a i j : Fin n) := min i.val a.val ≤ j.val ∧ j.val ≤ max i.val a.val
private theorem refl {n} (a i : Fin n) : dep a i i := ⟨min_le_left ..,le_max_left ..⟩
private theorem trans {n} {a i j k : Fin n} (x : dep a i j) (y : dep a j k) : dep a i k := by
  unfold dep at *; omega
private def dist {n} (a i : Fin n) := (i.val-a.val)+(a.val-i.val)
private theorem farther {n} {a i j : Fin n} (h : dep a i j) (ne : i ≠ j) : dist a j < dist a i := by
  have diff : i.val≠j.val := fun e => ne (Fin.ext e); unfold dep at h; unfold dist; omega

/-- **A batch consists of real one-at-a-time end reads with the same designated final cell.**
A read set records everything consumed so far on the finite tape. A new read must be unused
and all its strict prerequisites for the chosen anchor must be in the current set. Thus only
the outside end of its side can be picked, and the anchor can be read only as the last
remaining cell. A batch can be empty. The definition does not permit replacing one unread
gap by a different gap of the same size.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies sequential reads. The anchored batch operation is local. Defined here. -/
inductive Batch {n : ℕ} (a : Fin n) : Finset (Fin n) → Finset (Fin n) → Prop
  | stop (s) : Batch a s s
  | read {s t i} (fresh : i∉s) (ready : ∀ j,dep a j i → j≠i → j∈s)
      (next : Batch a (insert i s) t) : Batch a s t

private def closed {n : ℕ} (a : Fin n) (S : Finset (Fin n)) := ∀ i∈S,∀ j,dep a j i → j∈S
private theorem keeps {n} {a : Fin n} {S T : Finset (Fin n)} (h : Batch a S T) (ok : closed a S) :
    closed a T := by
  induction h with
  | stop => exact ok
  | @read s t i unused ready _ ih =>
    apply ih; intro v hv j prereq; rcases mem_insert.mp hv with eq|prev
    · subst v; by_cases same:j=i
      · exact mem_insert.mpr (Or.inl same)
      · exact mem_insert_of_mem (ready j prereq same)
    · exact mem_insert_of_mem (ok v prev j prereq)
private theorem extendCut {n} (a : Fin n) (S T : Finset (Fin n)) (sub : S ⊆ T)
    (right : closed a T) :
    Batch a S T := by
  classical
  generalize count : (T\S).card=k
  induction k using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases eq:S=T; · subst S; exact .stop _
    obtain ⟨u,ut,us⟩:=not_subset.mp (show ¬T⊆S from fun v => eq (Subset.antisymm sub v))
    let U:=T\S; have un : U.Nonempty := ⟨u,mem_sdiff.mpr ⟨ut,us⟩⟩
    have non : (U.image (dist a)).Nonempty := un.image _
    obtain ⟨i,hi,largest⟩:=mem_image.mp (max'_mem _ non)
    obtain ⟨it,fresh⟩:=mem_sdiff.mp hi
    refine .read fresh (fun j pred diff => ?_) (ih (T\insert i S).card ?_ _
        (insert_subset it sub) rfl)
    · by_contra missing; have m : j∈U := mem_sdiff.mpr ⟨right i it j pred,missing⟩
      have le:=le_max' _ _ (mem_image_of_mem (dist a) m); have greater:=farther pred diff; omega
    · rw [←count]; apply card_lt_card; apply ssubset_iff_subset_ne.mpr
      refine ⟨fun j m => mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun h => (mem_sdiff.mp m).2
          (mem_insert_of_mem h)⟩,?_⟩
      intro e; have m : i∈T\insert i S := e ▸ hi; exact (mem_sdiff.mp m).2 (mem_insert_self ..)

/-- **The necessary read set is the complement of the surviving gap around the anchor.**
Ranks specify a permutation of the finite tape in requested output order, with rank zero
first. After a given number of outputs a cell must already have been read exactly when
some requested-prefix record lies between it and the proposed anchor. Thus the remaining
cells of the maximal unread gap have no such record along their path to the anchor.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed tapes. The gap test for an output prefix is local. Defined here. -/
def required {n : ℕ} (a : Fin n) (rank : Fin n ≃ Fin n) (k : ℕ) :=
  univ.filter (fun i : Fin n => ∃ j : Fin n, (rank j).val < k ∧ dep a i j)

private theorem shape {n} (a : Fin n) (r : Fin n ≃ Fin n) (k : ℕ) : closed a (required a r k) := by
  classical
  intro i hi j ji; obtain ⟨v,vk,iv⟩:=(mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,v,vk,trans ji iv⟩
private theorem need {n} (a : Fin n) (r : Fin n ≃ Fin n) (k) {i} (h :
    (r i).val < k) : i ∈ required a r k := by
  classical exact mem_filter.mpr ⟨mem_univ _,i,h,refl a i⟩
private theorem grow {n} (a : Fin n) (r : Fin n ≃ Fin n) {k l : ℕ} (le : k ≤
    l) : required a r k ⊆ required a r l := by
  classical
  intro i m; obtain ⟨v,lt,dep⟩:=(mem_filter.mp m).2
  exact mem_filter.mpr ⟨mem_univ _,v,lt.trans_le le,dep⟩

/-- **A legal anchor schedule supplies each output prefix with no more than its permitted backlog.**
A finite permutation order and a nonnegative buffer capacity are prescribed. There is a
read set at each output count. The first set is empty; genuine end-read batches connect
successive sets with the same anchor reserved until its final read. The set contains every
record already emitted. Its cardinal cannot exceed the output count plus buffer capacity.
A required arriving cell can go directly to output without occupying a buffer slot.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape access. The anchored backlog experiment is local. Defined here. -/
def schedule {n : ℕ} (a : Fin n) (rank : Fin n ≃ Fin n) (B : ℕ) (S : ℕ → Finset (Fin n)) :=
  S 0=∅ ∧ (∀ k<n,Batch a (S k) (S (k+1))) ∧
  ∀ k≤n, (∀ j,(rank j).val<k → j∈S k) ∧ (S k).card≤k+B

/-- **One anchor attains all its minimum input cuts on the same schedule.**
On a finite nonempty tape with distinct records, fix the requested permutation, last-read
cell and nonnegative buffer capacity. A complete end-read schedule exists if and only if
every required cut for this anchor has size at most its output count plus the buffer. The
required cuts themselves form one attaining schedule and each lies inside every feasible
schedule's cut at that clock. Thus capacities have to be tested at the same anchor for all
prefixes; the overall best capacity is the minimum over those finite anchor choices.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape reads. The anchor-compatible backlog theorem is local. Proved here. -/
theorem criterion {n : ℕ} (a : Fin n) (rank : Fin n ≃ Fin n) (B : ℕ) :
    ((∃ S,schedule a rank B S) ↔ ∀ k≤n,(required a rank k).card≤k+B) ∧
    ((∀ k≤n,(required a rank k).card≤k+B) → schedule a rank B (required a rank)) ∧
    ∀ S,schedule a rank B S → ∀ k≤n,required a rank k⊆S k := by
  classical
  have minimal S (ok : schedule a rank B S) k (kn : k≤n) : required a rank k⊆S k := by
    have cl : closed a (S k) := by
      induction k with
      | zero => rw [ok.1]; simp [closed]
      | succ k ih => exact keeps (ok.2.1 k (by omega)) (ih (by omega))
    intro i m; obtain ⟨j,lt,ij⟩:=(mem_filter.mp m).2; exact cl j ((ok.2.2 k kn).1 j lt) i ij
  have works (cap : ∀ k≤n,(required a rank k).card≤k+B) : schedule a rank B (required a rank) := by
    have init : required a rank 0 = ∅ := by ext i; simp [required]
    refine ⟨init,fun k _ => extendCut _ _ _ (grow a rank (by omega)) (shape a rank (k+1)),?_⟩
    exact fun k h => ⟨fun j m => need a rank k m,cap k h⟩
  exact ⟨⟨fun ⟨S,ok⟩ k h => (card_le_card (minimal _ ok _ h)).trans (ok.2.2 k h).2,
    fun cap => ⟨_,works cap⟩⟩,works,minimal⟩

end EndBuffers
