/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Minimum omissions in a newest-first tape write journal -/

@[expose] public section
namespace DropLog
open Finset
variable {I A : Type*} [DecidableEq I] [DecidableEq A]

/-- **A cell record lists its written values from newest to oldest, then its initial value.**
The initial value is a fallback, not an event that can itself be deleted.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, reading and writing tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
addressed tape writes. The local history is specific to the write journal. Defined here. -/
def record (init : I → A) (i : I) : List (I × A) → List A
  | [] => [init i] | (j,a)::w => if j=i then a::record init i w else record init i w

/-- **Retaining a subsequence of writes reads the most recent retained value at every cell.**
The cost is the length difference between the whole journal and the retained word.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, reading and writing tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the tape model. The last-retained readout is local. Defined here. -/
def readback (init : I → A) : List (I × A) → I → A
  | [],i => init i | (j,a)::w,i => if j=i then a else readback init w i

/-- **First-occurrence indices in the local records add to the exact global omission budget.**
Only the specified cells are observed. Every requested value must appear in its
record. If so, all writes newer than its first such occurrence must be dropped,
and keeping that occurrence introduces no further constraint on older writes to the
same address. One subsequence realizes the minima simultaneously across addresses.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, reading and writing tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape writes. The constrained omission cost is local. Proved here. -/
theorem budget (init y : I → A) (U : Finset I) (w : List (I × A)) (k : Nat) :
    (∃ v,v.Sublist w ∧ w.length ≤ v.length+k ∧ ∀ i ∈ U,readback init v i=y i) ↔
      (∀ i ∈ U,y i ∈ record init i w) ∧ (∑ i ∈ U,(record init i w).idxOf (y i)) ≤ k := by
  classical
  let price := fun (T : Finset I) (s : List (I × A)) => ∑ i ∈ T,(record init i s).idxOf (y i)
  let ok := fun (T : Finset I) (s : List (I × A)) => ∀ i ∈ T,y i ∈ record init i s
  have facts (T : Finset I) j a (s : List (I × A)) :
      price (T.erase j) ((j,a)::s)=price (T.erase j) s ∧
      (ok (T.erase j) ((j,a)::s) ↔ ok (T.erase j) s) := by
    refine ⟨sum_congr rfl (fun i im => by simp [record,Ne.symm (mem_erase.mp im).1]),?_⟩
    dsimp only [ok]; constructor <;> intro h i im <;>
      simpa [record,Ne.symm (mem_erase.mp im).1] using h i im
  have local' {j} (T : Finset I) (a : A) (s : List (I × A)) (m : j ∈ T) :
      price T ((j,a)::s)=price (T.erase j) s+
        (if a=y j then 0 else (record init j s).idxOf (y j)+1) ∧
      (ok T ((j,a)::s) ↔ ok (T.erase j) s ∧ (a=y j ∨ y j ∈ record init j s)) := by
    have sum := sum_erase_add T (fun i => (record init i ((j,a)::s)).idxOf (y i)) m
    change price (T.erase j) ((j,a)::s)+_=price T ((j,a)::s) at sum
    rw [(facts ..).1] at sum; refine ⟨?_,?_⟩
    · simpa [record,List.idxOf_cons] using sum.symm
    · constructor
      · intro h; refine ⟨(facts ..).2.1 (fun i im => h i (mem_of_mem_erase im)),?_⟩
        simpa [record,eq_comm] using h j m
      · rintro ⟨h,e⟩ i im; by_cases ij : i=j
        · subst i; simpa [record,eq_comm] using e
        · exact (facts ..).2.2 h _ (mem_erase.mpr ⟨ij,im⟩)
  have lower {v s : List (I × A)} (sub : v.Sublist s) (T : Finset I)
      (h : ∀ i ∈ T,readback init v i=y i) :
      ok T s ∧ v.length+price T s ≤ s.length := by
    induction sub generalizing T with
    | slnil =>
      have z i (im : i ∈ T) : init i=y i := h i im
      refine ⟨fun i im => by simp [record,z i im],?_⟩
      change 0+(∑ i ∈ T,(record init i []).idxOf (y i)) ≤ 0
      rw [zero_add,Nat.le_zero]; apply sum_eq_zero; intro i im; simp [record,z i im]
    | @cons l r x sub ih =>
      rcases x with ⟨j,a⟩; obtain ⟨good,le⟩ := ih T h; by_cases jm : j ∈ T
      · have e := sum_erase_add T (fun i => (record init i r).idxOf (y i)) jm
        change price (T.erase j) r+_=price T r at e; obtain ⟨p,c⟩ := local' T a r jm
        refine ⟨c.2 ⟨fun i im => good i (mem_of_mem_erase im),Or.inr (good _ jm)⟩,?_⟩
        rw [p]; split_ifs <;> simp only [List.length_cons] <;> omega
      · simpa only [erase_eq_of_notMem jm,List.length_cons] using
          (show ok (T.erase j) ((j,a)::r) ∧ l.length+price (T.erase j) ((j,a)::r) ≤ r.length+1 from
            ⟨(facts ..).2.2 (by simpa [jm] using good),by
              rw [(facts ..).1]; simpa [jm] using le.trans (Nat.le_succ _)⟩)
    | @cons_cons l r x sub ih =>
      rcases x with ⟨j,a⟩; have tail' : ∀ i ∈ T.erase j,readback init l i=y i := by
        intro i im; simpa [readback,Ne.symm (mem_erase.mp im).1] using h i (mem_of_mem_erase im)
      obtain ⟨good,le⟩ := ih _ tail'; by_cases jm : j ∈ T
      · have aj : a=y j := by simpa [readback] using h j jm
        obtain ⟨p,c⟩ := local' T a r jm
        exact ⟨c.2 ⟨good,Or.inl aj⟩,by rw [p,ite_eq_left aj]; simp only [List.length_cons]; omega⟩
      · rw [←erase_eq_of_notMem jm]; rw [(facts ..).1]
        exact ⟨(facts ..).2.2 good,by simp only [List.length_cons]; omega⟩
  have attain (s : List (I × A)) (T : Finset I) (h : ok T s) : ∃ v,v.Sublist s ∧
      v.length+price T s=s.length ∧ ∀ i ∈ T,readback init v i=y i := by
    induction s generalizing T with
    | nil =>
      have z (i) (im : i ∈ T) : init i=y i := by simpa [record,eq_comm] using h i im
      refine ⟨[],.refl _,?_,fun i im => z i im⟩; simp only [price,List.length_nil,Nat.zero_add]
      apply sum_eq_zero; intro i im; simp [record,z i im]
    | cons x s ih =>
      rcases x with ⟨j,a⟩; by_cases jm : j ∈ T
      · obtain ⟨p,c⟩ := local' T a s jm; obtain ⟨good,e⟩ := c.1 h; by_cases aj : a=y j
        · obtain ⟨v,sub,len,ok'⟩ := ih _ good
          refine ⟨(j,a)::v,sub.cons_cons _,
            by rw [p,ite_eq_left aj]; simp only [List.length_cons]; omega,?_⟩
          intro i im; by_cases ij : i=j
          · subst i; simpa [readback] using aj
          · simpa [readback,Ne.symm ij] using ok' i (mem_erase.mpr ⟨ij,im⟩)
        · have tail' : ok T s := by
            intro i im; by_cases ij : i=j; · subst i; exact e.resolve_left aj
            exact good i (mem_erase.mpr ⟨ij,im⟩)
          obtain ⟨v,sub,len,ok'⟩ := ih _ tail'; refine ⟨v,sub.cons _,?_,ok'⟩
          have eq := sum_erase_add T (fun i => (record init i s).idxOf (y i)) jm
          change price (T.erase j) s+_=price T s at eq; rw [p]; simp [aj]; omega
      · have tail' : ok T s := by simpa [jm] using (facts T j a s).2.1 (by simpa [jm] using h)
        obtain ⟨v,sub,len,ok'⟩ := ih _ tail'; refine ⟨(j,a)::v,sub.cons_cons _,?_,?_⟩
        · have e := (facts T j a s).1; rw [erase_eq_of_notMem jm] at e
          rw [e]; simp only [List.length_cons]; omega
        · intro i im; have ne : j≠i := fun eq => jm (eq ▸ im); simpa [readback,ne] using ok' i im
  constructor
  · rintro ⟨v,sub,le,h⟩; obtain ⟨good,lb⟩ := lower sub U h
    exact ⟨good,by change price U w ≤ k; omega⟩
  · rintro ⟨good,p⟩; obtain ⟨v,sub,len,h⟩ := attain w U good
    exact ⟨v,sub,by change price U w ≤ k at p; omega,h⟩

end DropLog
