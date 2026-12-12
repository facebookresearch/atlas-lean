/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Constant-factor readings and realizable run inventories -/

@[expose] public section
namespace RunInventory

/-- **Each run contributes its number of fitting starts to a constant-factor reading.**
The length argument is positive in the inversion. Positive run lengths and distinct
adjacent labels make this exactly the number of ordinary occurrences in the word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
contiguous factors. This indexed reading is local. Defined here. -/
def windows {A : Type*} [DecidableEq A] (a : A) (k : Nat) : List (A × Nat) → Int
  | [] => 0 | (b,n)::w => (if a=b then ((n+1-k:Nat):Int) else 0)+windows a k w

/-- **A legal run order avoids repeating the previous label at each step.**
An optional preceding label also handles continuation after an already written run.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite words. The continuation constraint is local. Defined here. -/
def Order {A : Type*} : Option A → List (A × Nat) → Prop
  | _,[] => True | p,(a,_)::w => p ≠ some a ∧ Order (some a) w

/-- **Second differences recover every run length, and label counts decide joint orderability.**
Two positive inventories give the same readings precisely when they are permutations.
For a prescribed previous label its population may be no larger than the number of
other runs. Every other label may exceed the others by one. These conditions suffice
simultaneously: greedily place a most frequent label different from the previous one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed factors. The inverse and the simultaneous order test are local. Proved here. -/
theorem invert {A : Type*} [DecidableEq A] (u v : List (A × Nat)) (prev : Option A)
    (pu : ∀ p ∈ u, 0 < p.2) (pv : ∀ p ∈ v, 0 < p.2) :
    ((∀ a k,0<k → windows a k u=windows a k v) ↔ u.Perm v) ∧
      ((∃ w,u.Perm w ∧ Order prev w) ↔ ∀ a,
        2*(u.map Prod.fst).count a ≤ u.length+(if prev=some a then 0 else 1)) := by
  classical
  have second (w : List (A × Nat)) a k :
      windows a k w-2*windows a (k+1) w+windows a (k+2) w=w.count (a,k) := by
    induction w with
    | nil => simp [windows]
    | cons p w ih =>
      rcases p with ⟨b,j⟩; by_cases same : a=b
      · subst b; simp only [windows,ite_true,List.count_cons,beq_iff_eq,Prod.mk.injEq,true_and,
          Nat.cast_add]; by_cases eq : j=k
        · subst j; simp only [ite_true,Nat.cast_one]; omega
        · rw [ite_eq_right eq]; simp only [Nat.cast_zero]; omega
      · have diff : (b,j) ≠ (a,k) := fun e => same (congrArg Prod.fst e).symm
        simp only [windows,ite_eq_right same,zero_add,List.count_cons,beq_iff_eq,ite_eq_right diff,
          Nat.add_zero]; exact ih
  have permute {w z : List (A × Nat)} (p : w.Perm z) a k : windows a k w=windows a k z := by
    induction p with
    | nil => rfl
    | cons x _ ih => cases x; simp [windows,ih]
    | swap x y w => cases x; cases y; simp [windows]; ring
    | trans _ _ l r => exact l.trans r
  let cnt := fun (w : List (A × Nat)) a => (w.map Prod.fst).count a
  let ok := fun (p : Option A) (w : List (A × Nat)) =>
    ∀ a,2*cnt w a ≤ w.length+(if p=some a then 0 else 1)
  have counts {w z : List (A × Nat)} (e : w.Perm z) a : cnt w a=cnt z a :=
    (e.map Prod.fst).count_eq a
  have card (w : List (A × Nat)) {a b} (diff : a≠b) : cnt w a+cnt w b ≤ w.length := by
    induction w with
    | nil => simp [cnt]
    | cons x w ih => by_cases l : x.1=a <;> by_cases r : x.1=b <;> simp_all [cnt] <;> omega
  have need {w : List (A × Nat)} {p} (h : Order p w) : ok p w := by
    induction w generalizing p with
    | nil => intro a; simp [cnt]
    | cons x w ih => rcases x with ⟨b,j⟩; obtain ⟨ne,h⟩ := h; intro a; have q := ih h a
                     by_cases e : b=a <;> by_cases z : p=some a <;> simp_all [cnt] <;> omega
  have make (n) (w : List (A × Nat)) p (size : w.length=n) (bound : ok p w) :
      ∃ z,w.Perm z ∧ Order p z := by
    induction n generalizing w p with
    | zero => have nil := List.length_eq_zero_iff.mp size; subst w; exact ⟨[],.refl _,trivial⟩
    | succ n ih =>
      let choices := w.toFinset.filter (fun b => p ≠ some b.1)
      have ne : choices.Nonempty := by
        by_contra! no
        obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil w (show w≠[] by intro eq; simp [eq] at size)
        have all' (b) (bm : b ∈ w) : p=some b.1 := by
          by_contra deny
          have m : b ∈ choices := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr bm,deny⟩
          simp [no] at m
        have same : ∀ j ∈ w.map Prod.fst,j=x.1 := by
          simpa using fun b (bm : b ∈ w) => Option.some.inj ((all' b bm).symm.trans (all' x xm))
        have h := bound x.1; rw [ite_eq_left (all' x xm)] at h
        have c : cnt w x.1=w.length := by
          simpa [cnt] using (List.count_eq_length.mpr (fun j jm => (same j jm).symm))
        omega
      obtain ⟨b,bm,mx⟩ := Finset.exists_max_image choices (fun x => cnt w x.1) ne
      obtain ⟨mem,first⟩ := Finset.mem_filter.mp bm; have inW := List.mem_toFinset.mp mem
      let tail' := w.erase b; have perm := List.perm_cons_erase inW
      have len : tail'.length=n := by dsimp [tail']; rw [List.length_erase_of_mem inW,size]; omega
      have remain : ok (some b.1) tail' := by
        intro a; have e := counts perm a
        change cnt w a=(b.1::tail'.map Prod.fst).count a at e
        rw [List.count_cons] at e; by_cases ab : a=b.1
        · subst a; have h := bound b.1; simp [first,cnt] at h e ⊢; dsimp [tail'] at *; omega
        · have notSame : b.1 ≠ a := Ne.symm ab
          simp only [beq_iff_eq,notSame,ite_false,Nat.add_zero] at e
          change cnt w a=cnt tail' a at e
          have h := bound a; have comp := card w ab
          by_cases pa : p=some a
          · simp [pa] at h; simp [notSame,len,←e]; omega
          · by_cases am : a ∈ w.map Prod.fst
            · obtain ⟨t,tm,eq⟩ := List.mem_map.mp am; have m : t ∈ choices := Finset.mem_filter.mpr
                ⟨List.mem_toFinset.mpr tm,by simpa [eq] using pa⟩
              have big := mx t m; rw [eq] at big; simp [notSame,len,←e]; omega
            · have z : cnt w a=0 := List.count_eq_zero.mpr am; simp [notSame,len,←e,z]
      obtain ⟨z,q,good⟩ := ih tail' (some b.1) len remain
      exact ⟨b::z,perm.trans (q.cons b),first,good⟩
  constructor
  · constructor
    · intro h; apply List.perm_iff_count.mpr; rintro ⟨a,k⟩; by_cases pos : 0<k
      · have e := second u a k; rw [h _ _ pos,h _ _ (by omega),h _ _ (by omega),second] at e; omega
      · have ku : (a,k) ∉ u := fun m => pos (pu _ m); have kv : (a,k) ∉ v := fun m => pos (pv _ m)
        simp [List.count_eq_zero.mpr ku,List.count_eq_zero.mpr kv]
    · exact fun p a k _ => permute p a k
  · constructor
    · rintro ⟨w,e,h⟩ a; simpa only [←e.length_eq,←counts e] using need h a
    · exact make _ _ _ rfl

end RunInventory
