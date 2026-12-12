/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # First disagreement under coordinate comparison in random order -/

@[expose] public section
namespace DisagreementScan

/-- **A comparison pattern records agreement by false and disagreement by true.**
The two parameters are the remaining numbers of agreements and disagreements. All legal
orders of these flags occur once, regardless of the names of the coordinates.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.2.1, equality as the running example, p. 222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines the equality
problem. Defined here. -/
def orders : Nat → Nat → List (List Bool)
  | 0,d => [List.replicate d true] | m+1,0 => [List.replicate (m+1) false]
  | m+1,d+1 => (orders m (d+1)).map (false::·) ++ (orders (m+1) d).map (true::·)

/-- **Count the probes through the first mismatch, or through the end when all agree.**
The mismatching position itself costs one comparison. The empty input costs zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.2.1, equality as the running example, p. 222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines the equality
problem. Defined here. -/
def probes : List Bool → Nat
  | [] => 0 | true::_ => 1 | false::w => probes w+1

/-- **The flag orders contain exactly the words with the required numbers of each bit.**
This includes the boundary with no disagreements and the empty comparison order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.2.1, equality as the running example, p. 222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines the equality
problem. Proved here. -/
theorem mem_orders (m d : Nat) (s : List Bool) :
    s ∈ orders m d ↔ s.count false=m ∧ s.count true=d := by
  have pure' (w : List Bool) (a : Bool) (n : Nat) :
      w=List.replicate n a ↔ w.count a=n ∧ w.count (!a)=0 := by
    induction w generalizing n with
    | nil => cases n <;> simp
    | cons c w ih => cases a <;> cases c <;> cases n <;> simp_all [List.replicate_succ]
  induction m,d using orders.induct generalizing s with
  | case1 d => simp [orders,pure',and_comm]
  | case2 m => simp [orders,pure']
  | case3 m d ih jh => cases s with
    | nil => simp [orders]
    | cons b s => cases b <;> simp [orders,ih,jh]

/-- **The first-mismatch distribution and its mean depend only on the two populations.**
With $m$ agreements and $d+1$ disagreements, a first mismatch after $k≤m$ agreements
occurs on $\binom{m-k+d}{d}$ flag patterns. The mean number of probes for uniformly
ordered flags is $(m+d+2)/(d+2)$. The displayed identity clears the denominator. If there
is no mismatch, the separate all-false pattern always needs all $m$ probes. A uniform
coordinate order induces uniform flags: each pattern permits the agreement coordinates
and the disagreement coordinates in independent orders.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.2.1, equality as the running example, p. 222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines the equality
problem. Proved here. -/
theorem clock (m d k : Nat) :
    let rows := orders m (d+1)
    rows.Nodup ∧ rows.length=(m+d+1).choose (d+1) ∧
    ((rows.map probes).count (k+1)=if k≤m then (m-k+d).choose d else 0) ∧
    (d+2)*(rows.map probes).sum=(m+d+2)*rows.length ∧
    (orders m 0).map probes=[m] := by
  have size (a b : Nat) : (orders a b).Nodup ∧ (orders a b).length=(a+b).choose b := by
    induction a,b using orders.induct with
    | case1 b => simp [orders]
    | case2 a => simp [orders]
    | case3 a b ih jh =>
      refine ⟨by simp [orders,List.nodup_append,List.Nodup.map List.cons_injective,ih.1,jh.1],?_⟩
      simp only [orders,List.length_append,List.length_map,ih.2,jh.2]
      rw [show a+1+b=a+(b+1) by omega,show a+1+(b+1)=(a+(b+1))+1 by omega]
      rw [Nat.add_comm]; exact (Nat.choose_succ_succ (a+(b+1)) b).symm
  have pos (a b : Nat) (u : List Bool) (mem : u ∈ orders a (b+1)) : 0<probes u := by
    cases u with
    | nil => have h := (mem_orders ..).1 mem; simp at h
    | cons b v => cases b <;> simp [probes]
  have dist (a j : Nat) : (((orders a (d+1)).map probes).count (j+1))=
      (if j≤a then (a-j+d).choose d else 0) := by
    induction a generalizing j with
    | zero => cases j <;> simp [orders,List.replicate_succ,probes]
    | succ a ih =>
      have shifted (xs : List (List Bool)) :
          ((xs.map (fun x => probes x+1)).count (j+1))=(xs.map probes).count j := by
        induction xs <;> simp_all [List.count_cons]
      simp only [orders,List.map_append,List.map_map,Function.comp_def,
        probes,List.count_append,shifted]
      cases j with
      | zero => have no : 0 ∉ (orders a (d+1)).map probes := by
                  intro hit; obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
                  have := pos a d v hv; omega
                simp [List.count_eq_zero_of_not_mem no,(size ..).2]
      | succ j => by_cases good : j≤a <;> simp [ih,good,Nat.add_assoc,List.count_replicate]
  have total (a : Nat) : (((orders a (d+1)).map probes).sum)=(a+d+2).choose (d+2) := by
    induction a with
    | zero => simp [orders,List.replicate_succ,probes]
    | succ a ih =>
      have add (xs : List (List Bool)) :
          (xs.map (fun x => probes x+1)).sum=(xs.map probes).sum+xs.length := by
        induction xs <;> simp_all; omega
      simp only [orders,List.map_append,List.map_map,Function.comp_def,
        probes,List.sum_append,add,ih]
      have ones (l : List (List Bool)) : (l.map (fun _ => (1:Nat))).sum=l.length := by
        induction l <;> simp_all; omega
      rw [ones,(size ..).2,(size ..).2]
      have e₁ := Nat.choose_succ_succ (a+d+2) (d+1)
      have e₂ := Nat.choose_succ_succ (a+d+1) d
      simp only [Nat.succ_eq_add_one] at e₁ e₂
      rw [show a+1+d+2=a+d+2+1 by omega,e₁]
      rw [show a+1+d=a+d+1 by omega,show a+(d+1)=a+d+1 by omega]
      change (a+d+2).choose (d+2)+_+_=(a+d+2).choose (d+1)+(a+d+2).choose (d+2)
      change (a+d+2).choose (d+1)=(a+d+1).choose d+(a+d+1).choose (d+1) at e₂
      rw [e₂]; omega
  have plain (a : Nat) : probes (List.replicate a false)=a := by
    induction a <;> simp_all [List.replicate_succ,probes]
  dsimp only; refine ⟨(size ..).1,by simpa [Nat.add_assoc] using (size m (d+1)).2,dist ..,?_,?_⟩
  · rw [total,(size ..).2]
    simpa [Nat.mul_comm,Nat.add_assoc] using (Nat.add_one_mul_choose_eq (m+d+1) (d+1)).symm
  · cases m <;> simp [orders,plain,probes,List.replicate_succ]

/-- **Uniformly permuting concrete coordinates gives equal mass to equal-size mismatch patterns.**
For a finite index set, let $D$ be the positions where two fixed inputs differ. An order
is a permutation, and the mismatch occurs at position $i$ when the permuted coordinate
belongs to $D$. Any two candidate position sets of the same size have equally many orders
realizing them. This includes zero fibers when their size differs from that of $D$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.2.1, equality as the running example, p. 222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines the equality
problem. Proved here. -/
theorem positionFibers {I : Type*} [Finite I] (D S T : Finset I)
    (size : S.card = T.card) :
    Nat.card {p : Equiv.Perm I // ∀ i, i ∈ S ↔ p i ∈ D}=
      Nat.card {p : Equiv.Perm I // ∀ i, i ∈ T ↔ p i ∈ D} := by
  classical
  let _ := Fintype.ofFinite I
  let left : S ≃ T := Finset.equivOfCardEq size
  let right : {i : I // i ∉ S} ≃ {i : I // i ∉ T} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl,size])
  let shift := Equiv.subtypeCongr left right
  have preserve (i : I) : i ∈ S ↔ shift i ∈ T := by
    by_cases h : i ∈ S
    · have e : shift i=left ⟨i,h⟩ := by
        simp [shift,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos h]
      simp [h,e]
    · have e : shift i=right ⟨i,h⟩ := by
        simp [shift,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg h]
      simpa [h,e] using (right ⟨i,h⟩).property
  let back (i : I) : i ∈ T ↔ shift.symm i ∈ S := by simpa using (preserve (shift.symm i)).symm
  apply Nat.card_congr
  exact {
    toFun := fun p => ⟨shift.symm.trans p.val,fun i => (back i).trans (p.property _)⟩
    invFun := fun p => ⟨shift.trans p.val,fun i => (preserve i).trans (p.property _)⟩
    left_inv := fun p => by apply Subtype.ext; ext i; simp
    right_inv := fun p => by apply Subtype.ext; ext i; simp }

end DisagreementScan
