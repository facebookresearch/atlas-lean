/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Tight spacing of many overlapping occurrences of one pattern -/

@[expose] public section
namespace RepeatPack

/-- **A shift is a period if letters agree everywhere that they overlap their translates.**
For a nonempty word its full length is a positive period. The shift need not divide the
length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
words indexed by their letter positions. Defined here. -/
def Period {A : Type*} {m : Nat} (p : Fin m → A) (d : Nat) :=
  ∀ i j : Fin m,i.val+d=j.val → p i=p j

/-- **An occurrence start locates the entire pattern inside the named finite prefix of a text.**
Only positions before $N$ are used. Two distinct starts count separately even if their
copies share positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
contiguous substrings and positions. Defined here. -/
def At {A : Type*} {m : Nat} (p : Fin m → A) (text : Nat → A) (N s : Nat) :=
  s + m ≤ N ∧ ∀ i : Fin m,text (s+i.val)=p i

/-- **The least positive period gives the exact minimum length for a prescribed occurrence count.**
For a nonempty pattern of length $m$ with least positive period $d$, a host with at least
$k+1$ distinct starts has length at least $m+kd$. One periodic extension attains this
length. In any host attaining it, every increasing enumeration of $k+1$ starts is forced
to be $0,d,2d,\ldots,kd$; only the finite host prefix is relevant.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed factors of words. Proved here. -/
theorem packing {A : Type*} {m : Nat} (p : Fin m → A) (pos : 0 < m) (k : Nat) :
    ∃ d,IsLeast {v | 0<v ∧ Period p v} d ∧
      IsLeast {N | ∃ text : Nat → A,∃ s : Fin (k+1) → Nat,StrictMono s ∧ ∀ i,At p text N (s i)}
        (m+k*d) ∧
      ∀ text (s : Fin (k+1) → Nat),StrictMono s → (∀ i,At p text (m+k*d) (s i)) →
        ∀ i,s i=i.val*d := by
  classical
  have full : Period p m := by intro i j eq; have := j.isLt; omega
  let prop := fun d => 0<d ∧ Period p d; have existsD : ∃ d,prop d := ⟨m,pos,full⟩
  let d := Nat.find existsD; obtain ⟨pd,per⟩ := Nat.find_spec existsD
  have dm : d≤m := Nat.find_min' existsD ⟨pos,full⟩
  have least (v) (h : 0<v ∧ Period p v) : d≤v := Nat.find_min' existsD h
  have gap (text : Nat → A) (N a b) (lt : a<b) (ha : At p text N a) (hb : At p text N b) :
      d≤b-a := by
    apply least; refine ⟨by omega,?_⟩; intro i j diff
    have eq : b+i.val=a+j.val := by omega
    exact (hb.2 i).symm.trans ((congrArg text eq).trans (ha.2 j))
  have march (text : Nat → A) (N) (s : Fin (k+1) → Nat) (inc : StrictMono s)
      (yes : ∀ i,At p text N (s i)) (i j : Fin (k+1)) (ij : i≤j) : s i+(j.val-i.val)*d≤s j := by
    generalize len : j.val-i.val=h; induction h generalizing j with
    | zero => have e : i=j := Fin.ext (by omega); subst j; simp
    | succ h ih => let u : Fin (k+1) := ⟨j.val-1,by omega⟩
                   have uv : u.val+1=j.val := by dsimp [u]; omega
                   have lo : i≤u := by change i.val≤u.val; omega
                   have reach := ih u lo (by omega); have lt : u<j := by change u.val<j.val; omega
                   have step := gap text N _ _ (inc lt) (yes u) (yes j)
                   rw [Nat.succ_mul]; omega
  let text (i : Nat) := p ⟨i%d,(Nat.mod_lt _ pd).trans_le dm⟩
  have spell (i : Fin m) : text i.val=p i := by
    induction h : i.val using Nat.strong_induction_on generalizing i with
    | ind n ih => by_cases lt : n<d
                  · apply congrArg p; apply Fin.ext; exact (Nat.mod_eq_of_lt lt).trans h.symm
                  · let j : Fin m := ⟨n-d,by have := i.isLt; omega⟩
                    have diff : j.val+d=i.val := by dsimp [j]; omega
                    have mod : i.val%d=j.val%d := by rw [←diff,Nat.add_mod_right]
                    have same : text i.val=text j.val := congrArg p (Fin.ext mod)
                    rw [←h]
                    exact same.trans ((ih _ (by dsimp [j]; omega) j rfl).trans (per j i diff))
  refine ⟨d,⟨⟨pd,per⟩,fun v h => least v h⟩,⟨?_,?_⟩,?_⟩
  · refine ⟨text,(fun i => i.val*d),fun i j lt => Nat.mul_lt_mul_of_pos_right lt pd,?_⟩
    intro i; have le : i.val≤k := by omega
    have bound := Nat.mul_le_mul_right d le
    refine ⟨by change i.val*d+m≤m+k*d; omega,?_⟩; intro j
    have mod : (i.val*d+j.val)%d=j.val%d := by simp
    exact (congrArg p (Fin.ext mod)).trans (spell j)
  · rintro N ⟨z,s,inc,ok⟩; have h := march z N s inc ok 0 (Fin.last k) (Fin.zero_le _)
    have bound := (ok (Fin.last k)).1; simp at h; omega
  · intro z s inc ok i; have a := march z _ s inc ok 0 i (Fin.zero_le _)
    have b := march z _ s inc ok i (Fin.last k) (Fin.le_last _); have bound := (ok (Fin.last k)).1
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_last] at a b
    have sum : i.val*d+(k-i.val)*d=k*d := by rw [←Nat.add_mul]; congr 1; omega
    omega

end RepeatPack
