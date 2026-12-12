/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! # Shortest adjacent exchanges of arbitrary equal-weight binary words -/

@[expose] public section
namespace BitTransport
open Finset

/-- **A binary word is specified by its strictly increasing list of occupied positions.**
Zero positions are the remaining sites. Equal ones are not given identities that may be
exchanged; their ranks in the increasing list provide the canonical correspondence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 10–11, adjacent exchange and sorting, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes binary words and adjacent exchanges. Defined here. -/
def Word (n m : Nat) := {x : Fin m → Nat // StrictMono x ∧ ∀ i,x i<n}

/-- **One legal move changes one ranked position by one and leaves all other positions fixed.**
The requirement that both endpoints are words prevents stepping onto an occupied site
or passing another one. The move is symmetric and preserves the length and weight.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 10–11, adjacent exchange and sorting, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
adjacent exchanges on binary words. Defined here. -/
def Move {n m : Nat} (x y : Word n m) :=
  ∃ i, (x.val i+1=y.val i ∨ y.val i+1=x.val i) ∧ ∀ j,j≠i → x.val j=y.val j

/-- **A path of length $k$ performs exactly $k$ legal unit moves.**
The zero-length path has equal endpoints.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 10–11, adjacent exchange and sorting, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes exchanging neighboring bits. Defined here. -/
inductive Path {n m : Nat} : Nat → Word n m → Word n m → Prop where
  | nil (x) : Path 0 x x | cons {k x y z} : Move x y → Path k y z → Path (k+1) x z

/-- **The ranked displacement sums absolute differences of corresponding one positions.**
It vanishes on two empty words of length zero and on any equal pair of words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 10–11, adjacent exchange and sorting, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the positional model of binary words. Defined here. -/
def distance {n m : Nat} (x y : Word n m) := ∑ i,Nat.dist (x.val i) (y.val i)

/-- **The least adjacent-exchange count is the total displacement of equally ranked ones.**
The starting and target words may be arbitrary equal-weight words of the same length.
The lower bound is attainable, including when there are no ones or no free sites. The
minimum is for individual exchanges of unequal adjacent bits, not simultaneous swaps.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 10–11, adjacent exchange and sorting, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes neighboring exchanges and binary sorting. Proved here. -/
theorem minimum {n m : Nat} (x y : Word n m) :
    IsLeast {k | Path k x y} (distance x y) := by
  classical
  have cut (u v : Word n m) (i : Fin m) : distance u v=
      Nat.dist (u.val i) (v.val i)+∑ j ∈ univ.erase i,Nat.dist (u.val j) (v.val j) :=
    (Finset.add_sum_erase _ _ (mem_univ i)).symm
  have rest (u v t : Word n m) (i : Fin m) (fix : ∀ j,j≠i → u.val j=v.val j) :
      (∑ j ∈ univ.erase i,Nat.dist (u.val j) (t.val j))=
      ∑ j ∈ univ.erase i,Nat.dist (v.val j) (t.val j) := by
    apply sum_congr rfl; intro j hj; rw [fix j (mem_erase.mp hj).1]
  have join {a b c : Word n m} {j k : Nat} (l : Path j a b) (r : Path k b c) : Path (j+k) a c := by
    induction l with
    | nil => simpa using r
    | cons step _ ih => simpa [Nat.add_right_comm] using Path.cons step (ih r)
  have rev {a b : Word n m} {j : Nat} (p : Path j a b) : Path j b a := by
    induction p with
    | nil => exact .nil _
    | cons h _ ih => obtain ⟨i,s,f⟩ := h
                     simpa using join ih (Path.cons ⟨i,s.symm,fun j ne => (f j ne).symm⟩ (.nil _))
  have lower {a b : Word n m} {k : Nat} (p : Path k a b) : distance a b≤k := by
    induction p with
    | nil => simp [distance]
    | @cons k a c b h _ ih =>
      obtain ⟨i,one,fix⟩ := h; rw [cut a b i]; rw [cut c b i] at ih; rw [rest a c b i fix]
      rcases one with e|e <;> simp only [Nat.dist] at * <;> omega
  have sink (a b : Word n m) (le : ∀ i,b.val i≤a.val i) : Path (distance a b) a b := by
    generalize eq : distance a b=k; induction k using Nat.strong_induction_on generalizing a with
    | ind k ih =>
      let S := univ.filter (fun i => b.val i<a.val i)
      by_cases active : S.Nonempty
      · let i := S.min' active; have hi : b.val i<a.val i := (mem_filter.mp (S.min'_mem active)).2
        let v := Function.update a.val i (a.val i-1)
        have vi : v i=a.val i-1 := by simp [v]
        have vj (j) (ne : j≠i) : v j=a.val j := by simp [v,ne]
        have mono : StrictMono v := by
          intro p q pq; by_cases e : q=i
          · subst q; have pi := ne_of_lt pq; rw [vi,vj p pi]
            have no : p ∉ S := fun mem => (not_le_of_gt pq) (S.min'_le p mem)
            have same : a.val p=b.val p := by simp [S] at no; have := le p; omega
            have := b.property.1 pq; omega
          · rw [vj q e]; by_cases hit : p=i
            · subst p; rw [vi]; have := a.property.1 pq; omega
            · rw [vj p hit]; exact a.property.1 pq
        have bounded (j) : v j<n := by
          by_cases h : j=i
          · subst j; rw [vi]; have := a.property.2 i; omega
          · rw [vj j h]; exact a.property.2 j
        let c : Word n m := ⟨v,mono,bounded⟩
        have fix (j) (ne : j≠i) : a.val j=c.val j := (vj _ ne).symm
        have atI : c.val i=a.val i-1 := vi
        have small : distance c b+1=distance a b := by
          rw [cut c b i,cut a b i,rest a c b i fix,atI]; simp only [Nat.dist]; omega
        have cb : ∀ j,b.val j≤c.val j := by intro j; by_cases e : j=i <;> grind
        have tail := ih (distance c b) (by omega) c cb rfl
        have step : Move a c := ⟨i,Or.inr (by omega),fix⟩
        simpa [small,eq] using Path.cons step tail
      · have same : a=b := by
          apply Subtype.ext; funext i; have no : i ∉ S := fun m => active ⟨_,m⟩
          simp [S] at no; have := le i; omega
        subst b; have z : distance a a=0 := by simp [distance]
        rw [←eq,z]; exact .nil _
  let z : Word n m := ⟨fun i => min (x.val i) (y.val i),by
    intro i j h; change min _ _ < min _ _; have := x.property.1 h; have := y.property.1 h; omega,
    fun i => lt_of_le_of_lt (min_le_left ..) (x.property.2 i)⟩
  have l := sink x z (fun i => min_le_left ..); have r := rev (sink y z (fun i => min_le_right ..))
  have mass : distance x z+distance y z=distance x y := by
    unfold distance; rw [←sum_add_distrib]; apply sum_congr rfl; intro i _
    dsimp [z,Nat.dist]; omega
  exact ⟨mass ▸ join l r,fun _ h => lower h⟩

end BitTransport
