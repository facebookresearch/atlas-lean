/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Differences of subset sums on two ordered masks -/

@[expose] public section
namespace PairDifference

/-- **List one subset sum per binary mask on the input positions.**
Weights may be negative, zero or repeated. Equal sums from different positions remain
separate entries, and the empty input has one zero sum.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, Subset Sum, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies subset-sum
certificates. Defined here. -/
def sums : List Int → List Int
  | [] => [0] | a::s => sums s ++ (sums s).map (a+·)

/-- **Count ordered pairs with left entry minus right entry equal to a specified integer.**
Each occurrence in either input list has its own index. This counts even the diagonal
pairs when the two lists are the same and the requested difference is zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, Subset Sum, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies subset-sum
certificates. Defined here. -/
def pairs (l r : List Int) (d : Int) := (l.map (fun x => r.count (x-d))).sum

/-- **Record the imbalance and the number of neutral positions of every signed support.**
The three choices at each position are left-only, right-only and neutral. A neutral
position can be absent on both masks or present on both; it has two realizations.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, Subset Sum, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies subset-sum
certificates. Defined here. -/
def signs : List Int → List (Int × Nat)
  | [] => [(0,0)]
  | a::s => (signs s).map (fun (d,n) => (a+d,n)) ++ (signs s).map (fun (d,n) => (d-a,n)) ++
      (signs s).map (fun (d,n) => (d,n+1))

/-- **Compute the difference histogram of ordered witnesses without enumerating the masks.**
A neutral coordinate carries weight two. At the empty list only difference zero occurs,
with multiplicity one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, Subset Sum, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies subset-sum
certificates. Defined here. -/
def counts : List Int → Int → Nat
  | [],d => if d=0 then 1 else 0
  | a::s,d => counts s (d-a)+counts s (d+a)+2*counts s d

/-- **Each signed disagreement contributes two to the power of its number of neutral positions.**
For every requested difference the recurrence equals both the pair count on the subset
sum list and the sum of these signed-support multiplicities. At difference zero exactly
$2^n$ pairs on an input of length $n$ are a mask paired with itself. The remaining pairs
are the ordered collisions of different position masks.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, Subset Sum, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies subset-sum
certificates. Proved here. -/
theorem census (s : List Int) (d : Int) :
    counts s d=pairs (sums s) (sums s) d ∧
    counts s d=((signs s).map (fun (v,n) => if v=d then 2^n else 0)).sum ∧
    (sums s).length=2^s.length ∧ 2^s.length≤counts s 0 := by
  have shift (l : List Int) (a x : Int) : (l.map (a+·)).count x=l.count (x-a) := by
    induction l with | nil => simp | cons b l ih => simp [List.count_cons,ih]; grind
  have cat (l r t : List Int) (k : Int) : pairs l (r++t) k=pairs l r k+pairs l t k := by
    induction l with | nil => simp [pairs] | cons a l ih => simp_all [pairs]; omega
  have hist (w : List Int) (z : Int) : counts w z=pairs (sums w) (sums w) z := by
    induction w generalizing z with
    | nil => by_cases e : z=0 <;> simp [counts,sums,pairs,e,List.count_cons]
    | cons a w ih =>
      have left (l r : List Int) (k : Int) : pairs (l.map (a+·)) r k=pairs l r (k-a) := by
        simp only [pairs,List.map_map,Function.comp_def]; congr 2; funext x; congr 1; ring
      have right (l r : List Int) (k : Int) : pairs l (r.map (a+·)) k=pairs l r (k+a) := by
        simp only [pairs,shift]; congr 2; funext x; congr 1; ring
      have append (l r u : List Int) (k : Int) : pairs (l++r) u k=pairs l u k+pairs r u k := by
        simp [pairs]
      simp only [counts,ih,sums,append,cat,left,right]; simp; omega
  have weighted (w : List Int) (z : Int) : counts w z=
      ((signs w).map (fun (v,n) => if v=z then 2^n else 0)).sum := by
    induction w generalizing z with
    | nil => by_cases e : z=0 <;> simp [counts,signs,e,eq_comm]
    | cons a w ih =>
      simp only [counts,ih,signs,List.map_append,List.sum_append,List.map_map,Function.comp_def]
      generalize signs w=L; induction L with
      | nil => simp
      | cons p L ind => obtain ⟨v,n⟩ := p
                        simp only [List.map_cons,List.sum_cons] at *
                        have le : a+v=z ↔ v=z-a := by omega
                        have ri : v-a=z ↔ v=z+a := by omega
                        have pw := pow_succ 2 n
                        simp only [le,ri]; split_ifs <;> omega
  have sz (w : List Int) : (sums w).length=2^w.length := by
    induction w <;> simp_all [sums,pow_succ]; omega
  have diag (w : List Int) : 2^w.length≤counts w 0 := by
    induction w with
    | nil => decide
    | cons a w ih => simp only [counts,List.length_cons,pow_succ]; omega
  exact ⟨hist ..,weighted ..,sz _,diag _⟩

/-- **Count only pairs that make at least one different inclusion decision.**
A left-only or right-only choice already makes the pair distinct. If the choices agree,
the remaining masks must differ. The empty input has no distinct pair.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, Subset Sum, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies subset-sum
certificates. Defined here. -/
def distinctPairs : List Int → Int → Nat
  | [],_ => 0
  | a::s,d => counts s (d-a)+counts s (d+a)+2*distinctPairs s d

/-- **Removing the diagonal changes only the zero bin of the difference census.**
At zero difference the distinct-pair count plus the number of position masks is the full
collision count. Every nonzero-difference bin already contains only distinct masks.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, Subset Sum, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies subset-sum
certificates. Proved here. -/
theorem diagonal (s : List Int) (d : Int) :
    counts s d=distinctPairs s d + if d=0 then 2^s.length else 0 := by
  induction s with
  | nil => by_cases e : d=0 <;> simp [counts,distinctPairs,e]
  | cons a s ih =>
    simp only [counts,distinctPairs,List.length_cons,pow_succ]; split_ifs at * <;> omega

end PairDifference
