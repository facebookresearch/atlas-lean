/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # Scanning for triangles at their largest numbered vertex -/

@[expose] public section
namespace TriangleScan

private def pairs : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => pairs k ++ (List.range k).map (fun i => (i,k))
private theorem pairMem (p : Nat × Nat) (k : Nat) : p ∈ pairs k ↔ p.1 < p.2 ∧ p.2 < k := by
  obtain ⟨a,b⟩ := p; induction k with
  | zero => simp [pairs]
  | succ k ih => simp [pairs,ih]; omega
private theorem pairLen (k : Nat) : (pairs k).length = k.choose 2 := by
  induction k with | zero => rfl | succ k ih => simp [pairs,ih,Nat.choose_succ_succ]; omega
private theorem pairND (k : Nat) : (pairs k).Nodup := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    apply List.Nodup.append ih ((List.nodup_range).map (fun _ _ h => congrArg Prod.fst h))
    intro p hp hm; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm; exact (pairMem _ _ |>.mp hp).2.false

/-- **Visit each possible triangle once when its largest vertex arrives.**
The scan extends from $k$ to $k+1$ vertices by pairing vertex $k$ with each strictly
increasing pair below it. Candidates are ordered triples, not six labeled versions of a
single triangle. The first two stages naturally emit nothing.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 16(b), p. 34,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the enumeration scheme used
here for the triangle-freeness exercise. -/
@[no_expose] def candidates : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | k+1 => candidates k ++ (pairs k).map fun p => (p.1,p.2,k)

/-- **Report precisely the candidates whose three queried edges are present.**
Supply a Boolean adjacency test. On a simple undirected graph its three calls suffice for
a positively detected triangle; the proof does not inspect the reverse edge orientations.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 16(b), p. 34,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks to decide
triangle-freeness; this version returns all witnesses. -/
def report (edge : Nat → Nat → Bool) (k : Nat) :=
  (candidates k).filter fun (i,j,l) => edge i j && edge i l && edge j l

private theorem cm (t : Nat × Nat × Nat) (n : Nat) : t ∈ candidates n ↔
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n := by
  obtain ⟨i,j,l⟩ := t; induction n with
  | zero => simp [candidates]
  | succ k ih => simp [candidates,ih,pairMem,Prod.exists]; omega

/-- **The triangle list is duplicate-free and the scan tests exactly the binomial count.**
Among $n$ numbered vertices exactly $\binom n3$ candidates are formed, before testing edges.
Each increasing triple occurs in the result exactly when all three of its required edges
are present. Thus an empty result decides triangle-freeness for a simple undirected input,
without assumptions on vertex degrees or on the order in which edges are stored.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 16(b), p. 34,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves correctness and a candidate
bound, not an encoding-level machine runtime. -/
theorem census (edge : Nat → Nat → Bool) (n : Nat) :
    (candidates n).length = n.choose 3 ∧ (report edge n).Nodup ∧ ∀ i j k,
    (i,j,k) ∈ report edge n ↔ i<j ∧ j<k ∧ k<n ∧ edge i j ∧ edge i k ∧ edge j k := by
  have len : (candidates n).length = n.choose 3 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [candidates,ih,pairLen,Nat.choose_succ_succ]; omega
  have nd : (candidates n).Nodup := by
    clear len
    induction n with
    | zero => simp [candidates]
    | succ n ih =>
      have inj : Function.Injective (fun p : Nat × Nat => (p.1,p.2,n)) := by
        rintro ⟨i,j⟩ ⟨x,y⟩ e; simpa using e
      apply List.Nodup.append ih ((pairND n).map inj)
      intro t ht hm; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm; exact (cm _ _ |>.mp ht).2.2.false
  refine ⟨len,nd.filter _,?_⟩; intro i j k; simp [report,cm,and_assoc]

end TriangleScan
