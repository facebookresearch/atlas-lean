/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Tied local branching probabilities on an observed binary parse -/

@[expose] public section
namespace SharedFork
open Finset

/-- **A binary parse carries a mass at each leaf and a shared parameter name at each fork.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the ordered parse shape. Masses and parameter names are local. Defined here. -/
inductive Tree (I : Type*) where
  | leaf (w : Rat) | fork (i : I) (l r : Tree I)

/-- **Subtree mass adds the terminal observations below the current node.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
terminal occurrences. The mass tally is local. Defined here. -/
def mass {I : Type*} : Tree I → Rat
  | .leaf w => w | .fork _ l r => mass l+mass r

/-- **Matching a tree with shared left coefficients.** At a fork labelled $i$ the incoming mass
$v$ is split into the weights $v\,p_i$ and $v(1-p_i)$ on the two ordered branches, and every
resulting terminal mass must equal its recorded target. The masses and coefficients are arbitrary
rationals; reading this as sampling, with $p_i$ the probability of the left branch, requires a
nonnegative incoming mass and a table with values in $[0,1]$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary branching. This sampling semantics is local. Defined here. -/
def Matches {I : Type*} (p : I → Rat) (v : Rat) : Tree I → Prop
  | .leaf w => v=w | .fork i l r => Matches p (v*p i) l ∧ Matches p (v*(1-p i)) r

/-- **An occurrence of nonzero total mass contributes its observed left fraction.**
The pairs in the inventory retain their parameter names. A subtree of total mass zero adds no
constraint at its own root. Under the nonnegativity assumption of `fit`, nonzero total mass is
the same as positive total mass.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
parse forks. This conditional inventory is local. Defined here. -/
def evidence {I : Type*} [DecidableEq I] : Tree I → Finset (I × Rat)
  | .leaf _ => ∅ | .fork i l r =>
    let E := evidence l ∪ evidence r
    if mass l+mass r=0 then E else insert (i,mass l/(mass l+mass r)) E

/-- **Shared splits fit exactly when all positive occurrences of each name demand one fraction.**
Assume nonnegative terminal demands of total one. The observations specify every
visited parameter uniquely; every unused parameter is free throughout the unit
interval. This includes forks under a zero-mass branch even if their labels occur
elsewhere: only their positive occurrences constrain the common parameter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the parse shape. The tied-parameter characterization is local. Proved here. -/
theorem fit {I : Type*} [DecidableEq I] (T : Tree I) :
    let nonneg : Tree I → Prop := Tree.rec (fun w => 0 ≤ w) (fun _ _ _ a b => a ∧ b)
    let valid := fun p : I → Rat => ∀ i,0 ≤ p i ∧ p i ≤ 1
    nonneg T → mass T=1 →
      (∀ p,Matches p 1 T ↔ ∀ e ∈ evidence T,p e.1=e.2) ∧
      ((∃ p,valid p ∧ Matches p 1 T) ↔ ∀ i a b,(i,a) ∈ evidence T → (i,b) ∈ evidence T → a=b) ∧
      ∀ p,valid p → Matches p 1 T → ∀ i v,0 ≤ v → v ≤ 1 →
        (valid (Function.update p i v) ∧ Matches (Function.update p i v) 1 T ↔
          ∀ z,(i,z) ∈ evidence T → z=v) := by
  classical
  intro nonneg valid nn one
  have positive (S : Tree I) (n : nonneg S) : 0 ≤ mass S := by
    induction S with | leaf => exact n | fork i l r a b => exact add_nonneg (a n.1) (b n.2)
  have characterize (S : Tree I) (n : nonneg S) (p : I → Rat) (v : Rat) :
      Matches p v S ↔ v=mass S ∧ ∀ e ∈ evidence S,p e.1=e.2 := by
    induction S generalizing v with
    | leaf w => simp [Matches,mass,evidence]
    | fork i l r il ir =>
      have l0 := positive l n.1; have r0 := positive r n.2
      rw [Matches,il n.1,ir n.2]; dsimp only [mass,evidence]
      by_cases dead : mass l+mass r=0
      · have a : mass l=0 := by linarith
        have b : mass r=0 := by linarith
        rw [ite_eq_left dead,forall_mem_union,dead,a,b]; constructor
        · rintro ⟨⟨h,s⟩,⟨g,t⟩⟩; exact ⟨by nlinarith,s,t⟩
        · rintro ⟨rfl,s,t⟩; simp only [zero_mul,true_and]; exact ⟨s,t⟩
      · simp only [ite_eq_right dead,forall_mem_insert,forall_mem_union]
        constructor
        · rintro ⟨⟨h,s⟩,⟨g,t⟩⟩; have total : v=mass l+mass r := by nlinarith
          exact ⟨total,(eq_div_iff dead).2 (by rw [←total,mul_comm]; exact h),s,t⟩
        · rintro ⟨rfl,e,s,t⟩; have eq := (eq_div_iff dead).1 e
          exact ⟨⟨by nlinarith,s⟩,by nlinarith,t⟩
  have law p : Matches p 1 T ↔ ∀ e ∈ evidence T,p e.1=e.2 := by rw [characterize T nn,one]; simp
  have range (S : Tree I) (n : nonneg S) : ∀ e ∈ evidence S,0 ≤ e.2 ∧ e.2 ≤ 1 := by
    induction S with
    | leaf => simp [evidence]
    | fork i l r il ir =>
      have l0 := positive l n.1; have r0 := positive r n.2
      dsimp only [evidence]; split_ifs with dead
      · exact forall_mem_union.mpr ⟨il n.1,ir n.2⟩
      · rw [forall_mem_insert,forall_mem_union]; have pos : 0 < mass l+mass r := by grind
        exact ⟨⟨div_nonneg l0 pos.le,(div_le_one pos).2 (by linarith)⟩,il n.1,ir n.2⟩
  refine ⟨law,⟨?_,?_⟩,?_⟩
  · rintro ⟨p,_,h⟩ i a b ma mb
    have x := (law p).1 h _ ma; have y := (law p).1 h _ mb; exact x.symm.trans y
  · intro agree; let p := fun i => if h : ∃ z,(i,z) ∈ evidence T then h.choose else 0
    refine ⟨p,?_,(law _).2 ?_⟩
    · intro i; dsimp only [p]; split_ifs with h; · exact range T nn _ h.choose_spec
      norm_num
    · rintro ⟨i,z⟩ m; have h : ∃ y,(i,y) ∈ evidence T := ⟨z,m⟩
      simp only [p,dite_eq_left h]; exact agree _ _ _ h.choose_spec m
  · intro p vp h i v v0 v1; rw [law]; constructor
    · rintro ⟨_, eq⟩ z m; simpa using (eq (i,z) m).symm
    · intro fit'; refine ⟨?_, ?_⟩
      · intro j; by_cases same : j=i
        · subst j; simpa using And.intro v0 v1
        · simpa [Function.update_of_ne same] using vp j
      · rintro ⟨j,z⟩ m; by_cases same : j=i
        · subst j; simpa using (fit' z m).symm
        · simpa [Function.update_of_ne same] using (law _).1 h (j,z) m

end SharedFork
