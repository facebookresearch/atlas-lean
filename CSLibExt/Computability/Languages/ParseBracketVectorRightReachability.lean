/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Directed reassociation in right-endpoint coordinates -/

@[expose] public section
namespace RightBracket
open Finset

/-- **An inorder fork owns a closed interval to its right that contains every nested endpoint.**
The array records the rightmost fork index below each fork. Indices start at zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary forks. The endpoint conditions are local. Defined here. -/
def Valid (n : Nat) (r : Nat → Nat) := (∀ i < n,i ≤ r i ∧ r i < n) ∧
  ∀ i < n,∀ j,i ≤ j → j ≤ r i → r j ≤ r i

/-- **An actual binary bracketing splits its interval at its root fork.**
The left and right ranges exclude that fork. An empty range contains only a leaf.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parse shapes. This indexed representation is local. Defined here. -/
inductive Shape (r : Nat → Nat) : Nat → Nat → Prop
  | leaf (i) : Shape r i i
  | fork {a i b} : a ≤ i → i < b → r i+1=b → Shape r a i → Shape r (i+1) b → Shape r a b

/-- **A right reassociation extends one fork through its immediate right neighbor's subtree.**
If its current rightmost index is $e$, the extension takes the right endpoint at
$e+1$. The destination must still be a nested bracketing: an intervening ancestor
cannot be crossed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered parse shapes. The directed endpoint move is local. Defined here. -/
def Rise (n : Nat) (r s : Nat → Nat) := Valid n s ∧
  ∃ i < n,r i+1<n ∧ s=Function.update r i (r (r i+1))

/-- **Directed endpoint moves reach exactly the bracketings with pointwise larger endpoints.**
Every nested vector can be realized by splitting each range at the first fork whose
right endpoint reaches its end. For reachability the first deficient entry always
admits a legal extension without overshooting the target. Entries beyond the given
range are irrelevant and are held fixed in both vectors.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary parses. The construction and directed reachability test are local. Proved here. -/
theorem reach (n : Nat) (r t : Nat → Nat) (vr : Valid n r) (vt : Valid n t)
    (outside : ∀ i, n ≤ i → r i = t i) :
    Shape r 0 n ∧ (Relation.ReflTransGen (Rise n) r t ↔ ∀ i < n,r i ≤ t i) := by
  classical
  have build (d a b : Nat) (len : b-a=d) (ab : a ≤ b) (bn : b ≤ n)
      (cap : ∀ i,a ≤ i → i<b → r i<b) : Shape r a b := by
    induction d using Nat.strong_induction_on generalizing a b with | ind d ih =>
      by_cases eq : a=b; · subst b; exact .leaf _
      let P := fun j => a ≤ j ∧ j<b ∧ r j+1=b
      have hit : ∃ j,P j := by
        have h := (vr.1 (b-1) (by omega)).1; have k := cap (b-1) (by omega) (by omega)
        exact ⟨b-1,by dsimp [P]; omega⟩
      let j := Nat.find hit; have found : P j := Nat.find_spec hit
      obtain ⟨aj,jb,end'⟩ := found; change r j+1=b at end'
      apply Shape.fork aj jb end'
      · apply ih (j-a) (by omega) a j rfl aj (by omega); intro i ai ij
        by_contra! cross; have a := vr.2 i (by omega) j (by omega) cross
        have q := cap i ai (by omega); exact Nat.find_min hit ij ⟨ai,by omega,by omega⟩
      · apply ih (b-(j+1)) (by omega) (j+1) b rfl (by omega) bn
        exact fun i h k => cap _ (by omega) k
  refine ⟨build n 0 n (by omega) (by omega) le_rfl (fun i _ h => (vr.1 _ h).2),?_⟩
  constructor
  · intro path; clear vt outside
    have step {v w} (ok : Valid n v) (m : Rise n v w) : ∀ i < n,v i ≤ w i := by
      obtain ⟨_,j,_,h,rfl⟩ := m; intro i _; by_cases eq : i=j
      · subst i; simp; have := (ok.1 _ h).1; omega
      · simp [Function.update_of_ne eq]
    have all' : Valid n t ∧ ∀ i < n,r i ≤ t i := by
      induction path with
      | refl => exact ⟨vr,fun _ _ => le_rfl⟩
      | tail _ m ih => exact ⟨m.1,fun i h => (ih.2 i h).trans (step ih.1 m i h)⟩
    exact all'.2
  · intro before
    let gap := fun v : Nat → Nat => ∑ i ∈ range n,(t i-v i)
    have solve (d) (v : Nat → Nat) (fuel : gap v=d) (ok : Valid n v)
        (le : ∀ i < n,v i ≤ t i) (out : ∀ i,n ≤ i → v i=t i) :
        Relation.ReflTransGen (Rise n) v t := by
      induction d using Nat.strong_induction_on generalizing v with | ind d ih =>
        by_cases same : v=t; · subst t; exact .refl
        have bad : ∃ i,v i<t i := by by_contra! no; apply same; funext i; by_cases h : i<n
                                     · exact le_antisymm (le i h) (no i)
                                     · exact out i (by omega)
        let i := Nat.find bad; have deficit : v i<t i := Nat.find_spec bad
        have inside : i<n := by by_contra! no; have := out i no; omega
        let p := v i+1; have pn : p<n := by dsimp [p]; have := (vt.1 i inside).2; omega
        have ip : i ≤ p := by dsimp [p]; have := (ok.1 i inside).1; omega
        have cap : v p ≤ t i := (le p pn).trans (vt.2 i inside p ip (by dsimp [p]; omega))
        have jump : v i<v p := by have := (ok.1 p pn).1; dsimp only [p] at *; omega
        let w := Function.update v i (v p)
        have valid : Valid n w := by
          constructor
          · intro j h; by_cases ji : j=i
            · subst j; simp only [w,Function.update_self]
              exact ⟨ip.trans (ok.1 p pn).1,(ok.1 p pn).2⟩
            · simpa [w,Function.update_of_ne ji] using ok.1 j h
          · intro j jn k jk bound; by_cases ji : j=i
            · subst j; simp only [w,Function.update_self] at bound; by_cases ki : k=i
              · subst k; rfl
              · simp only [w,Function.update_of_ne ki,Function.update_self]; by_cases kp : k<p
                · exact (ok.2 i inside k jk (by dsimp [p] at kp; omega)).trans jump.le
                · exact ok.2 p pn k (by omega) bound
            · simp only [w,Function.update_of_ne ji] at bound ⊢; by_cases ki : k=i
              · subst k; rw [Function.update_self]; have eq : v j=t j := by
                  have h := Nat.find_min bad (show j < i by omega)
                  exact le_antisymm (le _ jn) (by omega)
                rw [eq] at bound ⊢; exact cap.trans (vt.2 j jn i jk bound)
              · rw [Function.update_of_ne ki]; exact ok.2 j jn k jk bound
        have wle j (h : j<n) : w j ≤ t j := by
          by_cases ji : j=i
          · subst j; simpa [w] using cap
          · simpa [w,Function.update_of_ne ji] using le j h
        have wout j (h : n ≤ j) : w j=t j := by
          simpa [w,Function.update_of_ne (show j≠i by omega)] using out j h
        have less : gap w<d := by
          rw [←fuel]; dsimp only [gap]; apply sum_lt_sum
          · intro j jm; by_cases ji : j=i <;> simp [w,ji,Function.update_of_ne]; omega
          · exact ⟨i,mem_range.mpr inside,by simp [w]; omega⟩
        exact (Relation.ReflTransGen.single (show Rise n v w from ⟨valid,i,inside,pn,rfl⟩)).trans
          (ih _ less w rfl valid wle wout)
    exact solve _ r rfl vr before outside

end RightBracket
