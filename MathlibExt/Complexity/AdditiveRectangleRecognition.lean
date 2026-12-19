/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Combinatorics
open Finset Function

/-- **All two-coordinate rectangle sums recognize additive product scores.**
On a product with finitely many coordinates, fix an anchor $o$. A real score is a sum
of one-coordinate scores and a constant exactly when changing two distinct coordinates
has zero mixed difference in every context. The canonical summand at $i$ is the change
from replacing just $o_i$. With two symbols per coordinate the restricted score is affine
in the binary selectors; the alphabet need not itself be finite.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.34(b), p. 241, asks whether a two-symbol-per-coordinate
restriction of a product-space linear threshold function remains a binary linear threshold
function. For real scores the exact affine representation and the converse criterion from every
two-coordinate rectangular contrast are proved here. No converse about thresholded labels is
claimed. -/
theorem additive_rectangle_recognition {I Ω : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Ω) → ℝ) (o : I → Ω) :
    let R := ∀ (x : I → Ω) (i j : I), i ≠ j → ∀ a b : Ω,
      f (update (update x i a) j b)+f x = f (update x i a)+f (update x j b)
    let c := fun i a => f (update o i a)-f o
    (R ↔ ∀ x, f x = f o + ∑ i, c i (x i)) ∧ (R → ∀ (lo hi : I → Ω),
      ∃ (b : ℝ) (w : I → ℝ), ∀ z : I → Bool, f (fun i => if z i then hi i else lo i) =
        b + ∑ i, if z i then w i else 0) := by
  classical
  intro R c
  let mix (s : Finset I) (x : I → Ω) := fun i => if i ∈ s then x i else o i
  have ins s x i (hi : i∉s) : mix (insert i s) x = update (mix s x) i (x i) := by
    funext j; by_cases e : j=i <;> simp [mix,e,update_of_ne,hi]
  have inc (r : R) (s : Finset I) (x : I → Ω) (i : I) (hi : i ∉ s) :
      f (update (mix s x) i (x i))-f (mix s x) = c i (x i) := by
    induction s using Finset.induction_on with
    | empty => simp [mix,c]
    | @insert j s hj ih =>
      have ne : j≠i := fun e => hi (e ▸ mem_insert_self ..)
      have notin : i∉s := fun hs => hi (mem_insert_of_mem hs)
      rw [ins s x j hj]; have h := r (mix s x) j i ne (x j) (x i)
      linarith only [h,ih notin]
  have full (r : R) (x : I → Ω) : f x=f o+∑ i,c i (x i) := by
    have sum (s : Finset I) : f (mix s x)=f o+∑ i∈s,c i (x i) := by
      induction s using Finset.induction_on with
      | empty => simp [mix]
      | @insert i s hi ih => rw [ins s x i hi,sum_insert hi]; linarith only [ih,inc r s x i hi]
    simpa [mix] using sum univ
  have split (g : I → Ω → ℝ) (x : I → Ω) i a :
      (∑ k,g k ((update x i a) k)) = (∑ k,g k (x k)) + (g i a-g i (x i)) := by
    rw [←sum_erase_add _ _ (mem_univ i),
      ←sum_erase_add _ (fun k => g k (x k)) (mem_univ i),update_self]
    have e k (hk : k ∈ univ.erase i) : g k ((update x i a) k)=g k (x k) := by
      rw [update_of_ne (ne_of_mem_erase hk)]
    rw [sum_congr rfl e]; ring
  refine ⟨⟨full,?_⟩,?_⟩
  · intro additive x i j ne a b
    rw [additive (update (update x i a) j b), additive x,
      additive (update x i a), additive (update x j b)]
    simp_rw [split]; rw [update_of_ne ne.symm]; ring
  · intro r lo hi
    refine ⟨f o + ∑ i,c i (lo i), fun i => c i (hi i)-c i (lo i), fun z => ?_⟩
    rw [full r]
    have e i : c i (if z i then hi i else lo i) = c i (lo i) +
        (if z i then c i (hi i)-c i (lo i) else 0) := by
      cases z i <;> simp
    simp_rw [e,sum_add_distrib]; ring

end MathlibExt.Combinatorics
