/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Cherry observations under independent thinning of ordered parse leaves -/

@[expose] public section
namespace CherrySpectrum
open Polynomial

/-- **A parse shape has one leaf or an ordered pair of child shapes.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary forks. The shape type is local. Defined here. -/
inductive Tree where | tip | fork (l r : Tree)

/-- **Size counts leaf occurrences, not distinct labels.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
terminal occurrences. The size convention is local. Defined here. -/
def size : Tree → Nat | .tip => 1 | .fork l r => size l+size r

/-- **A thinning summary gives the zero-leaf and single-leaf probabilities and mean cherry count.**
Children thin independently with common retention probability $p$. A surviving fork
is a cherry when exactly one leaf of each child survives. Empty branches disappear,
and an only surviving child is promoted without creating a cherry.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
parse shapes. The thinning observable is local. Defined here. -/
def thin (p : ℚ) : Tree → ℚ × ℚ × ℚ
  | .tip => (1-p,p,0)
  | .fork l r => let a := thin p l; let b := thin p r
                 (a.1*b.1,a.2.1*b.1+a.1*b.2.1,a.2.2+b.2.2+a.2.1*b.2.1)

/-- **The coefficient for size $k+2$ counts leaf pairs first separated at a fork of that size.**
A fork contributes one pair per choice of a leaf on each side.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered subtrees. The size spectrum is local. Defined here. -/
noncomputable def profile : Tree → ℚ[X]
  | .tip => 0
  | .fork l r => profile l+profile r+monomial (size l+size r-2) ((size l:ℚ)*size r)

/-- **Equal mean cherry curves are equivalent to equal fork-size profiles.**
At each retention bias strictly between zero and one the mean equals its square
times the profile polynomial evaluated at the deletion bias. The entire curve
identifies the weighted total at each size, not necessarily the original tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parses. The mean and its inverse are local. Proved here. -/
theorem identify (t u : Tree) :
    (∀ (p : ℚ),(thin p t).2.2=p^2*(profile t).eval (1-p)) ∧
      ((∀ p ∈ Set.Ioo (0:ℚ) 1,(thin p t).2.2=(thin p u).2.2) ↔
        ∀ k,(profile t).coeff k=(profile u).coeff k) := by
  have positive (s : Tree) : 0<size s := by induction s <;> simp_all [size]
  have all' (p : ℚ) (s : Tree) : (thin p s).1=(1-p)^size s ∧
      (thin p s).2.1=size s*p*(1-p)^(size s-1) ∧ (thin p s).2.2=p^2*(profile s).eval (1-p) := by
    induction s with
    | tip => simp [thin,size,profile]
    | fork l r il ir =>
      obtain ⟨lz,lo,lc⟩ := il; obtain ⟨rz,ro,rc⟩ := ir
      have lp := positive l; have rp := positive r
      have e1 : size l+size r-1=(size l-1)+(size r-1)+1 := by omega
      have e2 : size l+size r-2=(size l-1)+(size r-1) := by omega
      have powL : (1-p)^size l=(1-p)^(size l-1)*(1-p) := by
        rw [←pow_succ]; congr 1; omega
      have powR : (1-p)^size r=(1-p)^(size r-1)*(1-p) := by
        rw [←pow_succ]; congr 1; omega
      simp only [thin,size,profile,lz,lo,lc,rz,ro,rc,Nat.cast_add,eval_add,eval_monomial]
      refine ⟨(pow_add ..).symm,?_,?_⟩
      · rw [powL,powR,e1,pow_succ,pow_add]; ring
      · rw [e2,pow_add]; ring
  refine ⟨fun p => (all' p t).2.2,?_⟩; constructor
  · intro eq; have same : profile t=profile u := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.Ioo_infinite (show (0:ℚ)<1 by decide)).mono
      intro x hx; have i : 1-x ∈ Set.Ioo (0:ℚ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
      have e := eq _ i; rw [(all' ..).2.2,(all' ..).2.2,show 1-(1-x)=x by ring] at e
      exact mul_left_cancel₀ (pow_ne_zero _ i.1.ne') e
    rw [same]; intro; rfl
  · intro h p _; have eq : profile t=profile u := by ext k; exact h k
    rw [(all' ..).2.2,(all' ..).2.2,eq]

end CherrySpectrum
