/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Abel

/-! # Splitting a quadratic function into its constant, linear and quadratic parts -/

namespace MetaMathlibExt

/-- **A quadratic function has a unique constant, additive and quadratic-form decomposition.**
Let $A,B$ be abelian groups and suppose doubling on $B$ is bijective. If the cross-effect
$f(x+y)-f(x)-f(y)+f(0)$ is biadditive, there is exactly one triple consisting of a constant,
an additive homomorphism and an integer quadratic form whose sum is $f$.

Source: P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
§13.2, Lemma 13.4(b), p. 73. The proof is assigned as an exercise and is derived here. -/
public theorem quadratic_function_constant_linear_form_decomposition (A B : Type*)
    [AddCommGroup A] [AddCommGroup B] (h₂ : Function.Bijective (fun b : B ↦ b+b))
    (f : A → B) (L : LinearMap.BilinMap ℤ A B)
    (hL : ∀ x y, L x y = f (x+y) - f x - f y + f 0) :
    ∃! t : B × (A →+ B) × QuadraticMap ℤ A B, ∀ x, f x = t.1 + t.2.1 x + t.2.2 x := by
  let dbl : B →+ B := AddMonoidHom.mk' (fun b ↦ b+b) (fun _ _ ↦ by abel)
  let e : B ≃+ B := AddEquiv.ofBijective dbl h₂
  let Q := e.symm.toAddMonoidHom.toIntLinearMap.compQuadraticMap L.toQuadraticMap
  have doubleQ (x : A) : Q x + Q x = L x x := e.apply_symm_apply (L x x)
  have symm (x y) : L x y = L y x := by rw [hL,hL,add_comm x y]; abel
  have cross (x y) : Q (x+y) = Q x + Q y + L x y := by
    apply h₂.injective; change Q (x+y) + Q (x+y) = _
    rw [doubleQ, L.map_add x y]; simp only [LinearMap.add_apply, map_add]
    rw [symm y x]
    rw [← doubleQ x,← doubleQ y]; abel
  let g : A →+ B := AddMonoidHom.mk' (fun x ↦ f x - f 0 - Q x) (by
    intro x y; rw [cross,hL]; abel)
  have eqn (x) : f x = f 0 + g x + Q x := by change _ = f 0 + (f x - f 0 - Q x) + Q x; abel
  refine ⟨(f 0,g,Q), eqn, ?_⟩
  rintro ⟨c,l,q⟩ hg; change ∀ x, f x = c + l x + q x at hg
  have hc : f 0 = c := by simpa using hg 0
  subst c
  have agree (x) : l x = g x := by
    have sub (x) : f x - f (-x) = l x + l x := by rw [hg x,hg (-x),map_neg,q.map_neg]; abel
    apply h₂.injective; change l x + l x = g x + g x
    rw [← sub,eqn x,eqn (-x),map_neg,Q.map_neg]; abel
  have hl : l = g := AddMonoidHom.ext agree
  subst l
  have hq : q = Q := by ext x; exact add_left_cancel ((hg x).symm.trans (eqn x))
  subst q; rfl

end MetaMathlibExt
