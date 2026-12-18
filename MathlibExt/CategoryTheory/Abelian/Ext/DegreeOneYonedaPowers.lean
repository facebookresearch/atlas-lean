/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveMiddleSourceConnecting
meta import Lean.Elab.Tactic.Omega

/-!
**Original graded Yoneda powers of a degree-one self-extension.**

Let $X$ lie in an abelian category with the stated Ext universe. For an
original class $\sigma\in\operatorname{Ext}^1(X,X)$, its degree-$n$
power is the iterated native Yoneda product, beginning with the original
identity class in degree zero. Native associativity proves
$\sigma^p\circledast\sigma^q=\sigma^{p+q}$.

For an actual short exact self-extension $0\to X\to P\to X\to0$
with projective middle object, its positive connecting product detects zero.
Consequently a nonzero original extension class has nonzero powers in every
positive degree. No isomorphism between its powers and another model is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe uC vC w

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C] {X : C}

/-- **Iterate the original degree-one Yoneda class in its natural degrees.**

For $\sigma\in\operatorname{Ext}^1(X,X)$, put $\sigma^0=[1_X]$
and $\sigma^{n+1}=\sigma\circledast\sigma^n$ using the native
Yoneda composition and its original degree equality.

Source: derived here.
-/
def degreeOneYonedaPower (σ : Ext.{w} X X 1) : (n : ℕ) → Ext.{w} X X n
  | 0 => Ext.mk₀ (𝟙 X)
  | n + 1 => σ.comp (degreeOneYonedaPower σ n) (by omega)

/-- **The first original Yoneda power is the original class.**

For $\sigma\in\operatorname{Ext}^1(X,X)$, the original identity
class is the right unit, so $\sigma^1=\sigma$.

Source: derived here.
-/
theorem degreeOneYonedaPower_one (σ : Ext.{w} X X 1) : degreeOneYonedaPower σ 1 = σ := by
  simp only [degreeOneYonedaPower, Ext.comp_mk₀_id]

/-- **Original graded Yoneda powers multiply in their displayed order.**

For all natural $p,q$, the native product of $\sigma^p$ and $\sigma^q$
is the original degree-$(p+q)$ power. The proof uses associativity,
without a graded-commutativity premise.

Source: derived here.
-/
theorem degreeOneYonedaPower_comp (σ : Ext.{w} X X 1) (p q : ℕ) :
    (degreeOneYonedaPower σ p).comp (degreeOneYonedaPower σ q) rfl =
      degreeOneYonedaPower σ (p + q) := by
  induction p with
  | zero =>
      simp only [degreeOneYonedaPower, zero_add, Ext.mk₀_id_comp]
  | succ p ih =>
      change (σ.comp (degreeOneYonedaPower σ p) (by omega)).comp
        (degreeOneYonedaPower σ q) rfl = _
      rw [Ext.comp_assoc σ (degreeOneYonedaPower σ p) (degreeOneYonedaPower σ q)
        (by omega) rfl (by omega), ih]
      simpa only [Nat.succ_add, degreeOneYonedaPower]

/-- **Graded Yoneda powers retain an explicitly supplied output degree.**

For an original degree-one class and a natural equality $p+q=n$,
the product of its original degree-$p$ and degree-$q$ powers is the
original degree-$n$ power.

Source: derived here.
-/
theorem degreeOneYonedaPower_comp_of_add (σ : Ext.{w} X X 1) (p q n : ℕ)
    (h : p + q = n) :
    (degreeOneYonedaPower σ p).comp (degreeOneYonedaPower σ q) h =
      degreeOneYonedaPower σ n := by
  subst n
  exact degreeOneYonedaPower_comp σ p q

/-- **Every original positive self-extension power reflects zero of the original class.**

Let $0\to X\to P\to X\to0$ be short exact with projective $P$, and let
$\sigma=[S]\in\operatorname{Ext}^1(X,X)$ be its original extension class.
For every $n\ge0$, its original graded powers satisfy
$\sigma^{n+1}=0\iff\sigma=0$. Native connecting injectivity earns this
reflection, without a nonzero Ext class supplied as a premise.

Source: derived here.
-/
theorem degreeOneYonedaPower_selfExtension_eq_zero_iff {P : C}
    (i : X ⟶ P) (p : P ⟶ X) (hip : i ≫ p = 0)
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P]
    (n : ℕ) : degreeOneYonedaPower hS.extClass (n + 1) = 0 ↔ hS.extClass = 0 := by
  induction n with
  | zero => simp only [degreeOneYonedaPower_one]
  | succ n ih =>
      change hS.extClass.comp (degreeOneYonedaPower hS.extClass (n + 1))
        (show 1 + (n + 1) = n + 2 by omega) = 0 ↔ hS.extClass = 0
      rw [projectiveMiddleSourceConnecting_eq_zero_iff hS X n
        (degreeOneYonedaPower hS.extClass (n + 1)), ih]

end CategoryTheory.Abelian.Ext
