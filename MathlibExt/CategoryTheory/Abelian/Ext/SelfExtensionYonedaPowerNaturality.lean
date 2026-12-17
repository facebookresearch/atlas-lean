/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DegreeOneYonedaPowers
meta import Lean.Elab.Tactic.Omega

/-!
**Original self-extension morphisms intertwine all graded Yoneda powers.**

Let $S=(X\to P\to X)$ and $T=(Y\to Q\to Y)$ be actual short exact
self-extensions, and let $\phi:S\to T$ be an original short-complex morphism
whose two endpoint arrows agree. Native extension-class naturality earns the
degree-one intertwining law. Native Yoneda associativity then proves the same
law for every original graded power, without an expected derived naturality premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe uC vC w

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {X P Y Q : C} {i : X ⟶ P} {p : P ⟶ X} {j : Y ⟶ Q} {q : Q ⟶ Y}
  {hip : i ≫ p = 0} {hjq : j ≫ q = 0}
  (hS : (ShortComplex.mk i p hip).ShortExact) (hT : (ShortComplex.mk j q hjq).ShortExact)
  (φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk j q hjq)
  (hend : φ.τ₁ = φ.τ₃)

/-- **The original model morphism earns degree-one Yoneda intertwining.**

When the two original endpoint arrows of $\phi$ agree, postcomposing
$[S]$ by that arrow equals pulling $[T]$ back along it. This follows
from the native naturality of the actual short exact extension classes.

Source: derived here.
-/
theorem selfExtensionClass_intertwines :
    hS.extClass.comp (Ext.mk₀ φ.τ₃) (add_zero 1) =
      (Ext.mk₀ φ.τ₃).comp hT.extClass (zero_add 1) := by
  simpa only [hend] using hS.extClass_naturality hT φ

/-- **All original graded powers intertwine the original endpoint map.**

For every $n\ge0$, the native degree-$n$ Yoneda powers of the two
actual self-extension classes satisfy
$[S]^n\circledast[f]=[f]\circledast[T]^n$, where $f=\phi_3=\phi_1$.
Projectivity or exactness of an unrelated functor is not required.

Source: derived here.
-/
theorem selfExtensionYonedaPower_intertwines (n : ℕ) :
    (degreeOneYonedaPower hS.extClass n).comp (Ext.mk₀ φ.τ₃) (add_zero n) =
      (Ext.mk₀ φ.τ₃).comp (degreeOneYonedaPower hT.extClass n) (zero_add n) := by
  induction n with
  | zero => simp only [degreeOneYonedaPower, Ext.mk₀_comp_mk₀, Category.id_comp, Category.comp_id]
  | succ n ih =>
      change (hS.extClass.comp (degreeOneYonedaPower hS.extClass n) (by omega)).comp
          (Ext.mk₀ φ.τ₃) (add_zero (n + 1)) =
        (Ext.mk₀ φ.τ₃).comp
          (hT.extClass.comp (degreeOneYonedaPower hT.extClass n) (by omega)) (zero_add (n + 1))
      rw [Ext.comp_assoc_of_third_deg_zero, ih, ← Ext.comp_assoc_of_second_deg_zero,
        selfExtensionClass_intertwines hS hT φ hend,
        Ext.comp_assoc (Ext.mk₀ φ.τ₃) hT.extClass (degreeOneYonedaPower hT.extClass n)
          (zero_add 1) (by omega) (by omega)]

end CategoryTheory.Abelian.Ext
