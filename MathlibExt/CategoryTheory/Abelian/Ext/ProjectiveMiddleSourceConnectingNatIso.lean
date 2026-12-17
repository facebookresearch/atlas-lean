/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveMiddleSourceConnecting
public import Mathlib.Algebra.Category.Grp.Basic
meta import Lean.Elab.Tactic.Omega

/-!
**Coefficient-natural dimension shifting for an original projective-middle extension.**

For a short exact $0\to K\to P\to L\to0$ with projective $P$, the
earned positive source-connecting equivalences form a natural isomorphism
$\operatorname{Ext}^{n+1}(K,-)\simeq\operatorname{Ext}^{n+2}(L,-)$.
The component is the original native Yoneda product by the extension class,
and every original coefficient arrow commutes with both directions.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe uC vC w

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂]

/-- **The original source connecting map is a constructed coefficient-natural isomorphism.**

For every $n\ge0$, native Ext coefficient functors at degrees $n+1$
and $n+2$ are naturally isomorphic through the original extension class.
Bijectivity is earned from projectivity of the actual middle object.

Source: derived here.
-/
def projectiveMiddleSourceConnectingNatIso (n : ℕ) :
    CategoryTheory.extFunctorObj S.X₁ (n + 1) ≅
      CategoryTheory.extFunctorObj S.X₃ (n + 2) :=
  NatIso.ofComponents (fun Y => (projectiveMiddleSourceConnectingEquiv hS Y n).toAddCommGrpIso)
    (fun {Y Z} f => by
      apply AddCommGrpCat.ext
      intro a
      change projectiveMiddleSourceConnectingEquiv hS Z n
          (a.comp (Ext.mk₀ f) (add_zero (n + 1))) =
        (projectiveMiddleSourceConnectingEquiv hS Y n a).comp
          (Ext.mk₀ f) (add_zero (n + 2))
      exact (projectiveMiddleSourceConnectingEquiv_coefficient hS n a f).symm)

/-- **Every component reads the original native connecting product.**

At $Y$, the forward natural-isomorphism component sends an original
$a\in\operatorname{Ext}^{n+1}(K,Y)$ to $[S]\circledast a$.

Source: derived here.
-/
theorem projectiveMiddleSourceConnectingNatIso_hom_apply (n : ℕ) (Y : C)
    (a : Ext.{w} S.X₁ Y (n + 1)) :
    ((projectiveMiddleSourceConnectingNatIso hS n).hom.app Y).hom a =
      hS.extClass.comp a (show 1 + (n + 1) = n + 2 by omega) := rfl

/-- **Every inverse component is the earned inverse connecting map.**

At $Y$, the inverse natural-isomorphism component uses the actual
inverse of the additive connecting equivalence, at the original Ext endpoints.

Source: derived here.
-/
theorem projectiveMiddleSourceConnectingNatIso_inv_apply (n : ℕ) (Y : C)
    (a : Ext.{w} S.X₃ Y (n + 2)) :
    ((projectiveMiddleSourceConnectingNatIso hS n).inv.app Y).hom a =
      (projectiveMiddleSourceConnectingEquiv hS Y n).symm a := rfl

end CategoryTheory.Abelian.Ext
