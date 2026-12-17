/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientFamilyCoherence

/-!
# Opposite coefficient-endomorphism actions on Ext

Let $F$ be an additive functor preserving homology and projectives between abelian
categories, $P\to X$ a projective resolution, and $Q\to F(X)$ a supplied model with
actual augmented comparison maps. A natural coefficient endomorphism $a$ acts on
$\operatorname{Ext}^n(F(X),M)$ through its original transported chain map.

Source precomposition reverses multiplication, so this defines an action of
$\operatorname{End}(F)^{\mathrm{op}}$. Its characteristic is $a^*\xi=(a_X)^*\xi$.
The action retains target maps and right Yoneda products.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian

universe w u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {F : C ⥤ D} [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
variable {X : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution (F.obj X))
variable (ψ : ProjectiveResolution.Hom Q (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
variable (φ : ProjectiveResolution.Hom (F.mapProjectiveResolution P) Q (𝟙 (F.obj X)))
variable (M : D) (n : ℕ)

/-- For a supplied projective comparison model of an additive homology- and
projective-preserving coefficient functor $F$, transported source precomposition
defines a monoid action of $\operatorname{End}(F)^{\mathrm{op}}$ on
$\operatorname{Ext}^n(F(X),M)$ by additive endomorphisms.

Source: derived here.
-/
def coefficientSourceExtAction : (End F)ᵐᵒᵖ →* AddMonoid.End (Ext.{w} (F.obj X) M n) where
  toFun a := chainExtAction Q Q (coefficientConjugateHom P Q Q ψ φ a.unop.asHom).hom M n
  map_one' := by
    ext ξ
    let κ : ProjectiveResolution.Hom Q Q (𝟙 (F.obj X)) :=
      coefficientConjugateHom P Q Q ψ φ (1 : End F).asHom
    let e := ProjectiveResolution.Hom.id Q
    change chainExtAction Q Q κ.hom M n ξ = ξ
    calc
      _ = chainExtAction Q Q e.hom M n ξ := chainExtAction_homotopy Q Q
        (liftHomotopy (𝟙 (F.obj X)) κ.hom e.hom κ.hom_comp_π e.hom_comp_π) n ξ
      _ = _ := chainExtAction_id Q n ξ
  map_mul' a b := by
    ext ξ
    let κa := coefficientConjugateHom P Q Q ψ φ a.unop.asHom
    let κb := coefficientConjugateHom P Q Q ψ φ b.unop.asHom
    let κab := coefficientConjugateHom P Q Q ψ φ (a * b).unop.asHom
    have h : a.unop.asHom.app X ≫ b.unop.asHom.app X = (a * b).unop.asHom.app X := by
      change _ = (b.unop * a.unop).asHom.app X
      rw [End.mul_asHom]
      rfl
    let c := (κa.comp κb).cast h
    change chainExtAction Q Q κab.hom M n ξ =
      chainExtAction Q Q κa.hom M n (chainExtAction Q Q κb.hom M n ξ)
    calc
      _ = chainExtAction Q Q c.hom M n ξ := chainExtAction_homotopy Q Q
        (liftHomotopy _ κab.hom c.hom κab.hom_comp_π c.hom_comp_π) n ξ
      _ = _ := chainExtAction_comp Q Q Q κa.hom κb.hom n ξ

/-- For an additive coefficient functor $F$, a supplied projective comparison model,
and $a\in\operatorname{End}(F)^{\mathrm{op}}$, the actual source action on
$\xi\in\operatorname{Ext}^n(F(X),M)$ is precomposition by $(a^{\mathrm{unop}})_X$.

Source: derived here.
-/
theorem coefficientSourceExtAction_apply (a : (End F)ᵐᵒᵖ)
    (ξ : Ext.{w} (F.obj X) M n) :
    coefficientSourceExtAction P Q ψ φ M n a ξ =
      (Ext.mk₀ (a.unop.asHom.app X)).comp ξ (zero_add n) :=
  chainExtAction_of_hom Q Q (coefficientConjugateHom P Q Q ψ φ a.unop.asHom) n ξ

/-- For a supplied projective coefficient model, the opposite End action retains
every natural power: $\rho(a^k)\xi=\rho(a)^k\xi$ on each Ext degree and target.

Source: derived here.
-/
theorem coefficientSourceExtAction_pow (a : (End F)ᵐᵒᵖ) (k : ℕ) :
    coefficientSourceExtAction P Q ψ φ M n (a ^ k) =
      (coefficientSourceExtAction P Q ψ φ M n a) ^ k :=
  (coefficientSourceExtAction P Q ψ φ M n).map_pow a k

variable {M} {N : D}

/-- For a supplied projective coefficient model and $a\in\operatorname{End}(F)^{\mathrm{op}}$,
source action commutes with every target map $f:M\to N$ on
$\xi\in\operatorname{Ext}^n(F(X),M)$.

Source: derived here.
-/
theorem coefficientSourceExtAction_target (a : (End F)ᵐᵒᵖ)
    (ξ : Ext.{w} (F.obj X) M n) (f : M ⟶ N) :
    coefficientSourceExtAction P Q ψ φ N n a (ξ.comp (Ext.mk₀ f) (add_zero n)) =
      (coefficientSourceExtAction P Q ψ φ M n a ξ).comp (Ext.mk₀ f) (add_zero n) :=
  chainExtAction_coefficient Q Q (coefficientConjugateHom P Q Q ψ φ a.unop.asHom).hom n ξ f

/-- For a supplied projective coefficient model and $a\in\operatorname{End}(F)^{\mathrm{op}}$,
source action retains every right Yoneda product:
$\rho(a)(\beta\circ\xi)=\beta\circ\rho(a)\xi$.

Source: derived here.
-/
theorem coefficientSourceExtAction_product (a : (End F)ᵐᵒᵖ)
    (p q t : ℕ) (h : p + q = t) (ξ : Ext.{w} (F.obj X) M p) (β : Ext.{w} M N q) :
    coefficientSourceExtAction P Q ψ φ N t a (ξ.comp β h) =
      (coefficientSourceExtAction P Q ψ φ M p a ξ).comp β h :=
  chainExtAction_product Q Q (coefficientConjugateHom P Q Q ψ φ a.unop.asHom).hom p q t h ξ β

end CategoryTheory.ProjectiveResolution
