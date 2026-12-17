/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.MapTargetSemilinear

/-!
# Target-linear higher Yoneda precomposition

In an abelian category, a class $\alpha\in\operatorname{Ext}^p(X,Y)$ gives the existing
Yoneda precomposition map $\operatorname{Ext}^q(Y,Z)\to\operatorname{Ext}^{p+q}(X,Z)$.
Postcomposition by $\operatorname{End}(Z)$ commutes with this map, so it is linear over
the possibly noncommutative target endomorphism ring.

Composition of these original linear maps is the original Yoneda product. Exact
coefficient functors retain the operators via their target-semilinear Ext maps. Degree
zero recovers the source map of the existing Ext bifunctor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u v u' v'

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X Y W : C}

/-- **The original target-linear Yoneda operator.** For
$\alpha\in\operatorname{Ext}^p(X,Y)$ and $p+q=t$, the original precomposition map
$\operatorname{Ext}^q(Y,Z)\to\operatorname{Ext}^t(X,Z)$ is linear over
$\operatorname{End}(Z)$ with its existing postcomposition action.

Source: derived here.
-/
def precompTargetLinear {p q t : ℕ} (α : Ext.{w} X Y p) (Z : C) (h : p + q = t) :
    Ext.{w} Y Z q →ₗ[End Z] Ext.{w} X Z t where
  __ := α.precomp Z h
  map_smul' b β := by
    change α.comp (b • β) h = b • α.comp β h
    exact Ext.comp_end_smul α β h b

/-- **The original Yoneda value.** Target-linear higher precomposition sends
$\beta\in\operatorname{Ext}^q(Y,Z)$ to the original product $\alpha\beta$.

Source: derived here.
-/
@[simp] theorem precompTargetLinear_apply {p q t : ℕ} (α : Ext.{w} X Y p)
    (Z : C) (h : p + q = t) (β : Ext.{w} Y Z q) :
    precompTargetLinear α Z h β = α.comp β h := rfl

/-- **The higher target-linear composition law.** For compatible Yoneda degrees,
the composite of the original target-linear operators of $\beta$ and $\alpha$ is
the operator of their original Yoneda product on every target $Z$.

Source: derived here.
-/
theorem precompTargetLinear_comp {p q r s v t : ℕ}
    (α : Ext.{w} X Y p) (β : Ext.{w} Y W q) (Z : C)
    (hpq : p + q = s) (hqr : q + r = v) (ht : p + q + r = t) :
    (precompTargetLinear α Z (show p + v = t by omega)).comp
        (precompTargetLinear β Z hqr) =
      precompTargetLinear (α.comp β hpq) Z (show s + r = t by omega) := by
  ext γ
  change α.comp (β.comp γ hqr) (by omega) = (α.comp β hpq).comp γ (by omega)
  exact (Ext.comp_assoc α β γ hpq hqr ht).symm

/-- **The degree-zero source chart.** For an original morphism $f:X\to Y$, its
target-linear Yoneda operator is the component of the existing Ext bifunctor source
map at $f^{\mathrm{op}}$ in every degree and target.

Source: derived here.
-/
theorem precompTargetLinear_mk₀_extFunctor (f : X ⟶ Y) (Z : C) (n : ℕ)
    (β : Ext.{w} Y Z n) :
    precompTargetLinear (Ext.mk₀ f) Z (zero_add n) β =
      ((extFunctor (C := C) n).map f.op).app Z β := rfl

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Exact coefficient transport of the original operator.** For an additive exact
functor $F$ and a Yoneda class $\alpha$, its target-semilinear Ext maps intertwine
the original target-linear operator with the operator of the original mapped class.

Source: derived here.
-/
theorem precompTargetLinear_mapSemilinear {p q t : ℕ} (α : Ext.{w} X Y p)
    (Z : C) (h : p + q = t) (β : Ext.{w} Y Z q) :
    F.mapExtTargetSemilinear X Z t (precompTargetLinear α Z h β) =
      precompTargetLinear (α.mapExactFunctor F) (F.obj Z) h
        (F.mapExtTargetSemilinear Y Z q β) := by
  simpa only [precompTargetLinear_apply, Functor.mapExtTargetSemilinear_apply] using
    (Ext.mapExactFunctor_comp (F := F) α β h)

end CategoryTheory.Abelian.Ext
