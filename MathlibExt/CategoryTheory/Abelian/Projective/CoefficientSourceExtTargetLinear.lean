/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtRingHom
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Target-linear representations of coefficient source actions

Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Actual augmented projective comparisons give the source
representation $\rho:\operatorname{End}(F)^{\mathrm{op}}\to
\operatorname{End}_{\mathbb Z}(\operatorname{Ext}^n(F(X),M))$.

The existing target action of $\operatorname{End}(M)$ is postcomposition. It commutes
with every $\rho(a)$, so the original coefficient representation takes values in
$\operatorname{End}_{\operatorname{End}(M)}(\operatorname{Ext}^n(F(X),M))$.
The target ring may be noncommutative. Both coefficient powers and the actual
augmented chain representatives are retained.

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

/-- **Commuting source and target actions.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
For actual supplied projective coefficient
models, $a\in\operatorname{End}(F)^{\mathrm{op}}$ and $b\in\operatorname{End}(M)$,
$\rho(a)(b\xi)=b\rho(a)\xi$ on $\operatorname{Ext}^n(F(X),M)$.

Source: derived here.
-/
theorem coefficientSourceExtAction_target_smul (a : (End F)ᵐᵒᵖ) (b : End M)
    (ξ : Ext.{w} (F.obj X) M n) :
    coefficientSourceExtAction P Q ψ φ M n a (b • ξ) =
      b • coefficientSourceExtAction P Q ψ φ M n a ξ := by
  rw [Ext.smul_end_def, Ext.smul_end_def]
  exact coefficientSourceExtAction_target P Q ψ φ a ξ b.asHom

/-- **The target-linear source operator.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
For an actual supplied projective coefficient
model and $a\in\operatorname{End}(F)^{\mathrm{op}}$, its original source action is linear
over the existing target endomorphism ring $\operatorname{End}(M)$.

Source: derived here.
-/
def coefficientSourceExtTargetLinear (a : (End F)ᵐᵒᵖ) :
    Module.End (End M) (Ext.{w} (F.obj X) M n) where
  toFun := coefficientSourceExtAction P Q ψ φ M n a
  map_add' := (coefficientSourceExtAction P Q ψ φ M n a).map_add
  map_smul' b ξ := coefficientSourceExtAction_target_smul P Q ψ φ M n a b ξ

/-- **The actual operator is retained.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
On an actual supplied projective coefficient
model, the target-linear source operator has precisely the original coefficient-End
action as its value on each Ext class.

Source: derived here.
-/
@[simp] theorem coefficientSourceExtTargetLinear_apply (a : (End F)ᵐᵒᵖ)
    (ξ : Ext.{w} (F.obj X) M n) :
    coefficientSourceExtTargetLinear P Q ψ φ M n a ξ =
      coefficientSourceExtAction P Q ψ φ M n a ξ := rfl

/-- **The target-linear coefficient representation.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
Actual augmented projective
comparisons give a ring map from $\operatorname{End}(F)^{\mathrm{op}}$ into linear
endomorphisms of Ext over the possibly noncommutative ring $\operatorname{End}(M)$.

Source: derived here.
-/
def coefficientSourceExtTargetLinearRingHom :
    (End F)ᵐᵒᵖ →+* Module.End (End M) (Ext.{w} (F.obj X) M n) where
  toFun := coefficientSourceExtTargetLinear P Q ψ φ M n
  map_one' := by
    ext ξ
    exact congrArg (fun f : AddMonoid.End (Ext.{w} (F.obj X) M n) => f ξ)
      ((coefficientSourceExtRingHom P Q ψ φ M n).map_one)
  map_mul' a b := by
    ext ξ
    exact congrArg (fun f : AddMonoid.End (Ext.{w} (F.obj X) M n) => f ξ)
      ((coefficientSourceExtRingHom P Q ψ φ M n).map_mul a b)
  map_zero' := by
    ext ξ
    exact congrArg (fun f : AddMonoid.End (Ext.{w} (F.obj X) M n) => f ξ)
      ((coefficientSourceExtRingHom P Q ψ φ M n).map_zero)
  map_add' a b := by
    ext ξ
    exact congrArg (fun f : AddMonoid.End (Ext.{w} (F.obj X) M n) => f ξ)
      ((coefficientSourceExtRingHom P Q ψ φ M n).map_add a b)

/-- **Powers in the target-linear representation.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
For actual supplied projective
coefficient models, every natural coefficient power maps to the corresponding power
of its original target-linear Ext operator.

Source: derived here.
-/
theorem coefficientSourceExtTargetLinearRingHom_pow (a : (End F)ᵐᵒᵖ) (j : ℕ) :
    coefficientSourceExtTargetLinearRingHom P Q ψ φ M n (a ^ j) =
      (coefficientSourceExtTargetLinearRingHom P Q ψ φ M n a) ^ j :=
  (coefficientSourceExtTargetLinearRingHom P Q ψ φ M n).map_pow a j

end CategoryTheory.ProjectiveResolution
