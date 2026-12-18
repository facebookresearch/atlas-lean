/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.OpDerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndModule
public import Mathlib.Algebra.Module.TransferInstance

/-!
# **Actual source-endomorphism modules on opposite derived Coyoneda**

Let $C$ be abelian with injective resolutions, projective resolutions in its
opposite and Ext in its hom-set universe. Put $F_X=\operatorname{Hom}_C(X,-)$
and $A_X^n=(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$. The existing comparison
$\Omega_{X,Y}^n:A_X^n(Y)\cong\operatorname{Ext}^n(X,Y)$ transports the intrinsic
$(\operatorname{End}X)^{\mathrm{op}}$-module to the actual opposite-derived group.

For $r$ in the opposite source ring, the native coefficient transformation
induced by $r^{\mathrm{unop}}:X\to X$ gives an actual map $b_r$ on $A_X^n$.
Representing-object naturality proves $r\cdot a=b_r(a)$, so the transported
action agrees with these actual derived coefficient maps. Native coefficient
naturality in $Y$ makes the target maps linear. The resulting module-valued
comparison retains the existing group-valued op Ext reader.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Abelian.Ext.SourceEnd

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasInjectiveResolutions C] [HasProjectiveResolutions Cᵒᵖ] [HasExt.{v} C]
variable (X Y : C) (n : ℕ)

/-- **Actual op-derived coefficient of a source endomorphism.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 In the
abelian category $C$ above, $r\in(\operatorname{End}X)^{\mathrm{op}}$ gives the
native derived coefficient map $b_r$ on $A_X^n=(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$.

Source: derived here. -/
def opCoefficient (r : (End X)ᵐᵒᵖ) :
    ((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop ⟶
      ((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop :=
  (NatTrans.leftDerived (DerivedCoyoneda.sourceCoefficient r.unop.asHom).op n).unop

/-- **Existing op Ext additive equivalence.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 For $X,Y\in C$ and $n$, the
actual existing op Ext comparison gives
$A_X^n(Y)\cong\operatorname{Ext}^n(X,Y)$ as additive groups.

Source: derived here. -/
def opAddEquiv :
    (((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.obj Y) ≃+ Ext X Y n :=
  Iso.addCommGroupIsoToAddEquiv ((opDerivedCoyonedaIsoExtFunctorObj X n).app Y)

/-- **Intrinsic module on the actual op-derived group.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 For $X,Y\in C$,
transport the explicit native Ext source module through the existing additive
op reader. This defines a module on the original group $A_X^n(Y)$; the next
law identifies its action with actual native derived coefficient maps.

Source: derived here. -/
def opModule : Module (End X)ᵐᵒᵖ
    (((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.obj Y) := by
  letI := module X Y n
  exact (opAddEquiv X Y n).module (End X)ᵐᵒᵖ

/-- **Original coefficient action in Ext coordinates.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 For the actual
op reader, $r\in(\operatorname{End}X)^{\mathrm{op}}$ and $a\in A_X^n(Y)$ satisfy
$\Omega_{X,Y}^n(b_r(a))=r\cdot\Omega_{X,Y}^n(a)$, with the original source
precomposition on Ext.

Source: derived here. -/
theorem opAddEquiv_coefficient (r : (End X)ᵐᵒᵖ)
    (a : ((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.obj Y) :
    opAddEquiv X Y n ((opCoefficient X n r).app Y a) = act X Y n r (opAddEquiv X Y n a) :=
  ConcreteCategory.congr_hom
    (congrArg (fun t => t.app Y) (opDerivedCoyonedaIsoExtFunctorObj_source r.unop.asHom n)) a

/-- **Earned coefficient description of the module action.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 For the same
$C,X,Y,n$ and $r$, the explicit module action on the actual opposite-derived
group is exactly the native derived coefficient $b_r$, not an assumed chart
compatibility.

Source: derived here. -/
theorem opModule_smul_eq (r : (End X)ᵐᵒᵖ)
    (a : ((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.obj Y) :
    letI := opModule X Y n
    r • a = (opCoefficient X n r).app Y a := by
  letI := opModule X Y n
  letI := module X Y n
  apply (opAddEquiv X Y n).injective
  have h := ((opAddEquiv X Y n).linearEquiv (End X)ᵐᵒᵖ).map_smul r a
  change opAddEquiv X Y n (r • a) = act X Y n r (opAddEquiv X Y n a) at h
  exact h.trans (opAddEquiv_coefficient X Y n r a).symm

/-- **Actual opposite-derived module object.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 Bundle the original group
$A_X^n(Y)$ with its earned source-endomorphism module, keeping its underlying
group and every native derived coefficient component.

Source: derived here. -/
def opObject : ModuleCat.{v} (End X)ᵐᵒᵖ := by
  letI := opModule X Y n
  exact ModuleCat.of (End X)ᵐᵒᵖ
    (((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.obj Y)

/-- **Actual target maps are source-linear.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 For fixed $X,n$ in the same
abelian category, the native maps of $A_X^n$ are linear for its earned source
action, since every actual coefficient $b_r$ is natural in the target.

Source: derived here. -/
def opFunctor : C ⥤ ModuleCat.{v} (End X)ᵐᵒᵖ where
  obj Y := opObject X Y n
  map {Y Y'} f := by
    letI := opModule X Y n
    letI := opModule X Y' n
    exact ModuleCat.ofHom
      { toFun := fun a => ((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.map f a
        map_add' := fun a b =>
          (((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.map f).hom.map_add a b
        map_smul' := fun r a => by
          rw [opModule_smul_eq, opModule_smul_eq]
          exact (ConcreteCategory.congr_hom ((opCoefficient X n r).naturality f) a).symm }
  map_id Y := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact ConcreteCategory.congr_hom
      (((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.map_id Y) a
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact ConcreteCategory.congr_hom
      (((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.map_comp f g) a

/-- **Actual source-linear op Ext comparison.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 For fixed $X,n$, the existing
op Ext reader gives a natural module isomorphism between the actual
opposite-derived source module functor and the intrinsic Ext source module
functor. Its components and target maps retain their original group values.

Source: derived here. -/
def opFunctorIsoExt : opFunctor X n ≅ functor X n :=
  NatIso.ofComponents (fun Y => by
    letI := opModule X Y n
    letI := module X Y n
    exact ((opAddEquiv X Y n).linearEquiv (End X)ᵐᵒᵖ).toModuleIso) (by
      intro Y Y' f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact ConcreteCategory.congr_hom ((opDerivedCoyonedaIsoExtFunctorObj X n).hom.naturality f) a)

/-- **Original value of the linear op reader.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 For every actual op-derived
element $a$, the source-linear comparison reads the same value
$\Omega_{X,Y}^n(a)$ as the existing additive op Ext reader.

Source: derived here. -/
@[simp]
theorem opFunctorIsoExt_apply
    (a : ((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.obj Y) :
    (opFunctorIsoExt X n).hom.app Y a = opAddEquiv X Y n a := rfl

/-- **Original source-endomorphism order on the actual reader.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Write
$A_X^n=(L_n\operatorname{Hom}_C(X,-)^{\mathrm{op}})^{\mathrm{unop}}$,
$R_X=(\operatorname{End}X)^{\mathrm{op}}$, and $\Omega_{X,Y}^n$ for the existing op Ext reader.

 For $r,s$
in the opposite source ring, the actual derived coefficient maps satisfy
$b_{rs}(a)=b_r(b_s(a))$, retaining noncommutative precomposition order.

Source: derived here. -/
theorem opCoefficient_mul (r s : (End X)ᵐᵒᵖ)
    (a : ((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop.obj Y) :
    (opCoefficient X n (r * s)).app Y a =
      (opCoefficient X n r).app Y ((opCoefficient X n s).app Y a) := by
  letI := opModule X Y n
  rw [← opModule_smul_eq, ← opModule_smul_eq, ← opModule_smul_eq]
  exact mul_smul _ _ _

end CategoryTheory.Abelian.Ext.SourceEnd
