/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyonedaSourceCoefficients

/-!
# Cocycle rectangles for source coefficients and actual resolution lifts

An abelian category $C$ has independent object and morphism universes, injective
resolutions, and Ext in its morphism universe. A source map $f:T_1\to T_2$ and
an augmentation-compatible lift $\phi:I\to J$ of $g:X\to Y$ act on a cocycle
$c:T_2\to I^n$ by the same composite $f;c;\phi^n$ in either order.

This rectangle retains the actual cocycles and their native Ext readers. It uses the
existing all-degree derived-Coyoneda comparison; it defines no comparison factory.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]
  {T₁ T₂ X Y : C} (f : T₁ ⟶ T₂) (g : X ⟶ Y)
  (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ)
  (φ : InjectiveResolution.Hom I J g)

/-- **Actual cocycle source coefficients commute with a resolution lift.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$.
For $T_1,T_2,X,Y:C$, $f:T_1\to T_2$, $g:X\to Y$, $n:\mathbb N$,
$I:\mathrm{InjectiveResolution}\ X$, $J:\mathrm{InjectiveResolution}\ Y$ and
$\phi:I\to J$ over $g$, write $f_I^*,f_J^*$ for cocycle precomposition and
$\gamma_T(\phi)$ for cocycle postcomposition by $\phi^n$. Then
$\gamma_{T_2}(\phi);f_J^*=f_I^*;\gamma_{T_1}(\phi)$.

Source: derived here. -/
lemma sourceCocycleMap_gammaCyclesMap :
    gammaCyclesMap T₂ I n J φ ≫ sourceCocycleMap f J n =
      sourceCocycleMap f I n ≫ gammaCyclesMap T₁ I n J φ := by
  ext c
  change f ≫ (c.val ≫ φ.hom.f n) = (f ≫ c.val) ≫ φ.hom.f n
  exact (Category.assoc _ _ _).symm

/-- **Different lifts of the same object map give the same original Ext cocycle image.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$.
For $T,X,Y:C$, $g:X\to Y$, $n:\mathbb N$, resolutions $I,J$ of $X,Y$,
and two augmentation-compatible lifts $\phi,\psi:I\to J$ of $g$, write
$\gamma_T(\phi),\gamma_T(\psi)$ for cocycle postcomposition and $\pi_{T,J}$
for the original map to $\operatorname{Ext}^n_C(T,Y)$. Then
$\gamma_T(\phi);\pi_{T,J}=\gamma_T(\psi);\pi_{T,J}$.

Source: derived here. -/
lemma gammaCyclesMap_ext_independent {T : C}
    (ψ : InjectiveResolution.Hom I J g) :
    gammaCyclesMap T I n J φ ≫ cocycleToExt T J n =
      gammaCyclesMap T I n J ψ ≫ cocycleToExt T J n := by
  calc
    _ = cocycleToExt T I n ≫ (Abelian.extFunctorObj T n).map g :=
      (gammaMapData T I n J φ).commπ.symm
    _ = _ := (gammaMapData T I n J ψ).commπ

include φ in
/-- **The two original source and target Ext coefficient maps agree on cocycles.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$.
For $f:T_1\to T_2$, $g:X\to Y$, actual resolutions $I,J$ of $X,Y$,
$n:\mathbb N$ and $\phi:I\to J$ over $g$, let
$\pi_{T,I}:Z^n\operatorname{Hom}(T,I)\to\operatorname{Ext}^n_C(T,X)$ be the
original cocycle reader. Both composites below send $c$ to the class of
$f;c;\phi^n$, so the source and target coefficient rectangle commutes after $\pi_{T_2,I}$.

Source: derived here. -/
lemma sourceCocycleMap_ext_bivariable :
    cocycleToExt T₂ I n ≫ (Abelian.extFunctorObj T₂ n).map g ≫
        ((Abelian.extFunctor n).map f.op).app Y =
      cocycleToExt T₂ I n ≫ ((Abelian.extFunctor n).map f.op).app X ≫
        (Abelian.extFunctorObj T₁ n).map g := by
  have h₂ : cocycleToExt T₂ I n ≫ (Abelian.extFunctorObj T₂ n).map g =
      gammaCyclesMap T₂ I n J φ ≫ cocycleToExt T₂ J n :=
    (gammaMapData T₂ I n J φ).commπ
  have h₁ : cocycleToExt T₁ I n ≫ (Abelian.extFunctorObj T₁ n).map g =
      gammaCyclesMap T₁ I n J φ ≫ cocycleToExt T₁ J n :=
    (gammaMapData T₁ I n J φ).commπ
  calc
    _ = gammaCyclesMap T₂ I n J φ ≫
        (cocycleToExt T₂ J n ≫ ((Abelian.extFunctor n).map f.op).app Y) := by
      rw [← Category.assoc, h₂, Category.assoc]
    _ = gammaCyclesMap T₂ I n J φ ≫
        (sourceCocycleMap f J n ≫ cocycleToExt T₁ J n) := by
      rw [sourceCocycleMap_ext f J n]
    _ = sourceCocycleMap f I n ≫
        (gammaCyclesMap T₁ I n J φ ≫ cocycleToExt T₁ J n) := by
      rw [← Category.assoc, sourceCocycleMap_gammaCyclesMap f g I J n φ, Category.assoc]
    _ = sourceCocycleMap f I n ≫
        (cocycleToExt T₁ I n ≫ (Abelian.extFunctorObj T₁ n).map g) := by
      rw [← h₁]
    _ = _ := by
      rw [← Category.assoc, ← sourceCocycleMap_ext f I n, Category.assoc]


include φ in
/-- **Actual source and target model readers compute the same two-variable Ext map.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$.
For $T_1,T_2,X,Y:C$, $f:T_1\to T_2$, $g:X\to Y$, $n:\mathbb N$,
actual resolutions $I,J$ of $X,Y$ and $\phi:I\to J$ over $g$, write
$\Phi_{T,I}$ and $\Phi_{T,J}$ for their additive Ext readers.
For $a\in R^n\operatorname{Hom}(T_2,-)(X)$, the result is
$\Phi_{T_1,J}(R^n(f^*)_Y(R^n\operatorname{Hom}(T_2,g)(a)))$
$=\operatorname{Ext}^n(f,Y)(\Phi_{T_2,I}(a);\operatorname{Ext.mk}_0(g))$.
The actual lift and both actual resolutions remain explicit data.

Source: derived here. -/
lemma rightDerivedCoyonedaObjAddEquiv_bivariable
    (a : ((preadditiveCoyoneda.obj (Opposite.op T₂)).rightDerived n).obj X) :
    rightDerivedCoyonedaObjAddEquiv T₁ J n
        ((NatTrans.rightDerived (preadditiveCoyoneda.map f.op) n).app Y
          (((preadditiveCoyoneda.obj (Opposite.op T₂)).rightDerived n).map g a)) =
      (((Abelian.extFunctor n).map f.op).app Y)
        ((rightDerivedCoyonedaObjAddEquiv T₂ I n a).comp
          (Abelian.Ext.mk₀ g) (add_zero n)) := by
  rw [rightDerivedCoyonedaObjAddEquiv_source f J n,
    rightDerivedCoyonedaObjAddEquiv_naturality T₂ I n J φ]

end CategoryTheory.DerivedCoyoneda
