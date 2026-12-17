/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# Actual integer cocycles of supplied injective-resolution terms

A cycle $f:T\to I^n$ in the given natural-number resolution determines its
native single-source cocycle in the actual integer extension. The construction
uses the native term chart and the native single-complex constructor.

Actual source maps and compatible resolution maps transport this cocycle.
The existing native Ext representative has precisely this derived-category
point after the original augmentation. This is a representation characteristic,
not a connecting-law or model-Iso premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

universe u v w

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {T Y : C} (I : InjectiveResolution Y) (n : ℕ)

/-- **An original natural-number cycle has its actual native integer cocycle.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$T,Y:C$, a supplied injective resolution $I$ of $Y$ and $n:\mathbb N$.
For $f:T\to I^n$ with $f;d_I^n=0$, let
$\epsilon_n:I.\mathrm{cochainComplex}^n\cong I.\mathrm{cocomplex}^n$
be the native term chart. The native cocycle
$c(f)=\mathrm{fromSingleMk}(f;\epsilon_n^{-1})$ belongs to
$Z^n\operatorname{Hom}(T[0],I.\mathrm{cochainComplex})$.
The integer extension and degree-zero single complex are the original native ones.

Source: derived here. -/
def integerCocycleOfCycle (f : T ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj T) I.cochainComplex (n : ℤ) :=
  Cocycle.fromSingleMk (f ≫ (I.cochainComplexXIso n n rfl).inv) (zero_add (n : ℤ))
    (n + 1) (by omega)
    (by simp [cochainComplex_d _ _ _ n (n + 1) rfl rfl, reassoc_of% hf])

/-- **The native integer cocycle reads the original cycle in its actual term chart.**
Fix abelian $C$, $T,Y:C$, supplied $I$, $n:\mathbb N$ and $f:T\to I^n$ with
$f;d_I^n=0$. Write $c(f)=I.\mathrm{integerCocycleOfCycle}(n,f)$,
$\epsilon_n:I_{\mathbb Z}^n\cong I^n$ for the native chart and
$j_T:T[0]^0\cong T$ for the native single-object chart.
Then $c(f)^{0,n}=j_T.\mathrm{hom};f;\epsilon_n^{-1}$.

Source: derived here. -/
lemma integerCocycleOfCycle_v (f : T ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    (I.integerCocycleOfCycle n f hf).1.v 0 (n : ℤ) (zero_add (n : ℤ)) =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 T).hom ≫
        f ≫ (I.cochainComplexXIso n n rfl).inv := by
  change (Cochain.fromSingleMk (f ≫ (I.cochainComplexXIso n n rfl).inv)
    (zero_add (n : ℤ))).v 0 (n : ℤ) (zero_add (n : ℤ)) = _
  rw [Cochain.fromSingleMk_v]

/-- **Actual source precomposition transports the same integer cocycle.**
Fix abelian $C$, $T,T',Y:C$, supplied $I$, $n:\mathbb N$ and $f:T\to I^n$
with $f;d_I^n=0$. For an actual $b:T'\to T$, write $c_I(f)$ for the native
integer cocycle above. Then
$c_I(b;f)=c_I(f)\circ b[0]$ in
$Z^n\operatorname{Hom}(T'[0],I_{\mathbb Z})$.
The left-hand cycle condition is derived from that of $f$.

Source: derived here. -/
lemma integerCocycleOfCycle_precomp (f : T ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) {T' : C} (b : T' ⟶ T) :
    I.integerCocycleOfCycle n (b ≫ f) (by simp [Category.assoc, hf]) =
      (I.integerCocycleOfCycle n f hf).precomp ((CochainComplex.singleFunctor C 0).map b) := by
  simpa only [integerCocycleOfCycle, Category.assoc] using
    Cocycle.fromSingleMk_precomp b (f ≫ (I.cochainComplexXIso n n rfl).inv)
      (zero_add (n : ℤ)) (n + 1) (by omega)
      (by simp [cochainComplex_d _ _ _ n (n + 1) rfl rfl, reassoc_of% hf])

/-- **An actual compatible resolution map transports the original integer cocycle.**
Fix abelian $C$, $T,Y,Y':C$, supplied resolutions $I,J$ and $n:\mathbb N$.
Let $g:Y\to Y'$ and $\phi:I\to J$ be an actual native resolution morphism over $g$.
For $f:T\to I^n$ with $f;d_I^n=0$, write $c_I(f)$ and $c_J$ for the native
integer cocycles. With the actual integer map $\phi':I_{\mathbb Z}\to J_{\mathbb Z}$,
one has $c_I(f);\phi'=c_J(f;\phi^n)$.
The target cycle condition follows from the actual chain-map equation.

Source: derived here. -/
lemma integerCocycleOfCycle_postcomp (f : T ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0)
    {Y' : C} {J : InjectiveResolution Y'} {g : Y ⟶ Y'} (φ : Hom I J g) :
    (I.integerCocycleOfCycle n f hf).postcomp φ.hom' =
      J.integerCocycleOfCycle n (f ≫ φ.hom.f n)
        (by simp [Category.assoc, φ.hom.comm, reassoc_of% hf]) := by
  simpa only [integerCocycleOfCycle, Hom.hom'_f φ (n : ℤ) n rfl,
    Category.assoc, Iso.inv_hom_id_assoc] using
    (Cocycle.fromSingleMk_postcomp (f ≫ (I.cochainComplexXIso n n rfl).inv)
      (zero_add (n : ℤ)) (n + 1) (by omega)
      (by simp [cochainComplex_d _ _ _ n (n + 1) rfl rfl, reassoc_of% hf]) φ.hom').symm

section Ext

variable [HasExt.{v} C]

/-- **Native degree-zero Yoneda composition is the actual integer resolution transport.**
Fix abelian $C$ with $\mathrm{HasExt}^{v}\ C$, $T,Y,Y':C$, supplied $I,J$,
$n:\mathbb N$, an actual resolution morphism $\phi:I\to J$ over $g:Y\to Y'$,
and $f:T\to I^n$ with $f;d_I^n=0$. Write $c_I(f)$ for the integer cocycle and
$\chi_J$ for the existing native Ext-to-cohomology-class equivalence of $J$.
Then
$\chi_J(\mathrm{extMk}_I(f)\cdot\mathrm{Ext.mk}_0(g))
=[c_I(f);\phi']$ in the actual cohomology classes of
$\operatorname{Hom}(T[0],J_{\mathbb Z})$.
The product, original Ext representative and integer map are native.

Source: derived here. -/
lemma integerCocycleOfCycle_extMk_comp_mk₀ (f : T ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0)
    {Y' : C} {J : InjectiveResolution Y'} {g : Y ⟶ Y'} (φ : Hom I J g) :
    J.extEquivCohomologyClass
        ((I.extMk f (n + 1) rfl hf).comp (Abelian.Ext.mk₀ g) (add_zero n)) =
      CohomologyClass.mk ((I.integerCocycleOfCycle n f hf).postcomp φ.hom') := by
  rw [InjectiveResolution.extMk_comp_mk₀ (R := I) f (n + 1) rfl hf φ,
    integerCocycleOfCycle_postcomp]
  exact J.extEquivCohomologyClass_extMk _ (n + 1) rfl _

section DerivedCategory

variable [HasDerivedCategory.{w} C]

/-- **The original native Ext representative has exactly its augmented integer point.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasExt}^{v}\ C$ and $\mathrm{HasDerivedCategory}^{w}\ C$.
Let $T,Y:C$, $I$ a supplied injective resolution of $Y$, $n:\mathbb N$,
and $f:T\to I^n$ satisfy $f;d_I^n=0$.
Write $Q$ for native localization, $a=I.\iota':Y[0]\to I_{\mathbb Z}$,
$c_I(f)$ for its integer cocycle and $\star$ for native shifted composition.
Then
$\mathrm{extMk}_I(f).\mathrm{hom}\star Q(a)
=Q\widehat{c_I(f)}$ as maps $Q(T[0])\to Q(I_{\mathbb Z})[n]$.
Here $\widehat c$ is the native cocycle-to-shifted-morphism reader.
The augmentation and Ext representative are the actual original native ones.

Source: derived here. -/
lemma integerCocycleOfCycle_extMk_hom (f : T ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    ShiftedHom.comp (I.extMk f (n + 1) rfl hf).hom
        (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map I.ι')) (zero_add (n : ℤ)) =
      ShiftedHom.map (Cocycle.equivHomShift.symm (I.integerCocycleOfCycle n f hf))
        DerivedCategory.Q := by
  let q := DerivedCategory.Q.map I.ι'
  let z := ShiftedHom.map
    (Cocycle.equivHomShift.symm (I.integerCocycleOfCycle n f hf)) DerivedCategory.Q
  haveI : IsIso q := by dsimp [q]; infer_instance
  have hx := I.extMk_hom f (n + 1) rfl hf
  change (I.extMk f (n + 1) rfl hf).hom =
    ShiftedHom.comp (ShiftedHom.mk₀ 0 rfl (𝟙 _))
      (ShiftedHom.comp z (ShiftedHom.mk₀ 0 rfl (inv q ≫ 𝟙 _)) (zero_add (n : ℤ)))
      (add_zero (n : ℤ)) at hx
  rw [Category.comp_id, ShiftedHom.mk₀_id_comp, ShiftedHom.comp_mk₀] at hx
  change ShiftedHom.comp (I.extMk f (n + 1) rfl hf).hom
    (ShiftedHom.mk₀ 0 rfl q) (zero_add (n : ℤ)) = z
  rw [ShiftedHom.comp_mk₀, hx, Category.assoc, ← Functor.map_comp,
    IsIso.inv_hom_id, Functor.map_id, Category.comp_id]

end DerivedCategory

end Ext

end CategoryTheory.InjectiveResolution
