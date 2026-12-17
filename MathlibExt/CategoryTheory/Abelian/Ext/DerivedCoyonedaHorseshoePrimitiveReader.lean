/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeData
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# Actual horseshoe primitives in the original Ext readers

An abelian category $C$ has injective resolutions and Ext in its morphism universe.
For actual horseshoe data $H$ over a short exact sequence $S$, a degree-$n$ cocycle
in $\operatorname{Hom}(T,H_3)$, a lift in the middle term, and the actual next-degree
left cocycle compute the native horseshoe connecting map.

This statement transports the native term-level connecting chase through the existing
resolution/Ext homology presentations. Its inputs are genuine cocycle and term equations,
not an expected connecting square. Identifying the resulting primitive Ext class with
postcomposition by the original $[S]$ remains a separate characteristic theorem.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Functor.RightDerived

universe u v

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]

private lemma cocycleReader_homology_projection (T : C) {X : C}
    (I : InjectiveResolution X) (n : ℕ) :
    (homologyDataExt T I n).cyclesIso.inv ≫ (mappedCocomplex T I).homologyπ n ≫
        (homologyDataExt T I n).homologyIso.hom = cocycleToExt T I n := by
  have h := (homologyDataExt T I n).π_comp_homologyIso_inv
  change cocycleToExt T I n ≫ (homologyDataExt T I n).homologyIso.inv =
    (homologyDataExt T I n).cyclesIso.inv ≫ (mappedCocomplex T I).homologyπ n at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma cocycleTerm_liftCycles (T : C) {X : C}
    (I : InjectiveResolution X) (n : ℕ) {A : AddCommGrpCat.{v}}
    (c : A ⟶ cocyclesObj T I n)
    (hc : (c ≫ cocycleInclusion T I n) ≫
      (mappedCocomplex T I).d n (n + 1) = 0) :
    (mappedCocomplex T I).liftCycles (c ≫ cocycleInclusion T I n) (n + 1)
        (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)) hc =
      c ≫ (homologyDataExt T I n).cyclesIso.inv := by
  apply (cancel_mono ((mappedCocomplex T I).iCycles n)).1
  rw [HomologicalComplex.liftCycles_i, Category.assoc,
    ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles]
  rfl

/-- **Actual horseshoe term primitives compute the original Ext-reader boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$.
Let $S$ be short exact, $H$ actual horseshoe data, $T:C$ and $n:\mathbb N$.
For an additive-group object $A$, take cocycle maps
$c_3:A\to Z^n\operatorname{Hom}(T,H_3)$ and
$c_1:A\to Z^{n+1}\operatorname{Hom}(T,H_1)$, and a term map
$c_2:A\to\operatorname{Hom}(T,H_2^n)$. Require the original equations
$c_2;H.g^n=c_3;j_3$ and $(c_1;j_1);H.f^{n+1}=c_2;d_{H_2}$.
For $k_3=n$ and $k_1=n+1$, write $\rho_i=\operatorname{cocycleToExt}(T,H_i,k_i)$
and $\kappa_i=(H_i.\operatorname{isoRightDerivedObj}(\operatorname{Hom}(T,-),k_i))
\mathbin{\ll\!\gg}(\operatorname{homologyDataExt}(T,H_i,k_i)).\operatorname{homologyIso}$.
Let $\delta_n=H.\operatorname{delta}(\operatorname{Hom}(T,-),n,n+1,\mathrm{rfl})$.
These actual maps satisfy the typed equality $A\to\operatorname{Ext}^{n+1}(T,S_1)$:
$c_3;\rho_3;\kappa_3^{-1};\delta_n;\kappa_1=c_1;\rho_1$.

Source: derived here. -/
lemma horseshoePrimitive_extReader {S : ShortComplex C} {hS : S.ShortExact}
    (H : HorseshoeData S hS) (T : C) (n : ℕ) {A : AddCommGrpCat.{v}}
    (c₃ : A ⟶ cocyclesObj T H.res₃ n)
    (c₂ : A ⟶ (mappedCocomplex T H.res₂).X n)
    (c₁ : A ⟶ cocyclesObj T H.res₁ (n + 1))
    (h₂ : c₂ ≫ (H.mapped (preadditiveCoyoneda.obj (Opposite.op T))).g.f n =
      c₃ ≫ cocycleInclusion T H.res₃ n)
    (hboundary : (c₁ ≫ cocycleInclusion T H.res₁ (n + 1)) ≫
        (H.mapped (preadditiveCoyoneda.obj (Opposite.op T))).f.f (n + 1) =
      c₂ ≫ (mappedCocomplex T H.res₂).d n (n + 1)) :
    c₃ ≫ cocycleToExt T H.res₃ n ≫
        ((H.res₃.isoRightDerivedObj (preadditiveCoyoneda.obj (Opposite.op T)) n) ≪≫
          (homologyDataExt T H.res₃ n).homologyIso).inv ≫
        H.delta (preadditiveCoyoneda.obj (Opposite.op T)) n (n + 1) rfl ≫
        ((H.res₁.isoRightDerivedObj (preadditiveCoyoneda.obj (Opposite.op T)) (n + 1)) ≪≫
          (homologyDataExt T H.res₁ (n + 1)).homologyIso).hom =
      c₁ ≫ cocycleToExt T H.res₁ (n + 1) := by
  let F := preadditiveCoyoneda.obj (Opposite.op T)
  let hH := H.mapped_shortExact F
  have h₃ : (c₃ ≫ cocycleInclusion T H.res₃ n) ≫
      (mappedCocomplex T H.res₃).d n (n + 1) = 0 := by
    ext x
    change (c₃ x).val ≫ H.res₃.cocomplex.d n (n + 1) = 0
    exact (c₃ x).property
  have h₁ : (c₁ ≫ cocycleInclusion T H.res₁ (n + 1)) ≫
      (mappedCocomplex T H.res₁).d (n + 1) (n + 2) = 0 := by
    ext x
    change (c₁ x).val ≫ H.res₁.cocomplex.d (n + 1) (n + 2) = 0
    exact (c₁ x).property
  have hδ := hH.δ_eq n (n + 1) (ComplexShape.up_mk _ _ rfl)
    (c₃ ≫ cocycleInclusion T H.res₃ n) h₃ c₂ h₂
    (c₁ ≫ cocycleInclusion T H.res₁ (n + 1)) hboundary (n + 2)
    (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl))
  have hl₃ := cocycleTerm_liftCycles T H.res₃ n c₃ h₃
  have hl₁ := cocycleTerm_liftCycles T H.res₁ (n + 1) c₁ h₁
  rw [hl₃, hl₁] at hδ
  have hproj₃ := (homologyDataExt T H.res₃ n).π_comp_homologyIso_inv
  change cocycleToExt T H.res₃ n ≫ (homologyDataExt T H.res₃ n).homologyIso.inv =
    (homologyDataExt T H.res₃ n).cyclesIso.inv ≫
      (mappedCocomplex T H.res₃).homologyπ n at hproj₃
  simp only [Iso.trans_inv, Iso.trans_hom, HorseshoeData.delta, Category.assoc,
    Iso.inv_hom_id_assoc]
  calc
    _ = (c₃ ≫ (homologyDataExt T H.res₃ n).cyclesIso.inv ≫
        (mappedCocomplex T H.res₃).homologyπ n ≫ hH.δ n (n + 1)
          (ComplexShape.up_mk _ _ rfl)) ≫
        (homologyDataExt T H.res₁ (n + 1)).homologyIso.hom := by
      simpa only [Category.assoc] using congrArg (fun k => c₃ ≫ k ≫
        hH.δ n (n + 1) (ComplexShape.up_mk _ _ rfl) ≫
          (homologyDataExt T H.res₁ (n + 1)).homologyIso.hom) hproj₃
    _ = (c₁ ≫ (homologyDataExt T H.res₁ (n + 1)).cyclesIso.inv ≫
        (mappedCocomplex T H.res₁).homologyπ (n + 1)) ≫
        (homologyDataExt T H.res₁ (n + 1)).homologyIso.hom := by
      simpa only [Category.assoc] using congrArg (fun k => k ≫
        (homologyDataExt T H.res₁ (n + 1)).homologyIso.hom) hδ
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun k => c₁ ≫ k)
        (cocycleReader_homology_projection T H.res₁ (n + 1))

end CategoryTheory.DerivedCoyoneda
