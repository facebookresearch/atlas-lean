/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.HorseshoePrimitiveYonedaBoundary
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyonedaHorseshoePrimitiveReader
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyonedaModelIndependence
public import MathlibExt.CategoryTheory.Abelian.RightDerived.LongExact

/-!
# The original canonical Coyoneda comparison preserves the covariant boundary

The actual horseshoe row splitting supplies a middle lift of the full group of
third-term cocycles. Its differential lifts through the actual first-term kernel.
The native cycle object gives the left cocycle, without any connecting-law premise.

The primitive Ext-reader transport and original Yoneda product characteristic
give equality after the native epimorphic Ext quotient. This proves the boundary
square for every supplied horseshoe model. The existing model-independence theorem
identifies its charts with the original canonical natural isomorphism.

The endpoint-defined connecting map consequently has the same original Ext-one
characteristic and is independent of the supplied endpoint resolutions.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian HomologicalComplex
open CategoryTheory.DerivedCoyoneda

universe u v

namespace CategoryTheory.Functor.RightDerived

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]
  {S : ShortComplex C} {hS : S.ShortExact}

/-- **Every actual horseshoe model preserves the original covariant Ext-one boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$.
Let $S$ be short exact, $H$ actual horseshoe data, $T:C$ and $n:\mathbb N$.
Put $F=\operatorname{Hom}_C(T,-)$ in the native additive-group category and
$\kappa_i^k=(H_i.\mathrm{isoRightDerivedObj}(F,k))
\mathbin{\ll\!\gg}(\mathrm{homologyDataExt}(T,H_i,k)).\mathrm{homologyIso}$.
For the actual $\delta_H^n=H.\mathrm{delta}(F,n,n+1,\mathrm{rfl})$ and original
native class $[S]$, one has
$\delta_H^n;\kappa_1^{n+1}=\kappa_3^n;(e\mapsto e\cdot[S])$,
as maps $R^nF(S_3)\to\operatorname{Ext}^{n+1}(T,S_1)$.
The middle primitive and left cocycle are derived from the actual splitting and kernel.

Source: derived here. -/
lemma HorseshoeData.coyoneda_delta_modelIso (H : HorseshoeData S hS) (T : C) (n : ℕ) :
    H.delta (preadditiveCoyoneda.obj (Opposite.op T)) n (n + 1) rfl ≫
        ((H.res₁.isoRightDerivedObj (preadditiveCoyoneda.obj (Opposite.op T)) (n + 1)) ≪≫
          (homologyDataExt T H.res₁ (n + 1)).homologyIso).hom =
      ((H.res₃.isoRightDerivedObj (preadditiveCoyoneda.obj (Opposite.op T)) n) ≪≫
          (homologyDataExt T H.res₃ n).homologyIso).hom ≫
        AddCommGrpCat.ofHom (hS.extClass.postcomp T rfl) := by
  let F := preadditiveCoyoneda.obj (Opposite.op T)
  let M := H.mapped F
  let K₁ := mappedCocomplex T H.res₁
  let K₂ := mappedCocomplex T H.res₂
  let K₃ := mappedCocomplex T H.res₃
  let A := cocyclesObj T H.res₃ n
  let ρ₃ := cocycleToExt T H.res₃ n
  let ρ₁ := cocycleToExt T H.res₁ (n + 1)
  let κ₃ := (H.res₃.isoRightDerivedObj F n) ≪≫ (homologyDataExt T H.res₃ n).homologyIso
  let κ₁ := (H.res₁.isoRightDerivedObj F (n + 1)) ≪≫
    (homologyDataExt T H.res₁ (n + 1)).homologyIso
  let p := AddCommGrpCat.ofHom (hS.extClass.postcomp T rfl)
  let c₂ : A ⟶ K₂.X n := cocycleInclusion T H.res₃ n ≫ F.map (H.split n).s
  have h₂ : c₂ ≫ M.g.f n = cocycleInclusion T H.res₃ n := by
    change (cocycleInclusion T H.res₃ n ≫ F.map (H.split n).s) ≫ F.map (H.φg.f n) = _
    rw [Category.assoc, ← F.map_comp, (H.split n).s_g, F.map_id, Category.comp_id]
  have h₃ : cocycleInclusion T H.res₃ n ≫ K₃.d n (n + 1) = 0 := by
    apply AddCommGrpCat.hom_ext
    apply DFunLike.ext
    intro x
    change x.val ≫ H.res₃.cocomplex.d n (n + 1) = 0
    exact x.property
  have hH := H.mapped_shortExact F
  let row := M.map (HomologicalComplex.eval AddCommGrpCat.{v} (.up ℕ) (n + 1))
  have hr : row.ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact M).1 hH (n + 1)
  haveI : Mono row.f := hr.mono_f
  have hz : (c₂ ≫ K₂.d n (n + 1)) ≫ row.g = 0 := by
    change (c₂ ≫ K₂.d n (n + 1)) ≫ M.g.f (n + 1) = 0
    rw [Category.assoc, ← M.g.comm, ← Category.assoc, h₂]
    exact h₃
  let t₁ : A ⟶ K₁.X (n + 1) := hr.exact.lift (c₂ ≫ K₂.d n (n + 1)) hz
  have ht : t₁ ≫ M.f.f (n + 1) = c₂ ≫ K₂.d n (n + 1) :=
    hr.exact.lift_f _ hz
  have hr' := (HomologicalComplex.shortExact_iff_degreewise_shortExact M).1 hH (n + 2)
  haveI : Mono (M.f.f (n + 2)) := hr'.mono_f
  have htδ : t₁ ≫ K₁.d (n + 1) (n + 2) = 0 := by
    apply (cancel_mono (M.f.f (n + 2))).1
    rw [zero_comp]
    calc
      _ = t₁ ≫ (K₁.d (n + 1) (n + 2) ≫ M.f.f (n + 2)) := Category.assoc _ _ _
      _ = t₁ ≫ (M.f.f (n + 1) ≫ K₂.d (n + 1) (n + 2)) :=
        congrArg (fun f => t₁ ≫ f) (M.f.comm (n + 1) (n + 2)).symm
      _ = (t₁ ≫ M.f.f (n + 1)) ≫ K₂.d (n + 1) (n + 2) := (Category.assoc _ _ _).symm
      _ = (c₂ ≫ K₂.d n (n + 1)) ≫ K₂.d (n + 1) (n + 2) :=
        congrArg (fun f => f ≫ K₂.d (n + 1) (n + 2)) ht
      _ = c₂ ≫ (K₂.d n (n + 1) ≫ K₂.d (n + 1) (n + 2)) := Category.assoc _ _ _
      _ = 0 := by rw [K₂.d_comp_d, comp_zero]
  let c₁ : A ⟶ cocyclesObj T H.res₁ (n + 1) :=
    K₁.liftCycles t₁ (n + 2) (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)) htδ ≫
      (homologyDataExt T H.res₁ (n + 1)).cyclesIso.hom
  have hc₁ : c₁ ≫ cocycleInclusion T H.res₁ (n + 1) = t₁ := by
    change (K₁.liftCycles t₁ (n + 2)
      (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)) htδ ≫
        (homologyDataExt T H.res₁ (n + 1)).cyclesIso.hom) ≫
          (homologyDataExt T H.res₁ (n + 1)).i = t₁
    rw [Category.assoc, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i]
    exact HomologicalComplex.liftCycles_i (K := K₁) t₁ (n + 2) _ htδ
  have hb : (c₁ ≫ cocycleInclusion T H.res₁ (n + 1)) ≫ M.f.f (n + 1) =
      c₂ ≫ K₂.d n (n + 1) := by rw [hc₁]; exact ht
  have hreader : ρ₃ ≫ κ₃.inv ≫ H.delta F n (n + 1) rfl ≫ κ₁.hom = c₁ ≫ ρ₁ := by
    simpa only [Category.id_comp] using
      horseshoePrimitive_extReader H T n (𝟙 A) c₂ c₁
        (by simpa only [Category.id_comp] using h₂) hb
  have hproduct : c₁ ≫ ρ₁ = ρ₃ ≫ p := by
    apply AddCommGrpCat.hom_ext
    apply DFunLike.ext
    intro x
    have hg := congrArg (fun f : A ⟶ K₃.X n => f x) h₂
    have hbx := congrArg (fun f : A ⟶ K₂.X (n + 1) => f x) hb
    change c₂ x ≫ H.φg.f n = x.val at hg
    change (c₁ x).val ≫ H.φf.f (n + 1) =
      c₂ x ≫ H.res₂.cocomplex.d n (n + 1) at hbx
    change H.res₁.extMk (c₁ x).val (n + 2) rfl (c₁ x).property =
      (H.res₃.extMk x.val (n + 1) rfl x.property).comp hS.extClass rfl
    exact (H.primitive_extMk_comp_extClass T n x.val x.property
      (c₂ x) (c₁ x).val (c₁ x).property hg hbx).symm
  haveI : Epi ρ₃ := by
    change Epi (homologyDataExt T H.res₃ n).π
    infer_instance
  change H.delta F n (n + 1) rfl ≫ κ₁.hom = κ₃.hom ≫ p
  apply (cancel_epi (ρ₃ ≫ κ₃.inv)).1
  calc
    _ = ρ₃ ≫ κ₃.inv ≫ H.delta F n (n + 1) rfl ≫ κ₁.hom := by
      simp only [Category.assoc]
    _ = c₁ ≫ ρ₁ := hreader
    _ = ρ₃ ≫ p := hproduct
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **The existing canonical Coyoneda isomorphism preserves the covariant boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
injective resolutions and $\mathrm{HasExt}^{v}\ C$.
Let $S$ be short exact, $H$ actual horseshoe data, $T:C$ and $n:\mathbb N$.
Write $\kappa_T^k=\mathrm{rightDerivedCoyonedaIsoExtFunctorObj}(T,k)$ for the
existing canonical natural isomorphism and $\delta_H^n$ for the actual horseshoe map.
Then
$(\kappa_T^n)_{S_3};(e\mapsto e\cdot[S])
=\delta_H^n;(\kappa_T^{n+1})_{S_1}$.
These are maps $R^n\operatorname{Hom}(T,-)(S_3)\to\operatorname{Ext}^{n+1}(T,S_1)$.
The model-independent canonical comparison is the existing one.

Source: derived here. -/
lemma HorseshoeData.coyoneda_delta_canonical (H : HorseshoeData S hS) (T : C) (n : ℕ) :
    ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T n).app S.X₃).hom ≫
        AddCommGrpCat.ofHom (hS.extClass.postcomp T rfl) =
      H.delta (preadditiveCoyoneda.obj (Opposite.op T)) n (n + 1) rfl ≫
        ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T (n + 1)).app S.X₁).hom := by
  let F := preadditiveCoyoneda.obj (Opposite.op T)
  let κ₃ := (H.res₃.isoRightDerivedObj F n) ≪≫ (homologyDataExt T H.res₃ n).homologyIso
  let κ₁ := (H.res₁.isoRightDerivedObj F (n + 1)) ≪≫
    (homologyDataExt T H.res₁ (n + 1)).homologyIso
  have hk₃ : κ₃.hom = ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T n).app S.X₃).hom := by
    apply AddCommGrpCat.hom_ext
    apply DFunLike.ext
    intro x
    change rightDerivedCoyonedaObjAddEquiv T H.res₃ n x = _
    exact rightDerivedCoyonedaObjAddEquiv_eq_canonical T H.res₃ n x
  have hk₁ : κ₁.hom =
      ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T (n + 1)).app S.X₁).hom := by
    apply AddCommGrpCat.hom_ext
    apply DFunLike.ext
    intro x
    change rightDerivedCoyonedaObjAddEquiv T H.res₁ (n + 1) x = _
    exact rightDerivedCoyonedaObjAddEquiv_eq_canonical T H.res₁ (n + 1) x
  have h := H.coyoneda_delta_modelIso T n
  change H.delta F n (n + 1) rfl ≫ κ₁.hom =
    κ₃.hom ≫ AddCommGrpCat.ofHom (hS.extClass.postcomp T rfl) at h
  rw [hk₁, hk₃] at h
  exact h.symm

end CategoryTheory.Functor.RightDerived

namespace CategoryTheory.RightDerivedDelta

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]

/-- **The original endpoint-defined connecting map has the canonical Ext-one characteristic.**
Fix abelian $C$, injective resolutions and $\mathrm{HasExt}^{v}\ C$.
Let $S$ be short exact, $I_1,I_3$ supplied resolutions of its endpoints,
$T:C$ and $n:\mathbb N$. With the native $F=\operatorname{Hom}(T,-)$,
the existing endpoint-defined map $\mathrm{RDdelta}(F,n,S,I_1,I_3)$ satisfies
$\kappa_T^n(S_3);(e\mapsto e\cdot[S])
=\mathrm{RDdelta}(F,n,S,I_1,I_3);\kappa_T^{n+1}(S_1)$.
The compatible horseshoe is the existing native endpoint construction.

Source: derived here. -/
lemma coyoneda_RDdelta_canonical (S : ShortComplex C) (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (T : C) (n : ℕ) :
    ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T n).app S.X₃).hom ≫
        AddCommGrpCat.ofHom (hS.extClass.postcomp T rfl) =
      RDdelta (preadditiveCoyoneda.obj (Opposite.op T)) n S hS I₁ I₃ ≫
        ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T (n + 1)).app S.X₁).hom := by
  simpa only [RDdelta] using
    (Functor.RightDerived.HorseshoeData.ofEndpoints S hS I₁ I₃).coyoneda_delta_canonical T n

/-- **The same Coyoneda connecting map is independent of the supplied endpoint resolutions.**
Fix abelian $C$, injective resolutions, $\mathrm{HasExt}^{v}\ C$,
short exact $S$, $T:C$ and $n:\mathbb N$.
For arbitrary supplied endpoint resolutions $I_1,I_3,J_1,J_3$, one has
$\mathrm{RDdelta}(\operatorname{Hom}(T,-),n,S,I_1,I_3)
=\mathrm{RDdelta}(\operatorname{Hom}(T,-),n,S,J_1,J_3)$.
The original canonical Ext comparison gives the same characteristic for both maps.

Source: derived here. -/
lemma coyoneda_RDdelta_eq (S : ShortComplex C) (hS : S.ShortExact)
    (I₁ J₁ : InjectiveResolution S.X₁) (I₃ J₃ : InjectiveResolution S.X₃)
    (T : C) (n : ℕ) :
    RDdelta (preadditiveCoyoneda.obj (Opposite.op T)) n S hS I₁ I₃ =
      RDdelta (preadditiveCoyoneda.obj (Opposite.op T)) n S hS J₁ J₃ := by
  apply (cancel_mono ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T (n + 1)).app S.X₁).hom).1
  rw [← coyoneda_RDdelta_canonical S hS I₁ I₃ T n,
    ← coyoneda_RDdelta_canonical S hS J₁ J₃ T n]

end CategoryTheory.RightDerivedDelta
