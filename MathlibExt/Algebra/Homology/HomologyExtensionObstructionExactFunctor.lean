/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionObstruction
public import MathlibExt.Algebra.Homology.HomologyExtensionExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Exact functors and homology-extension obstructions

An exact zero-preserving functor F:C→D maps the canonical homology extension
class using the existing native map on Ext. Its endpoint transport is the
actual connecting-cokernel and connecting-kernel comparison.

If F is also full and faithful, it reflects the vanishing of the class and
both lifting obstructions. The proof reflects literal maps by F.preimage;
it does not assume injectivity of a desired Ext map or a splitting of the
target sequence. C,D, the shape and both Ext universes are independent.

The affine coordinates of actual lifts and extensions are preserved by
F. Additivity is derived from preservation of zero morphisms and finite
products, rather than imposed as another hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe e₁ e₂ u₁ u₂ v₁ v₂ w

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]

private theorem exists_lift_compare_iff {E : ShortComplex C} {T : ShortComplex D}
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.Full] [F.Faithful]
    (e : E.map F ≅ T) {A : C} (u : A ⟶ E.X₃) :
    (∃ l : A ⟶ E.X₂, l ≫ E.g = u) ↔
      ∃ l : F.obj A ⟶ T.X₂, l ≫ T.g = F.map u ≫ e.hom.τ₃ := by
  have h₃ : e.hom.τ₃ ≫ e.inv.τ₃ = 𝟙 (F.obj E.X₃) := by
    change (e.hom ≫ e.inv).τ₃ = (𝟙 (E.map F)).τ₃
    rw [e.hom_inv_id]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨F.map l ≫ e.hom.τ₂, ?_⟩
    rw [Category.assoc, e.hom.comm₂₃, ← Category.assoc, ← F.map_comp, hl]
  · rintro ⟨l, hl⟩
    refine ⟨F.preimage (l ≫ e.inv.τ₂), ?_⟩
    apply F.map_injective
    rw [F.map_comp, Functor.map_preimage]
    calc
      (l ≫ e.inv.τ₂) ≫ F.map E.g = (l ≫ T.g) ≫ e.inv.τ₃ := by
        rw [Category.assoc, e.inv.comm₂₃, ← Category.assoc]
      _ = (F.map u ≫ e.hom.τ₃) ≫ e.inv.τ₃ := by rw [hl]
      _ = F.map u := by rw [Category.assoc, h₃, Category.comp_id]

private theorem exists_extension_compare_iff
    {E : ShortComplex C} {T : ShortComplex D}
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.Full] [F.Faithful]
    (e : E.map F ≅ T) {A : C} (v : E.X₁ ⟶ A) :
    (∃ r : E.X₂ ⟶ A, E.f ≫ r = v) ↔
      ∃ r : T.X₂ ⟶ F.obj A, T.f ≫ r = e.inv.τ₁ ≫ F.map v := by
  have h₁ : e.hom.τ₁ ≫ e.inv.τ₁ = 𝟙 (F.obj E.X₁) := by
    change (e.hom ≫ e.inv).τ₁ = (𝟙 (E.map F)).τ₁
    rw [e.hom_inv_id]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨e.inv.τ₂ ≫ F.map r, ?_⟩
    rw [← Category.assoc, ← e.inv.comm₁₂, Category.assoc, ← F.map_comp, hr]
  · rintro ⟨r, hr⟩
    refine ⟨F.preimage (e.hom.τ₂ ≫ r), ?_⟩
    apply F.map_injective
    rw [F.map_comp, Functor.map_preimage]
    calc
      F.map E.f ≫ (e.hom.τ₂ ≫ r) = e.hom.τ₁ ≫ (T.f ≫ r) := by
        rw [← Category.assoc, ← e.hom.comm₁₂, Category.assoc]
      _ = e.hom.τ₁ ≫ (e.inv.τ₁ ≫ F.map v) := by rw [hr]
      _ = F.map v := by rw [← Category.assoc, h₁, Category.id_comp]

section ShortExactSequences

variable {E : ShortComplex C}

/-- Let E be short exact in abelian C and F:C→D preserve zero morphisms
and finite limits and colimits, with D abelian and F full and faithful.
The class of E vanishes in Ext¹_C exactly when that of E.map F vanishes
in Ext¹_D. The two Ext universes are independent, and neither projectivity
nor injectivity preservation is required. -/
theorem extClass_eq_zero_iff_map_of_full_faithful
    [HasExt.{e₁} C] [HasExt.{e₂} D] (hE : E.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Full] [F.Faithful] :
    (hE.extClass : Ext.{e₁} E.X₃ E.X₁ 1) = 0 ↔
      ((hE.map_of_exact F).extClass : Ext.{e₂} (F.obj E.X₃) (F.obj E.X₁) 1) = 0 := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (extClass_eq_zero_iff_exists_section hE).1 h
    apply (extClass_eq_zero_iff_exists_section (hE.map_of_exact F)).2
    refine ⟨F.map s, ?_⟩
    change F.map s ≫ F.map E.g = 𝟙 (F.obj E.X₃)
    rw [← F.map_comp, hs, F.map_id]
  · intro h
    obtain ⟨s, hs⟩ := (extClass_eq_zero_iff_exists_section (hE.map_of_exact F)).1 h
    apply (extClass_eq_zero_iff_exists_section hE).2
    refine ⟨F.preimage s, ?_⟩
    apply F.map_injective
    rw [F.map_comp, Functor.map_preimage, F.map_id]
    exact hs

/-- For a short exact sequence E and a full faithful exact zero-preserving
F:C→D between abelian categories, the native image of [E] in Ext¹_D
is zero exactly when [E] is zero in Ext¹_C. Additivity is earned from
finite-product preservation, and the two Ext worlds may differ. -/
theorem extClass_mapExactFunctor_eq_zero_iff
    [HasExt.{e₁} C] [HasExt.{e₂} D] (hE : E.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Full] [F.Faithful] :
    letI : F.Additive := Functor.additive_of_preserves_binary_products F
    (hE.extClass : Ext.{e₁} E.X₃ E.X₁ 1).mapExactFunctor F = 0 ↔
      (hE.extClass : Ext.{e₁} E.X₃ E.X₁ 1) = 0 := by
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  rw [Ext.mapExactFunctor_extClass]
  exact (extClass_eq_zero_iff_map_of_full_faithful hE F).symm

/-- For E short exact in abelian C and exact zero-preserving F:C→D,
mapping the actual lift a≫E.f+l₀ is the lift with parameters F.map a
and F.map l₀ in E.map F. No fullness or faithfulness is needed. -/
theorem liftEquiv_map_val (hE : E.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A : C} (l₀ : A ⟶ E.X₂) (a : A ⟶ E.X₁) :
    F.map (liftEquiv hE l₀ a).val =
      (liftEquiv (hE.map_of_exact F) (F.map l₀) (F.map a)).val := by
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  rw [liftEquiv_val, liftEquiv_val]
  exact (F.map_add (a ≫ E.f) l₀).trans
    (congrArg (fun z : F.obj A ⟶ F.obj E.X₂ => z + F.map l₀) (F.map_comp a E.f))

/-- For E short exact in abelian C and exact zero-preserving F:C→D,
the native inverse coordinate of a lift is carried to the inverse
coordinate of its actual F-mapped lift in E.map F. This uses the
preserved monomorphism F.map E.f, without a coordinate certificate. -/
theorem liftEquiv_map_coordinate (hE : E.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A : C} (l₀ : A ⟶ E.X₂)
    (l : {l : A ⟶ E.X₂ // l ≫ E.g = l₀ ≫ E.g}) :
    F.map ((liftEquiv hE l₀).symm l) =
      (liftEquiv (hE.map_of_exact F) (F.map l₀)).symm
        ⟨F.map l.val, (F.map_comp l.val E.g).symm.trans
          ((congrArg F.map l.property).trans (F.map_comp l₀ E.g))⟩ := by
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  letI := (hE.map_of_exact F).mono_f
  apply (cancel_mono (F.map E.f)).1
  rw [liftEquiv_symm_comp_f]
  exact (F.map_comp _ E.f).symm.trans
    ((congrArg F.map (liftEquiv_symm_comp_f hE l₀ l)).trans F.map_sub)

/-- For E short exact in abelian C and exact zero-preserving F:C→D,
mapping the actual extension E.g≫a+r₀ is the extension with parameters
F.map a and F.map r₀ in E.map F, without fullness or faithfulness. -/
theorem extensionEquiv_map_val (hE : E.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A : C} (r₀ : E.X₂ ⟶ A) (a : E.X₃ ⟶ A) :
    F.map (extensionEquiv hE r₀ a).val =
      (extensionEquiv (hE.map_of_exact F) (F.map r₀) (F.map a)).val := by
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  rw [extensionEquiv_val, extensionEquiv_val]
  exact (F.map_add (E.g ≫ a) r₀).trans
    (congrArg (fun z : F.obj E.X₂ ⟶ F.obj A => z + F.map r₀) (F.map_comp E.g a))

/-- For E short exact in abelian C and exact zero-preserving F:C→D,
the native inverse coordinate of an extension is carried to that of
its F-mapped extension. The factorization follows from the preserved
epimorphism F.map E.g and literal composition equations. -/
theorem extensionEquiv_map_coordinate (hE : E.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A : C} (r₀ : E.X₂ ⟶ A)
    (r : {r : E.X₂ ⟶ A // E.f ≫ r = E.f ≫ r₀}) :
    F.map ((extensionEquiv hE r₀).symm r) =
      (extensionEquiv (hE.map_of_exact F) (F.map r₀)).symm
        ⟨F.map r.val, (F.map_comp E.f r.val).symm.trans
          ((congrArg F.map r.property).trans (F.map_comp E.f r₀))⟩ := by
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  letI := (hE.map_of_exact F).epi_g
  apply (cancel_epi (F.map E.g)).1
  rw [g_comp_extensionEquiv_symm]
  exact (F.map_comp E.g _).symm.trans
    ((congrArg F.map (g_comp_extensionEquiv_symm hE r₀ r)).trans F.map_sub)

end ShortExactSequences

section HomologyExtensions

variable {I : Type w} {c : ComplexShape I}
  {S : ShortComplex (HomologicalComplex C c)}

/-- Let S be short exact in abelian C, k→i→j actual shape arrows,
and exact zero-preserving F:C→D with D abelian. The native image of
the canonical extension class is transported to the mapped homology
extension by the actual connecting-cokernel and kernel comparisons.
The Ext worlds e₁,e₂ are independent; no splitting is assumed. -/
theorem homologyExtensionClass_mapExactFunctor
    [HasExt.{e₁} C] [HasExt.{e₂} D] (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j) :
    letI : F.Additive := Functor.additive_of_preserves_binary_products F
    ((homologyExtensionClass hS k i j hki hij :
        Ext.{e₁} (kernel (hS.δ i j hij)) (cokernel (hS.δ k i hki)) 1).mapExactFunctor F).comp
        (Ext.mk₀ (connectingCokernelMapFunctorIso hS F k i hki).hom) (add_zero 1) =
      (Ext.mk₀ (connectingKernelMapFunctorIso hS F i j hij).hom).comp
        (homologyExtensionClass (hS.map_of_exact (F.mapHomologicalComplex c))
          k i j hki hij) (zero_add 1) := by
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  let E : ShortComplex C := hS.homologyExtensionSequence k i j hki hij
  let hE : E.ShortExact := hS.homologyExtensionSequence_shortExact k i j hki hij
  let T : ShortComplex D :=
    (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence k i j hki hij
  let hT : T.ShortExact :=
    (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence_shortExact
      k i j hki hij
  let e : E.map F ≅ T := homologyExtensionMapFunctorIso hS F k i j hki hij
  have h := (hE.map_of_exact F).extClass_naturality hT e.hom
  have h₁ : e.hom.τ₁ = (connectingCokernelMapFunctorIso hS F k i hki).hom :=
    homologyExtensionMapFunctorIso_hom_τ₁ hS F k i j hki hij
  have h₃ : e.hom.τ₃ = (connectingKernelMapFunctorIso hS F i j hij).hom :=
    homologyExtensionMapFunctorIso_hom_τ₃ hS F k i j hki hij
  rw [← Ext.mapExactFunctor_extClass F hE, h₁, h₃] at h
  exact h

/-- For a short exact sequence S of c-complexes in abelian C, actual arrows
k→i→j and a full faithful exact zero-preserving F:C→D, the lifting
obstruction of u:A→ker δᵢ,ⱼ vanishes exactly when the obstruction of
F.map u followed by the canonical kernel comparison vanishes for the
mapped sequence. The category, shape and Ext worlds are independent. -/
theorem homologyExtension_lift_obstruction_map_iff
    [HasExt.{e₁} C] [HasExt.{e₂} D] (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Full] [F.Faithful] (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j)
    {A : C} (u : A ⟶ kernel (hS.δ i j hij)) :
    (Ext.mk₀ u).comp (homologyExtensionClass hS k i j hki hij) (zero_add 1) = 0 ↔
      (Ext.mk₀ (F.map u ≫ (connectingKernelMapFunctorIso hS F i j hij).hom)).comp
        (homologyExtensionClass (hS.map_of_exact (F.mapHomologicalComplex c))
          k i j hki hij) (zero_add 1) = 0 := by
  let E : ShortComplex C := hS.homologyExtensionSequence k i j hki hij
  let hE : E.ShortExact := hS.homologyExtensionSequence_shortExact k i j hki hij
  let T : ShortComplex D :=
    (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence k i j hki hij
  let hT : T.ShortExact :=
    (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence_shortExact
      k i j hki hij
  let e : E.map F ≅ T := homologyExtensionMapFunctorIso hS F k i j hki hij
  have h := exists_lift_compare_iff F e u
  have h₃ : e.hom.τ₃ = (connectingKernelMapFunctorIso hS F i j hij).hom :=
    homologyExtensionMapFunctorIso_hom_τ₃ hS F k i j hki hij
  rw [h₃] at h
  exact (exists_lift_iff_extClass_comp_eq_zero hE u).symm.trans
    (h.trans (exists_lift_iff_extClass_comp_eq_zero hT _))

/-- For S short exact in abelian C, actual k→i→j and full faithful exact
zero-preserving F:C→D, the obstruction to extending v:coker δₖ,ᵢ→A
vanishes exactly when the mapped obstruction vanishes. Its target map is
the inverse cokernel comparison followed by F.map v, not an assumed lift
or a supplied commutation square. The Ext worlds e₁,e₂ may differ. -/
theorem homologyExtension_extension_obstruction_map_iff
    [HasExt.{e₁} C] [HasExt.{e₂} D] (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Full] [F.Faithful] (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j)
    {A : C} (v : cokernel (hS.δ k i hki) ⟶ A) :
    (homologyExtensionClass hS k i j hki hij).comp (Ext.mk₀ v) (add_zero 1) = 0 ↔
      (homologyExtensionClass (hS.map_of_exact (F.mapHomologicalComplex c))
          k i j hki hij).comp
        (Ext.mk₀ ((connectingCokernelMapFunctorIso hS F k i hki).inv ≫ F.map v))
        (add_zero 1) = 0 := by
  let E : ShortComplex C := hS.homologyExtensionSequence k i j hki hij
  let hE : E.ShortExact := hS.homologyExtensionSequence_shortExact k i j hki hij
  let T : ShortComplex D :=
    (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence k i j hki hij
  let hT : T.ShortExact :=
    (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence_shortExact
      k i j hki hij
  let e : E.map F ≅ T := homologyExtensionMapFunctorIso hS F k i j hki hij
  let e₁ := connectingCokernelMapFunctorIso hS F k i hki
  have hh₁ : e.hom.τ₁ = e₁.hom :=
    homologyExtensionMapFunctorIso_hom_τ₁ hS F k i j hki hij
  have hi₁ : e.inv.τ₁ = e₁.inv := by
    apply (cancel_mono e₁.hom).1
    have h : e.inv.τ₁ ≫ e₁.hom = 𝟙 T.X₁ := by
      rw [← hh₁]
      change (e.inv ≫ e.hom).τ₁ = (𝟙 T).τ₁
      rw [e.inv_hom_id]
    rw [h, e₁.inv_hom_id]
  have h := exists_extension_compare_iff F e v
  rw [hi₁] at h
  exact (exists_extension_iff_extClass_comp_eq_zero hE v).symm.trans
    (h.trans (exists_extension_iff_extClass_comp_eq_zero hT _))

/-- Full faithful exact zero-preserving F:C→D reflects splitting of the
canonical homology extension at actual arrows k→i→j. Equivalently its
Ext¹ class vanishes before F exactly when the mapped homology extension
class vanishes afterward. No projective, flat or desired-isomorphism
hypothesis is imposed, and the Ext universes may be independent. -/
theorem homologyExtensionClass_eq_zero_iff_map_of_full_faithful
    [HasExt.{e₁} C] [HasExt.{e₂} D] (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Full] [F.Faithful] (k i j : I) (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyExtensionClass hS k i j hki hij = 0 ↔
      homologyExtensionClass (hS.map_of_exact (F.mapHomologicalComplex c))
        k i j hki hij = 0 := by
  let E : ShortComplex C := hS.homologyExtensionSequence k i j hki hij
  let hE : E.ShortExact := hS.homologyExtensionSequence_shortExact k i j hki hij
  let T : ShortComplex D :=
    (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence k i j hki hij
  let hT : T.ShortExact :=
    (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence_shortExact
      k i j hki hij
  let e : E.map F ≅ T := homologyExtensionMapFunctorIso hS F k i j hki hij
  constructor
  · intro h
    have hm : ((hE.map_of_exact F).extClass :
        Ext.{e₂} (F.obj E.X₃) (F.obj E.X₁) 1) = 0 :=
      (extClass_eq_zero_iff_map_of_full_faithful hE F).1 h
    obtain ⟨s⟩ := (extClass_eq_zero_iff_nonempty_splitting (hE.map_of_exact F)).1 hm
    exact (extClass_eq_zero_iff_nonempty_splitting hT).2 ⟨s.ofIso e⟩
  · intro h
    obtain ⟨s⟩ := (extClass_eq_zero_iff_nonempty_splitting hT).1 h
    have hm : ((hE.map_of_exact F).extClass :
        Ext.{e₂} (F.obj E.X₃) (F.obj E.X₁) 1) = 0 :=
      (extClass_eq_zero_iff_nonempty_splitting (hE.map_of_exact F)).2 ⟨s.ofIso e.symm⟩
    exact (extClass_eq_zero_iff_map_of_full_faithful hE F).2 hm

end HomologyExtensions

end CategoryTheory.ShortComplex.ShortExact
