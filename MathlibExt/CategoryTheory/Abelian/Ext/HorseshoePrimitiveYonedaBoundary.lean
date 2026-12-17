/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeIntegerAugmentation
public import MathlibExt.CategoryTheory.Abelian.Injective.IntegerCocycleExtMk
public import MathlibExt.CategoryTheory.Abelian.Ext.PrimitiveBoundaryAugmentationNaturality

/-!
# Original Yoneda products of actual horseshoe primitives

The given natural-number term equations extend to the same integer horseshoe
sequence. Native single-source cocycles then provide its actual cone primitive.
The positive derived boundary and all-degree augmentation characteristic identify
its two original Ext representatives.

The first augmentation is the original native quasi-isomorphism, so its shifted
map can be canceled. No canonical connecting square or Ext equality is an input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian HomologicalComplex
open CochainComplex CochainComplex.HomComplex

universe u v

namespace CategoryTheory.Functor.RightDerived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]
  {S : ShortComplex C} {hS : S.ShortExact}

private lemma integerDiagram_f_term (H : HorseshoeData S hS)
    {T : C} (k : ℕ) (f : T ⟶ H.res₁.cocomplex.X k) :
    (f ≫ (H.res₁.cochainComplexXIso k k rfl).inv) ≫
        H.integerDiagram.f.f (k : ℤ) =
      (f ≫ H.φf.f k) ≫ (H.res₂.cochainComplexXIso k k rfl).inv := by
  have h := H.firstResolutionHom.hom'_f (k : ℤ) k rfl
  change H.integerDiagram.f.f (k : ℤ) =
    (H.res₁.cochainComplexXIso k k rfl).hom ≫ H.φf.f k ≫
      (H.res₂.cochainComplexXIso k k rfl).inv at h
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private lemma integerDiagram_g_term (H : HorseshoeData S hS)
    {T : C} (k : ℕ) (f : T ⟶ H.res₂.cocomplex.X k) :
    (f ≫ (H.res₂.cochainComplexXIso k k rfl).inv) ≫
        H.integerDiagram.g.f (k : ℤ) =
      (f ≫ H.φg.f k) ≫ (H.res₃.cochainComplexXIso k k rfl).inv := by
  have h := H.secondResolutionHom.hom'_f (k : ℤ) k rfl
  change H.integerDiagram.g.f (k : ℤ) =
    (H.res₂.cochainComplexXIso k k rfl).hom ≫ H.φg.f k ≫
      (H.res₃.cochainComplexXIso k k rfl).inv at h
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private lemma integerDifferential_term {Y T : C} (I : InjectiveResolution Y)
    (n : ℕ) (f : T ⟶ I.cocomplex.X n) :
    (f ≫ (I.cochainComplexXIso n n rfl).inv) ≫
        I.cochainComplex.d (n : ℤ) (n + 1) =
      (f ≫ I.cocomplex.d n (n + 1)) ≫
        (I.cochainComplexXIso (n + 1) (n + 1) rfl).inv := by
  rw [InjectiveResolution.cochainComplex_d _ _ _ n (n + 1) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **Actual horseshoe primitives have the original positive Yoneda boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$
and $\mathrm{HasExt}^{v}\ C$.
Let $S$ be short exact, $H$ actual horseshoe data over $S$, $T:C$ and $n:\mathbb N$.
Take $f_3:T\to H_3^n$ and $f_1:T\to H_1^{n+1}$ with
$f_3;d_{H_3}^n=0$ and $f_1;d_{H_1}^{n+1}=0$, and an actual term lift
$f_2:T\to H_2^n$ satisfying
$f_2;H.\phi_g^n=f_3$ and
$f_1;H.\phi_f^{n+1}=f_2;d_{H_2}^n$.
For the original native Ext-one class $[S]$, one has
$\mathrm{extMk}_{H_3}(f_3)\cdot[S]=\mathrm{extMk}_{H_1}(f_1)$
in $\operatorname{Ext}^{n+1}_C(T,S_1)$.
The proof uses the actual integer extension, actual augmentation and positive cone primitive.

Source: derived here. -/
lemma HorseshoeData.primitive_extMk_comp_extClass
    (H : HorseshoeData S hS) (T : C) (n : ℕ)
    (f₃ : T ⟶ H.res₃.cocomplex.X n)
    (hf₃ : f₃ ≫ H.res₃.cocomplex.d n (n + 1) = 0)
    (f₂ : T ⟶ H.res₂.cocomplex.X n)
    (f₁ : T ⟶ H.res₁.cocomplex.X (n + 1))
    (hf₁ : f₁ ≫ H.res₁.cocomplex.d (n + 1) (n + 2) = 0)
    (hg : f₂ ≫ H.φg.f n = f₃)
    (hboundary : f₁ ≫ H.φf.f (n + 1) =
      f₂ ≫ H.res₂.cocomplex.d n (n + 1)) :
    (H.res₃.extMk f₃ (n + 1) rfl hf₃).comp hS.extClass rfl =
      H.res₁.extMk f₁ (n + 2) rfl hf₁ := by
  letI := HasDerivedCategory.standard C
  let E := H.integerDiagram
  let hE := H.integerDiagram_shortExact
  let a := H.integerAugmentation
  let Q := DerivedCategory.Q (C := C)
  let ξ₃ := H.res₃.extMk f₃ (n + 1) rfl hf₃
  let ξ₁ := H.res₁.extMk f₁ (n + 2) rfl hf₁
  let c₃ := H.res₃.integerCocycleOfCycle n f₃ hf₃
  let c₁ := H.res₁.integerCocycleOfCycle (n + 1) f₁ hf₁
  let t₂ := f₂ ≫ (H.res₂.cochainComplexXIso n n rfl).inv
  let c₂ := Cochain.fromSingleMk t₂ (zero_add (n : ℤ))
  have hb :
      (f₁ ≫ (H.res₁.cochainComplexXIso (n + 1) (n + 1) rfl).inv) ≫
          E.f.f (n + 1) =
        t₂ ≫ E.X₂.d (n : ℤ) (n + 1) := by
    calc
      _ = (f₁ ≫ H.φf.f (n + 1)) ≫
          (H.res₂.cochainComplexXIso (n + 1) (n + 1) rfl).inv :=
        integerDiagram_f_term H (n + 1) f₁
      _ = (f₂ ≫ H.res₂.cocomplex.d n (n + 1)) ≫
          (H.res₂.cochainComplexXIso (n + 1) (n + 1) rfl).inv :=
        congrArg (fun f => f ≫ (H.res₂.cochainComplexXIso (n + 1) (n + 1) rfl).inv)
          hboundary
      _ = _ := (integerDifferential_term H.res₂ n f₂).symm
  have hδ : δ (n : ℤ) (n + 1) c₂ =
      c₁.1.comp (Cochain.ofHom E.f) (add_zero (n + 1)) := by
    change δ (n : ℤ) (n + 1) (Cochain.fromSingleMk t₂ (zero_add (n : ℤ))) =
      (Cochain.fromSingleMk
        (f₁ ≫ (H.res₁.cochainComplexXIso (n + 1) (n + 1) rfl).inv)
          (zero_add ((n : ℤ) + 1))).comp (Cochain.ofHom E.f) (add_zero (n + 1))
    rw [Cochain.δ_fromSingleMk, ← Cochain.fromSingleMk_postcomp, hb]
  have hg' : t₂ ≫ E.g.f (n : ℤ) =
      f₃ ≫ (H.res₃.cochainComplexXIso n n rfl).inv := by
    calc
      _ = (f₂ ≫ H.φg.f n) ≫ (H.res₃.cochainComplexXIso n n rfl).inv :=
        integerDiagram_g_term H n f₂
      _ = _ := congrArg (fun f => f ≫ (H.res₃.cochainComplexXIso n n rfl).inv) hg
  have hg'' : c₂.comp (Cochain.ofHom E.g) (add_zero (n : ℤ)) = c₃.1 := by
    change (Cochain.fromSingleMk t₂ (zero_add (n : ℤ))).comp
      (Cochain.ofHom E.g) (add_zero (n : ℤ)) =
        Cochain.fromSingleMk (f₃ ≫ (H.res₃.cochainComplexXIso n n rfl).inv)
          (zero_add (n : ℤ))
    rw [← Cochain.fromSingleMk_postcomp, hg']
  have hp := CochainComplex.mappingConePrimitive_derived_positive_boundary
    E hE (n : ℤ) c₁ c₂ c₃ hδ hg''
  have hr₃ := H.res₃.integerCocycleOfCycle_extMk_hom n f₃ hf₃
  have hr₁ := H.res₁.integerCocycleOfCycle_extMk_hom (n + 1) f₁ hf₁
  change ShiftedHom.comp ξ₃.hom (ShiftedHom.mk₀ 0 rfl (Q.map a.τ₃))
    (zero_add (n : ℤ)) = ShiftedHom.map (Cocycle.equivHomShift.symm c₃) Q at hr₃
  change ShiftedHom.comp ξ₁.hom (ShiftedHom.mk₀ 0 rfl (Q.map a.τ₁))
    (zero_add ((n + 1 : ℕ) : ℤ)) =
      ShiftedHom.map (Cocycle.equivHomShift.symm c₁) Q at hr₁
  have ha := Abelian.originalExtBoundary_augmentation_allDegrees hS hE a n ξ₃
  have hpoint :
      ShiftedHom.comp (ξ₃.comp hS.extClass rfl).hom
          (ShiftedHom.mk₀ 0 rfl (Q.map a.τ₁)) (by omega) =
        ShiftedHom.comp ξ₁.hom (ShiftedHom.mk₀ 0 rfl (Q.map a.τ₁)) (by omega) := by
    calc
      _ = ShiftedHom.comp
          (ShiftedHom.comp ξ₃.hom (ShiftedHom.mk₀ 0 rfl (Q.map a.τ₃))
            (zero_add (n : ℤ))) (DerivedCategory.triangleOfSESδ hE) (by omega) := ha
      _ = ShiftedHom.comp (ShiftedHom.map (Cocycle.equivHomShift.symm c₃) Q)
          (DerivedCategory.triangleOfSESδ hE) (by omega) := by rw [hr₃]
      _ = ShiftedHom.map (Cocycle.equivHomShift.symm c₁) Q := hp
      _ = _ := hr₁.symm
  haveI : HomologicalComplex.QuasiIso a.τ₁ := H.integerAugmentation_quasiIso.1
  haveI : IsIso (Q.map a.τ₁) := inferInstance
  apply Abelian.Ext.ext
  apply (cancel_mono ((Q.map a.τ₁)⟦((n + 1 : ℕ) : ℤ)⟧')).1
  simpa only [ShiftedHom.comp_mk₀] using hpoint

end CategoryTheory.Functor.RightDerived
