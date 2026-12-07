/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
import Mathlib.Tactic.CategoryTheory.Slice

/-!
# Cap coherence in an arbitrary bicategory

The cap square, loop-pasting factors and finite two- and three-square envelopes
retain the genuine unitors, chosen inverse caps and arbitrary noninvertible
comparison cells. They require no Bicat or tricategory data.

Three arbitrary cap morphisms, which need not be invertible, can also be
reassociated along the native associator without changing the resulting fold.

These declarations are shared by the middle-unitor and pentagonator
constructions. Their original names and complete proofs are retained in this
neutral owner; no parallel implementation is kept in either consumer.
-/

public section

/-! Generic reordering of two arbitrary cap morphisms. -/

namespace CategoryTheory.Bicategory
universe w v u
public theorem k5Cap_order
    {B : Type u} [Bicategory.{w, v} B] {a : B}
    {z r : a ⟶ a} (k : z ⟶ 𝟙 a) (kr : r ⟶ 𝟙 a) :
    (z ◁ kr) ≫ (ρ_ z).hom ≫ k = (k ▷ r) ≫ (λ_ r).hom ≫ kr := by
  have hRight : (ρ_ z).hom ≫ k = k ▷ 𝟙 a ≫ (ρ_ (𝟙 a)).hom :=
    (rightUnitor_naturality k).symm
  have hExchange : (z ◁ kr) ≫ k ▷ 𝟙 a = (k ▷ r) ≫ (𝟙 a ◁ kr) :=
    whisker_exchange k kr
  have hLeft : (𝟙 a ◁ kr) ≫ (ρ_ (𝟙 a)).hom = (λ_ r).hom ≫ kr := by
    rw [← unitors_equal]
    exact leftUnitor_naturality kr
  calc
    _ = (z ◁ kr) ≫ (k ▷ 𝟙 a ≫ (ρ_ (𝟙 a)).hom) := by rw [hRight]
    _ = (k ▷ r) ≫ ((𝟙 a ◁ kr) ≫ (ρ_ (𝟙 a)).hom) := by
      rw [← Category.assoc, hExchange, Category.assoc]
    _ = _ := by rw [hLeft]

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open CategoryTheory
open scoped Bicategory

universe u v w

/-- Reassociation of three arbitrary cap morphisms. No invertibility or
tricategory coherence hypothesis is needed. -/
public theorem cap_associator_hom
    {B : Type u} [Bicategory.{w, v} B] {x : B}
    (p q r : x ⟶ x) (cp : p ⟶ 𝟙 x) (cq : q ⟶ 𝟙 x) (cr : r ⟶ 𝟙 x) :
    (α_ p q r).hom ≫ (cp ▷ (q ≫ r)) ≫ (λ_ (q ≫ r)).hom ≫
      (cq ▷ r) ≫ (λ_ r).hom ≫ cr =
      (((cp ▷ q) ≫ (λ_ q).hom ≫ cq) ▷ r) ≫ (λ_ r).hom ≫ cr := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% (associator_naturality_left cp q r),
    ← reassoc_of% (leftUnitor_whiskerRight q r)]

/-- The literal Iso-cap square is natural in an arbitrary two-cell. -/
public theorem muCapSquare_naturality
    {C : Type u} [Bicategory.{w, v} C] {x y : C}
    (r0 : x ⟶ x) (r1 : y ⟶ y) (K0 : r0 ≅ 𝟙 x) (K1 : r1 ≅ 𝟙 y)
    {h h' : x ⟶ y} (chi : h ⟶ h') :
    let j0 : x ⟶ x := 𝟙 x
    let j1 : y ⟶ y := 𝟙 y
    let beta : (q : x ⟶ y) → (q ≫ j1) ⟶ (j0 ≫ q) :=
      fun q => (ρ_ q).hom ≫ (λ_ q).inv
    let nu : (q : x ⟶ y) → (q ≫ r1) ⟶ (r0 ≫ q) :=
      fun q => q ◁ K1.hom ≫ beta q ≫ K0.inv ▷ q
    nu h ≫ (r0 ◁ chi) = (chi ▷ r1) ≫ nu h' := by
  intro j0 j1 beta nu
  have hNegative :
      (K0.inv ▷ h) ≫ (r0 ◁ chi) = (j0 ◁ chi) ≫ (K0.inv ▷ h') :=
    (whisker_exchange K0.inv chi).symm
  have hLeft :
      (λ_ h).inv ≫ (j0 ◁ chi) = chi ≫ (λ_ h').inv :=
    (leftUnitor_inv_naturality chi).symm
  have hRight :
      (ρ_ h).hom ≫ chi = (chi ▷ j1) ≫ (ρ_ h').hom :=
    (rightUnitor_naturality chi).symm
  have hBeta : beta h ≫ (j0 ◁ chi) = (chi ▷ j1) ≫ beta h' := by
    calc
      _ = (ρ_ h).hom ≫ ((λ_ h).inv ≫ (j0 ◁ chi)) := by
        simp only [beta, Category.assoc]
      _ = (ρ_ h).hom ≫ chi ≫ (λ_ h').inv := by rw [hLeft]
      _ = (chi ▷ j1) ≫ (ρ_ h').hom ≫ (λ_ h').inv := by
        have hContext := congrArg
          (fun gamma : (h ≫ j1) ⟶ h' => gamma ≫ (λ_ h').inv) hRight
        simpa only [Category.assoc] using hContext
      _ = (chi ▷ j1) ≫ beta h' := rfl
  have hPositive :
      (h ◁ K1.hom) ≫ (chi ▷ j1) =
        (chi ▷ r1) ≫ (h' ◁ K1.hom) :=
    whisker_exchange chi K1.hom
  calc
    nu h ≫ (r0 ◁ chi) =
        (h ◁ K1.hom) ≫ beta h ≫ ((K0.inv ▷ h) ≫ (r0 ◁ chi)) := by
      simp only [nu, Category.assoc]
    _ = (h ◁ K1.hom) ≫ beta h ≫ (j0 ◁ chi) ≫ (K0.inv ▷ h') := by
      rw [hNegative]
    _ = (h ◁ K1.hom) ≫ (chi ▷ j1) ≫ beta h' ≫ (K0.inv ▷ h') := by
      have hContext := congrArg
        (fun gamma : (h ≫ j1) ⟶ (j0 ≫ h') =>
          (h ◁ K1.hom) ≫ gamma ≫ (K0.inv ▷ h')) hBeta
      simpa only [Category.assoc] using hContext
    _ = (chi ▷ r1) ≫ (h' ◁ K1.hom) ≫ beta h' ≫ (K0.inv ▷ h') := by
      have hContext := congrArg
        (fun gamma : (h ≫ r1) ⟶ (h' ≫ j1) =>
          gamma ≫ beta h' ≫ (K0.inv ▷ h')) hPositive
      simpa only [Category.assoc] using hContext
    _ = (chi ▷ r1) ≫ nu h' := by simp only [nu]

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open CategoryTheory
open scoped Bicategory

universe u v w

/-- Move the genuine left loop caps out of the original inner five-factor paste. -/
public theorem muCanonical_innerFactor
    {C : Type u} [instC : Bicategory.{w, v} C] {x y : C}
    (h : x ⟶ y) (l0 : x ⟶ x) (l1 : y ⟶ y)
    (KL0 : l0 ≅ 𝟙 x) (KL1 : l1 ≅ 𝟙 y) :
    let j0 : x ⟶ x := 𝟙 x
    let j1 : y ⟶ y := 𝟙 y
    let beta : (h ≫ j1) ⟶ (j0 ≫ h) := (ρ_ h).hom ≫ (λ_ h).inv
    let NL : (h ≫ l1) ⟶ (l0 ≫ h) :=
      h ◁ KL1.hom ≫ beta ≫ KL0.inv ▷ h
    let CL0 : @Iso (x ⟶ x) (@Bicategory.homCategory C instC x x)
        (j0 ≫ l0) (j0 ≫ j0) := whiskerLeftIso j0 KL0
    let CL1 : @Iso (y ⟶ y) (@Bicategory.homCategory C instC y y)
        (j1 ≫ l1) (j1 ≫ j1) := whiskerLeftIso j1 KL1
    let B23 : (h ≫ (j1 ≫ l1)) ⟶ ((j0 ≫ l0) ≫ h) :=
      (α_ h j1 l1).inv ≫ beta ▷ l1 ≫ (α_ j0 h l1).hom ≫
        j0 ◁ NL ≫ (α_ j0 l0 h).inv
    let BJ : (h ≫ (j1 ≫ j1)) ⟶ ((j0 ≫ j0) ≫ h) :=
      (α_ h j1 j1).inv ≫ beta ▷ j1 ≫ (α_ j0 h j1).hom ≫
        j0 ◁ beta ≫ (α_ j0 j0 h).inv
    B23 = (h ◁ CL1.hom) ≫ BJ ≫ (CL0.inv ▷ h) := by
  intro j0 j1 beta NL CL0 CL1 B23 BJ
  have hExpand : j0 ◁ NL =
      j0 ◁ (h ◁ KL1.hom) ≫ j0 ◁ beta ≫ j0 ◁ (KL0.inv ▷ h) := by
    dsimp only [NL]
    rw [whiskerLeft_comp, whiskerLeft_comp]
  have h1 :
      (α_ j0 h l1).hom ≫ j0 ◁ (h ◁ KL1.hom) =
        (j0 ≫ h) ◁ KL1.hom ≫ (α_ j0 h j1).hom :=
    (associator_naturality_right j0 h KL1.hom).symm
  have h2 :
      beta ▷ l1 ≫ (j0 ≫ h) ◁ KL1.hom =
        (h ≫ j1) ◁ KL1.hom ≫ beta ▷ j1 :=
    (whisker_exchange beta KL1.hom).symm
  have h3 :
      (α_ h j1 l1).inv ≫ (h ≫ j1) ◁ KL1.hom =
        h ◁ (j1 ◁ KL1.hom) ≫ (α_ h j1 j1).inv :=
    (associator_inv_naturality_right h j1 KL1.hom).symm
  have h4 :
      j0 ◁ (KL0.inv ▷ h) ≫ (α_ j0 l0 h).inv =
        (α_ j0 j0 h).inv ≫ (j0 ◁ KL0.inv) ▷ h :=
    associator_inv_naturality_middle j0 KL0.inv h
  dsimp only [B23, BJ, CL0, CL1]
  simp only [whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [hExpand]
  -- Preserve beta as one displayed generator; expand only the defined NL.
  slice_lhs 3 4 => rw [h1]
  slice_lhs 2 3 => rw [h2]
  slice_lhs 1 2 => rw [h3]
  slice_lhs 6 7 => rw [h4]
  simp only [Category.assoc]

end CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory

open CategoryTheory
open scoped Bicategory

universe u v w

/-- Pull all four genuine loop caps out of the original nested canonical paste. -/
public theorem muCanonical_outerFactor
    {C : Type u} [instC : Bicategory.{w, v} C] {x y : C}
    (h : x ⟶ y) (r0 l0 : x ⟶ x) (r1 l1 : y ⟶ y)
    (KR0 : r0 ≅ 𝟙 x) (KR1 : r1 ≅ 𝟙 y)
    (KL0 : l0 ≅ 𝟙 x) (KL1 : l1 ≅ 𝟙 y) :
    let j0 : x ⟶ x := 𝟙 x
    let j1 : y ⟶ y := 𝟙 y
    let beta : (h ≫ j1) ⟶ (j0 ≫ h) := (ρ_ h).hom ≫ (λ_ h).inv
    let NR : (h ≫ r1) ⟶ (r0 ≫ h) :=
      h ◁ KR1.hom ≫ beta ≫ KR0.inv ▷ h
    let NL : (h ≫ l1) ⟶ (l0 ≫ h) :=
      h ◁ KL1.hom ≫ beta ≫ KL0.inv ▷ h
    let a0 : x ⟶ x := j0 ≫ l0
    let a1 : y ⟶ y := j1 ≫ l1
    let abar0 : x ⟶ x := j0 ≫ j0
    let abar1 : y ⟶ y := j1 ≫ j1
    let CL0 : @Iso (x ⟶ x) (@Bicategory.homCategory C instC x x) a0 abar0 :=
      whiskerLeftIso j0 KL0
    let CL1 : @Iso (y ⟶ y) (@Bicategory.homCategory C instC y y) a1 abar1 :=
      whiskerLeftIso j1 KL1
    let C0 : @Iso (x ⟶ x) (@Bicategory.homCategory C instC x x)
        (r0 ≫ a0) (j0 ≫ abar0) :=
      whiskerRightIso KR0 a0 ≪≫ whiskerLeftIso j0 CL0
    let C1 : @Iso (y ⟶ y) (@Bicategory.homCategory C instC y y)
        (r1 ≫ a1) (j1 ≫ abar1) :=
      whiskerRightIso KR1 a1 ≪≫ whiskerLeftIso j1 CL1
    let B23 : (h ≫ a1) ⟶ (a0 ≫ h) :=
      (α_ h j1 l1).inv ≫ beta ▷ l1 ≫ (α_ j0 h l1).hom ≫
        j0 ◁ NL ≫ (α_ j0 l0 h).inv
    let BJ : (h ≫ abar1) ⟶ (abar0 ≫ h) :=
      (α_ h j1 j1).inv ≫ beta ▷ j1 ≫ (α_ j0 h j1).hom ≫
        j0 ◁ beta ≫ (α_ j0 j0 h).inv
    let Xi : (h ≫ (r1 ≫ a1)) ⟶ ((r0 ≫ a0) ≫ h) :=
      (α_ h r1 a1).inv ≫ NR ▷ a1 ≫ (α_ r0 h a1).hom ≫
        r0 ◁ B23 ≫ (α_ r0 a0 h).inv
    let XiJ : (h ≫ (j1 ≫ abar1)) ⟶ ((j0 ≫ abar0) ≫ h) :=
      (α_ h j1 abar1).inv ≫ beta ▷ abar1 ≫ (α_ j0 h abar1).hom ≫
        j0 ◁ BJ ≫ (α_ j0 abar0 h).inv
    Xi = (h ◁ C1.hom) ≫ XiJ ≫ (C0.inv ▷ h) := by
  intro j0 j1 beta NR NL a0 a1 abar0 abar1 CL0 CL1 C0 C1 B23 BJ Xi XiJ
  let Psi : (h ≫ (j1 ≫ a1)) ⟶ ((j0 ≫ a0) ≫ h) :=
    (α_ h j1 a1).inv ≫ beta ▷ a1 ≫ (α_ j0 h a1).hom ≫
      j0 ◁ B23 ≫ (α_ j0 a0 h).inv
  have hExpandNR : NR ▷ a1 =
      (h ◁ KR1.hom) ▷ a1 ≫ beta ▷ a1 ≫ (KR0.inv ▷ h) ▷ a1 := by
    dsimp only [NR]
    rw [comp_whiskerRight, comp_whiskerRight]
  have k1 :
      (KR0.inv ▷ h) ▷ a1 ≫ (α_ r0 h a1).hom =
        (α_ j0 h a1).hom ≫ KR0.inv ▷ (h ≫ a1) :=
    associator_naturality_left KR0.inv h a1
  have k2 :
      KR0.inv ▷ (h ≫ a1) ≫ r0 ◁ B23 =
        j0 ◁ B23 ≫ KR0.inv ▷ (a0 ≫ h) :=
    (whisker_exchange KR0.inv B23).symm
  have k3 :
      KR0.inv ▷ (a0 ≫ h) ≫ (α_ r0 a0 h).inv =
        (α_ j0 a0 h).inv ≫ (KR0.inv ▷ a0) ▷ h :=
    associator_inv_naturality_left KR0.inv a0 h
  have k4 :
      (α_ h r1 a1).inv ≫ (h ◁ KR1.hom) ▷ a1 =
        h ◁ (KR1.hom ▷ a1) ≫ (α_ h j1 a1).inv :=
    (associator_inv_naturality_middle h KR1.hom a1).symm
  have hKR : Xi =
      (h ◁ (KR1.hom ▷ a1)) ≫ Psi ≫ ((KR0.inv ▷ a0) ▷ h) := by
    dsimp only [Xi]
    rw [hExpandNR]
    slice_lhs 4 5 => rw [k1]
    slice_lhs 5 6 => rw [k2]
    slice_lhs 6 7 => rw [k3]
    slice_lhs 1 2 => rw [k4]
    simp only [Psi, Category.assoc]
  have hInner : B23 = (h ◁ CL1.hom) ≫ BJ ≫ (CL0.inv ▷ h) :=
    muCanonical_innerFactor h l0 l1 KL0 KL1
  have hExpandCL :
      j0 ◁ ((h ◁ CL1.hom) ≫ BJ ≫ (CL0.inv ▷ h)) =
        j0 ◁ (h ◁ CL1.hom) ≫ j0 ◁ BJ ≫ j0 ◁ (CL0.inv ▷ h) := by
    rw [whiskerLeft_comp, whiskerLeft_comp]
  have c1 :
      (α_ j0 h a1).hom ≫ j0 ◁ (h ◁ CL1.hom) =
        (j0 ≫ h) ◁ CL1.hom ≫ (α_ j0 h abar1).hom :=
    (associator_naturality_right j0 h CL1.hom).symm
  have c2 :
      beta ▷ a1 ≫ (j0 ≫ h) ◁ CL1.hom =
        (h ≫ j1) ◁ CL1.hom ≫ beta ▷ abar1 :=
    (whisker_exchange beta CL1.hom).symm
  have c3 :
      (α_ h j1 a1).inv ≫ (h ≫ j1) ◁ CL1.hom =
        h ◁ (j1 ◁ CL1.hom) ≫ (α_ h j1 abar1).inv :=
    (associator_inv_naturality_right h j1 CL1.hom).symm
  have c4 :
      j0 ◁ (CL0.inv ▷ h) ≫ (α_ j0 a0 h).inv =
        (α_ j0 abar0 h).inv ≫ (j0 ◁ CL0.inv) ▷ h :=
    associator_inv_naturality_middle j0 CL0.inv h
  have hCL : Psi =
      (h ◁ (j1 ◁ CL1.hom)) ≫ XiJ ≫ ((j0 ◁ CL0.inv) ▷ h) := by
    dsimp only [Psi]
    rw [hInner, hExpandCL]
    slice_lhs 3 4 => rw [c1]
    slice_lhs 2 3 => rw [c2]
    slice_lhs 1 2 => rw [c3]
    slice_lhs 6 7 => rw [c4]
    simp only [XiJ, Category.assoc]
  have hC1Hom : C1.hom = (KR1.hom ▷ a1) ≫ (j1 ◁ CL1.hom) := by
    dsimp only [C1]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have hC0Inv : C0.inv = (j0 ◁ CL0.inv) ≫ (KR0.inv ▷ a0) := by
    dsimp only [C0]
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  rw [hKR, hCL, hC1Hom, hC0Inv]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open CategoryTheory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w

/-- Complete the canonical loop diagram with only its genuine Iso caps. -/
public theorem muCanonical_loopPaste
    {C : Type u} [instC : Bicategory.{w, v} C] {x y : C}
    (h : x ⟶ y) (r0 l0 : x ⟶ x) (r1 l1 : y ⟶ y)
    (KR0 : r0 ≅ 𝟙 x) (KR1 : r1 ≅ 𝟙 y)
    (KL0 : l0 ≅ 𝟙 x) (KL1 : l1 ≅ 𝟙 y) :
    let j0 : x ⟶ x := 𝟙 x
    let j1 : y ⟶ y := 𝟙 y
    let beta : (h ≫ j1) ⟶ (j0 ≫ h) := (ρ_ h).hom ≫ (λ_ h).inv
    let NR : (h ≫ r1) ⟶ (r0 ≫ h) :=
      h ◁ KR1.hom ≫ beta ≫ KR0.inv ▷ h
    let NL : (h ≫ l1) ⟶ (l0 ≫ h) :=
      h ◁ KL1.hom ≫ beta ≫ KL0.inv ▷ h
    let a0 : x ⟶ x := j0 ≫ l0
    let a1 : y ⟶ y := j1 ≫ l1
    let abar0 : x ⟶ x := j0 ≫ j0
    let abar1 : y ⟶ y := j1 ≫ j1
    let CL0 : @Iso (x ⟶ x) (@Bicategory.homCategory C instC x x) a0 abar0 :=
      whiskerLeftIso j0 KL0
    let CL1 : @Iso (y ⟶ y) (@Bicategory.homCategory C instC y y) a1 abar1 :=
      whiskerLeftIso j1 KL1
    let _C0 : @Iso (x ⟶ x) (@Bicategory.homCategory C instC x x)
        (r0 ≫ a0) (j0 ≫ abar0) :=
      whiskerRightIso KR0 a0 ≪≫ whiskerLeftIso j0 CL0
    let _C1 : @Iso (y ⟶ y) (@Bicategory.homCategory C instC y y)
        (r1 ≫ a1) (j1 ≫ abar1) :=
      whiskerRightIso KR1 a1 ≪≫ whiskerLeftIso j1 CL1
    let B23 : (h ≫ a1) ⟶ (a0 ≫ h) :=
      (α_ h j1 l1).inv ≫ beta ▷ l1 ≫ (α_ j0 h l1).hom ≫
        j0 ◁ NL ≫ (α_ j0 l0 h).inv
    let BJ : (h ≫ abar1) ⟶ (abar0 ≫ h) :=
      (α_ h j1 j1).inv ≫ beta ▷ j1 ≫ (α_ j0 h j1).hom ≫
        j0 ◁ beta ≫ (α_ j0 j0 h).inv
    let Xi : (h ≫ (r1 ≫ a1)) ⟶ ((r0 ≫ a0) ≫ h) :=
      (α_ h r1 a1).inv ≫ NR ▷ a1 ≫ (α_ r0 h a1).hom ≫
        r0 ◁ B23 ≫ (α_ r0 a0 h).inv
    let _XiJ : (h ≫ (j1 ≫ abar1)) ⟶ ((j0 ≫ abar0) ≫ h) :=
      (α_ h j1 abar1).inv ≫ beta ▷ abar1 ≫ (α_ j0 h abar1).hom ≫
        j0 ◁ BJ ≫ (α_ j0 abar0 h).inv
    let M0 : (r0 ≫ a0) ⟶ j0 :=
      (KR0.hom ▷ a0) ≫ j0 ◁ (j0 ◁ KL0.hom) ≫
        j0 ◁ (λ_ j0).hom ≫ (λ_ j0).hom
    let M1 : (r1 ≫ a1) ⟶ j1 :=
      (KR1.hom ▷ a1) ≫ j1 ◁ (j1 ◁ KL1.hom) ≫
        j1 ◁ (λ_ j1).hom ≫ (λ_ j1).hom
    Xi ≫ (M0 ▷ h) = (h ◁ M1) ≫ beta := by
  intro j0 j1 beta NR NL a0 a1 abar0 abar1 CL0 CL1 _C0 _C1 B23 BJ Xi _XiJ M0 M1
  let S0 : (j0 ≫ abar0) ⟶ j0 := j0 ◁ (λ_ j0).hom ≫ (λ_ j0).hom
  let S1 : (j1 ≫ abar1) ⟶ j1 := j1 ◁ (λ_ j1).hom ≫ (λ_ j1).hom
  have hFactor : Xi = (h ◁ _C1.hom) ≫ _XiJ ≫ (_C0.inv ▷ h) :=
    muCanonical_outerFactor h r0 l0 r1 l1 KR0 KR1 KL0 KL1
  have hM0 : M0 = _C0.hom ≫ S0 := by
    dsimp only [M0, _C0, CL0, S0]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  have hM1 : M1 = _C1.hom ≫ S1 := by
    dsimp only [M1, _C1, CL1, S1]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  have hCancel :
      (_C0.inv ▷ h) ≫ (_C0.hom ▷ h) = 𝟙 ((j0 ≫ abar0) ≫ h) :=
    inv_hom_whiskerRight _C0 h
  have hStructural : _XiJ ≫ (S0 ▷ h) = (h ◁ S1) ≫ beta := by
    let P : @Pseudofunctor C instC C instC := @Pseudofunctor.id C instC
    let J : @StrongTrans C instC C instC P P := @StrongTrans.id C instC C instC P
    let PF := @Pseudofunctor C instC C instC
    let bPF : Bicategory PF := inferInstance
    let MC := @StrongTrans C instC C instC P P
    let HC : Category MC := @StrongTrans.homCategory C instC C instC P P
    let : Category MC := HC
    let J2 : MC := @StrongTrans.vcomp C instC C instC P P P J J
    let J3 : MC := @StrongTrans.vcomp C instC C instC P P P J J2
    let L : @Iso MC HC J2 J := @StrongTrans.leftUnitor C instC C instC P P J
    let Z1 : @Iso MC HC J3 J2 :=
      @Bicategory.whiskerLeftIso PF bPF P P P J J2 J L
    let Z : @Iso MC HC J3 J := Z1 ≪≫ L
    -- Actual native identity/vertical-composition naturality readbacks.
    have hJNat : (J.naturality h).hom = beta := rfl
    have hJ2Nat : (J2.naturality h).hom = BJ := by rfl
    have hJ3Nat : (J3.naturality h).hom = _XiJ := by rfl
    have hL0 : L.hom.as.app x = (λ_ j0).hom := rfl
    have hL1 : L.hom.as.app y = (λ_ j1).hom := rfl
    have hZ0 : Z.hom.as.app x = S0 := by
      change J.app x ◁ L.hom.as.app x ≫ L.hom.as.app x = S0
      rw [hL0]
      rfl
    have hZ1 : Z.hom.as.app y = S1 := by
      change J.app y ◁ L.hom.as.app y ≫ L.hom.as.app y = S1
      rw [hL1]
      rfl
    have hNat := (@Iso.hom MC HC J3 J Z).as.naturality h
    change h ◁ Z.hom.as.app y ≫ (J.naturality h).hom =
      (J3.naturality h).hom ≫ Z.hom.as.app x ▷ h at hNat
    rw [hZ0, hZ1, hJNat, hJ3Nat] at hNat
    exact hNat.symm
  calc
    Xi ≫ (M0 ▷ h) =
        ((h ◁ _C1.hom) ≫ _XiJ ≫ (_C0.inv ▷ h)) ≫ ((_C0.hom ≫ S0) ▷ h) := by
      rw [hFactor, hM0]
    _ = (h ◁ _C1.hom) ≫ _XiJ ≫ (S0 ▷ h) := by
      have hContext := congrArg
        (fun cell : ((j0 ≫ abar0) ≫ h) ⟶ ((j0 ≫ abar0) ≫ h) =>
          (h ◁ _C1.hom) ≫ _XiJ ≫ cell ≫ (S0 ▷ h)) hCancel
      simpa only [comp_whiskerRight, Category.assoc, Category.id_comp] using hContext
    _ = (h ◁ _C1.hom) ≫ (h ◁ S1) ≫ beta := by
      have hContext := congrArg
        (fun cell : (h ≫ (j1 ≫ abar1)) ⟶ (j0 ≫ h) =>
          (h ◁ _C1.hom) ≫ cell) hStructural
      simpa only [Category.assoc] using hContext
    _ = (h ◁ M1) ≫ beta := by
      rw [hM1]
      simp only [whiskerLeft_comp, Category.assoc]


end CategoryTheory.Bicategory

/-! Shared finite cap envelopes, retaining arbitrary noninvertible comparison cells. -/

namespace CategoryTheory.Bicategory

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

public theorem piThreeSquare_capEnvelope
    {C : Type u} [instC : Bicategory.{w, v} C] {x y : C}
    (r0 l0 : x ⟶ x) (r1 l1 : y ⟶ y)
    (KR0 : r0 ≅ 𝟙 x) (KR1 : r1 ≅ 𝟙 y)
    (KL0 : l0 ≅ 𝟙 x) (KL1 : l1 ≅ 𝟙 y)
    (h0 h1 h2 h3 : x ⟶ y)
    (chi1 : h0 ⟶ h1) (chi2 : h1 ⟶ h2) (chi3 : h2 ⟶ h3) :
    let j0 : x ⟶ x := 𝟙 x
    let j1 : y ⟶ y := 𝟙 y
    let C0 := x ⟶ x
    let HC0 : Category C0 := @Bicategory.homCategory C instC x x
    let C1 := y ⟶ y
    let HC1 : Category C1 := @Bicategory.homCategory C instC y y
    let PC := x ⟶ y
    let _HC : Category PC := @Bicategory.homCategory C instC x y
    let a0 : C0 := j0 ≫ l0
    let a1 : C1 := j1 ≫ l1
    let W0 : C0 := r0 ≫ a0
    let W1 : C1 := r1 ≫ a1
    let M0 : @Iso C0 HC0 W0 j0 :=
      whiskerRightIso KR0 a0 ≪≫
        whiskerLeftIso j0 (whiskerLeftIso j0 KL0) ≪≫
        whiskerLeftIso j0 (λ_ j0) ≪≫ (λ_ j0)
    let M1 : @Iso C1 HC1 W1 j1 :=
      whiskerRightIso KR1 a1 ≪≫
        whiskerLeftIso j1 (whiskerLeftIso j1 KL1) ≪≫
        whiskerLeftIso j1 (λ_ j1) ≪≫ (λ_ j1)
    let beta : (q : PC) → (q ≫ j1) ⟶ (j0 ≫ q) :=
      fun q => (ρ_ q).hom ≫ (λ_ q).inv
    let _NR : (q : PC) → (q ≫ r1) ⟶ (r0 ≫ q) :=
      fun q => q ◁ KR1.hom ≫ beta q ≫ KR0.inv ▷ q
    let _NL : (q : PC) → (q ≫ l1) ⟶ (l0 ≫ q) :=
      fun q => q ◁ KL1.hom ≫ beta q ≫ KL0.inv ▷ q
    let s1 : (h0 ≫ r1) ⟶ (r0 ≫ h1) :=
      (h0 ◁ KR1.hom) ≫ (ρ_ h0).hom ≫ chi1 ≫
        (λ_ h1).inv ≫ (KR0.inv ▷ h1)
    let s2 : (h1 ≫ j1) ⟶ (j0 ≫ h2) :=
      (ρ_ h1).hom ≫ chi2 ≫ (λ_ h2).inv
    let s3 : (h2 ≫ l1) ⟶ (l0 ≫ h3) :=
      (h2 ◁ KL1.hom) ≫ (ρ_ h2).hom ≫ chi3 ≫
        (λ_ h3).inv ≫ (KL0.inv ▷ h3)
    let B : (h1 ≫ a1) ⟶ (a0 ≫ h3) :=
      (α_ h1 j1 l1).inv ≫ (s2 ▷ l1) ≫ (α_ j0 h2 l1).hom ≫
        (j0 ◁ s3) ≫ (α_ j0 l0 h3).inv
    let Xi : (h0 ≫ W1) ⟶ (W0 ≫ h3) :=
      (α_ h0 r1 a1).inv ≫ (s1 ▷ a1) ≫ (α_ r0 h1 a1).hom ≫
        (r0 ◁ B) ≫ (α_ r0 a0 h3).inv
    Xi ≫ (M0.hom ▷ h3) =
      (h0 ◁ M1.hom) ≫ (ρ_ h0).hom ≫ (chi1 ≫ chi2 ≫ chi3) ≫ (λ_ h3).inv := by
  intro j0 j1 C0 HC0 C1 HC1 PC HC a0 a1 W0 W1 M0 M1 beta NR NL s1 s2 s3 B Xi
  let : Category C0 := HC0
  let : Category C1 := HC1
  let : Category PC := HC
  let chi23 : h1 ⟶ h3 := chi2 ≫ chi3
  let chiAll : h0 ⟶ h3 := chi1 ≫ chi23
  -- Each positive comparison is DERIVED from its original literal dressed square.
  have hS1 : s1 = (chi1 ▷ r1) ≫ NR h1 := by
    have hRight :
        (ρ_ h0).hom ≫ chi1 = (chi1 ▷ j1) ≫ (ρ_ h1).hom :=
      (rightUnitor_naturality chi1).symm
    have hCap :
        (h0 ◁ KR1.hom) ≫ (chi1 ▷ j1) =
          (chi1 ▷ r1) ≫ (h1 ◁ KR1.hom) :=
      whisker_exchange chi1 KR1.hom
    calc
      s1 = (h0 ◁ KR1.hom) ≫ ((ρ_ h0).hom ≫ chi1) ≫
          (λ_ h1).inv ≫ (KR0.inv ▷ h1) := by
        simp only [s1, Category.assoc]
      _ = (h0 ◁ KR1.hom) ≫ (chi1 ▷ j1) ≫ (ρ_ h1).hom ≫
          (λ_ h1).inv ≫ (KR0.inv ▷ h1) := by
        have h := congrArg
          (fun q : (h0 ≫ j1) ⟶ h1 =>
            (h0 ◁ KR1.hom) ≫ q ≫ (λ_ h1).inv ≫ (KR0.inv ▷ h1)) hRight
        simpa only [Category.assoc] using h
      _ = (chi1 ▷ r1) ≫ (h1 ◁ KR1.hom) ≫ beta h1 ≫ (KR0.inv ▷ h1) := by
        have h := congrArg
          (fun q : (h0 ≫ r1) ⟶ (h1 ≫ j1) => q ≫ beta h1 ≫ (KR0.inv ▷ h1)) hCap
        simpa only [beta, Category.assoc] using h
      _ = (chi1 ▷ r1) ≫ NR h1 := rfl
  have hS2 : s2 = (chi2 ▷ j1) ≫ beta h2 := by
    have h := congrArg
      (fun q : (h1 ≫ j1) ⟶ h2 => q ≫ (λ_ h2).inv)
      (rightUnitor_naturality chi2).symm
    simpa only [s2, beta, Category.assoc] using h
  have hS3 : s3 = (chi3 ▷ l1) ≫ NL h3 := by
    have hRight :
        (ρ_ h2).hom ≫ chi3 = (chi3 ▷ j1) ≫ (ρ_ h3).hom :=
      (rightUnitor_naturality chi3).symm
    have hCap :
        (h2 ◁ KL1.hom) ≫ (chi3 ▷ j1) =
          (chi3 ▷ l1) ≫ (h3 ◁ KL1.hom) :=
      whisker_exchange chi3 KL1.hom
    calc
      s3 = (h2 ◁ KL1.hom) ≫ ((ρ_ h2).hom ≫ chi3) ≫
          (λ_ h3).inv ≫ (KL0.inv ▷ h3) := by
        simp only [s3, Category.assoc]
      _ = (h2 ◁ KL1.hom) ≫ (chi3 ▷ j1) ≫ (ρ_ h3).hom ≫
          (λ_ h3).inv ≫ (KL0.inv ▷ h3) := by
        have h := congrArg
          (fun q : (h2 ≫ j1) ⟶ h3 =>
            (h2 ◁ KL1.hom) ≫ q ≫ (λ_ h3).inv ≫ (KL0.inv ▷ h3)) hRight
        simpa only [Category.assoc] using h
      _ = (chi3 ▷ l1) ≫ (h3 ◁ KL1.hom) ≫ beta h3 ≫ (KL0.inv ▷ h3) := by
        have h := congrArg
          (fun q : (h2 ≫ l1) ⟶ (h3 ≫ j1) => q ≫ beta h3 ≫ (KL0.inv ▷ h3)) hCap
        simpa only [beta, Category.assoc] using h
      _ = (chi3 ▷ l1) ≫ NL h3 := rfl
  -- Native unitor laws derive beta naturality; the three vertices stay distinct.
  have hBeta :
      beta h2 ≫ (j0 ◁ chi3) = (chi3 ▷ j1) ≫ beta h3 := by
    have hLeft : (λ_ h2).inv ≫ (j0 ◁ chi3) = chi3 ≫ (λ_ h3).inv :=
      (leftUnitor_inv_naturality chi3).symm
    have hRight : (ρ_ h2).hom ≫ chi3 = (chi3 ▷ j1) ≫ (ρ_ h3).hom :=
      (rightUnitor_naturality chi3).symm
    calc
      beta h2 ≫ (j0 ◁ chi3) =
          (ρ_ h2).hom ≫ ((λ_ h2).inv ≫ (j0 ◁ chi3)) := by
        simp only [beta, Category.assoc]
      _ = (ρ_ h2).hom ≫ chi3 ≫ (λ_ h3).inv := by rw [hLeft]
      _ = (chi3 ▷ j1) ≫ (ρ_ h3).hom ≫ (λ_ h3).inv := by
        have hContext := congrArg
          (fun q : (h2 ≫ j1) ⟶ h3 => q ≫ (λ_ h3).inv) hRight
        simpa only [Category.assoc] using hContext
      _ = (chi3 ▷ j1) ≫ beta h3 := rfl
  have hS2After :
      s2 ≫ (j0 ◁ chi3) = (chi23 ▷ j1) ≫ beta h3 := by
    calc
      s2 ≫ (j0 ◁ chi3) =
          (chi2 ▷ j1) ≫ (beta h2 ≫ (j0 ◁ chi3)) := by
        have h := congrArg
          (fun q : (h1 ≫ j1) ⟶ (j0 ≫ h2) => q ≫ (j0 ◁ chi3)) hS2
        simpa only [Category.assoc] using h
      _ = (chi2 ▷ j1) ≫ (chi3 ▷ j1) ≫ beta h3 :=
        congrArg
          (fun q : (h2 ≫ j1) ⟶ (j0 ≫ h3) => (chi2 ▷ j1) ≫ q) hBeta
      _ = (chi23 ▷ j1) ≫ beta h3 := by
        have h := congrArg
          (fun q : (h1 ≫ j1) ⟶ (h3 ≫ j1) => q ≫ beta h3)
          (comp_whiskerRight chi2 chi3 j1).symm
        simpa only [chi23, Category.assoc] using h
  let Bcanonical : (h3 ≫ a1) ⟶ (a0 ≫ h3) :=
    (α_ h3 j1 l1).inv ≫ (beta h3 ▷ l1) ≫ (α_ j0 h3 l1).hom ≫
      (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv
  let Xicanonical : (h3 ≫ W1) ⟶ (W0 ≫ h3) :=
    (α_ h3 r1 a1).inv ≫ (NR h3 ▷ a1) ≫ (α_ r0 h3 a1).hom ≫
      (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv
  have hMoveInner :
      (α_ j0 h2 l1).hom ≫ (j0 ◁ (chi3 ▷ l1)) =
        ((j0 ◁ chi3) ▷ l1) ≫ (α_ j0 h3 l1).hom :=
    (associator_naturality_middle j0 chi3 l1).symm
  have hFuseInner :
      (s2 ▷ l1) ≫ ((j0 ◁ chi3) ▷ l1) = (s2 ≫ (j0 ◁ chi3)) ▷ l1 :=
    (comp_whiskerRight s2 (j0 ◁ chi3) l1).symm
  have hMoveInnerInv :
      (α_ h1 j1 l1).inv ≫ ((chi23 ▷ j1) ▷ l1) =
        (chi23 ▷ a1) ≫ (α_ h3 j1 l1).inv :=
    (associator_inv_naturality_left chi23 j1 l1).symm
  have hB : B = (chi23 ▷ a1) ≫ Bcanonical := by
    calc
      B = (α_ h1 j1 l1).inv ≫ (s2 ▷ l1) ≫ (α_ j0 h2 l1).hom ≫
          (j0 ◁ (chi3 ▷ l1)) ≫ (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv := by
        simp only [B, hS3, whiskerLeft_comp, Category.assoc]
      _ = (α_ h1 j1 l1).inv ≫ (s2 ▷ l1) ≫ ((j0 ◁ chi3) ▷ l1) ≫
          (α_ j0 h3 l1).hom ≫ (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv := by
        have h := congrArg
          (fun q : ((j0 ≫ h2) ≫ l1) ⟶ (j0 ≫ (h3 ≫ l1)) =>
            (α_ h1 j1 l1).inv ≫ (s2 ▷ l1) ≫ q ≫
              (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv) hMoveInner
        simpa only [Category.assoc] using h
      _ = (α_ h1 j1 l1).inv ≫ ((s2 ≫ (j0 ◁ chi3)) ▷ l1) ≫
          (α_ j0 h3 l1).hom ≫ (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv := by
        have h := congrArg
          (fun q : ((h1 ≫ j1) ≫ l1) ⟶ ((j0 ≫ h3) ≫ l1) =>
            (α_ h1 j1 l1).inv ≫ q ≫ (α_ j0 h3 l1).hom ≫
              (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv) hFuseInner
        simpa only [Category.assoc] using h
      _ = (α_ h1 j1 l1).inv ≫ (((chi23 ▷ j1) ≫ beta h3) ▷ l1) ≫
          (α_ j0 h3 l1).hom ≫ (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv :=
        congrArg
          (fun q : (h1 ≫ j1) ⟶ (j0 ≫ h3) =>
            (α_ h1 j1 l1).inv ≫ (q ▷ l1) ≫ (α_ j0 h3 l1).hom ≫
              (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv) hS2After
      _ = (α_ h1 j1 l1).inv ≫ ((chi23 ▷ j1) ▷ l1) ≫ (beta h3 ▷ l1) ≫
          (α_ j0 h3 l1).hom ≫ (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv := by
        simp only [comp_whiskerRight, Category.assoc]
      _ = (chi23 ▷ a1) ≫ (α_ h3 j1 l1).inv ≫ (beta h3 ▷ l1) ≫
          (α_ j0 h3 l1).hom ≫ (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv := by
        have h := congrArg
          (fun q : (h1 ≫ a1) ⟶ ((h3 ≫ j1) ≫ l1) =>
            q ≫ (beta h3 ▷ l1) ≫ (α_ j0 h3 l1).hom ≫
              (j0 ◁ NL h3) ≫ (α_ j0 l0 h3).inv) hMoveInnerInv
        simpa only [Category.assoc] using h
      _ = (chi23 ▷ a1) ≫ Bcanonical := rfl
  -- Use the checked real-KR cap square, retaining both comparison vertices.
  have hNR :
      NR h1 ≫ (r0 ◁ chi23) = (chi23 ▷ r1) ≫ NR h3 :=
    muCapSquare_naturality r0 r1 KR0 KR1 chi23
  have hS1After :
      s1 ≫ (r0 ◁ chi23) = (chiAll ▷ r1) ≫ NR h3 := by
    calc
      s1 ≫ (r0 ◁ chi23) =
          (chi1 ▷ r1) ≫ (NR h1 ≫ (r0 ◁ chi23)) := by
        have h := congrArg
          (fun q : (h0 ≫ r1) ⟶ (r0 ≫ h1) => q ≫ (r0 ◁ chi23)) hS1
        simpa only [Category.assoc] using h
      _ = (chi1 ▷ r1) ≫ (chi23 ▷ r1) ≫ NR h3 :=
        congrArg
          (fun q : (h1 ≫ r1) ⟶ (r0 ≫ h3) => (chi1 ▷ r1) ≫ q) hNR
      _ = (chiAll ▷ r1) ≫ NR h3 := by
        have h := congrArg
          (fun q : (h0 ≫ r1) ⟶ (h3 ≫ r1) => q ≫ NR h3)
          (comp_whiskerRight chi1 chi23 r1).symm
        simpa only [chiAll, Category.assoc] using h
  have hMoveOuter :
      (α_ r0 h1 a1).hom ≫ (r0 ◁ (chi23 ▷ a1)) =
        ((r0 ◁ chi23) ▷ a1) ≫ (α_ r0 h3 a1).hom :=
    (associator_naturality_middle r0 chi23 a1).symm
  have hFuseOuter :
      (s1 ▷ a1) ≫ ((r0 ◁ chi23) ▷ a1) = (s1 ≫ (r0 ◁ chi23)) ▷ a1 :=
    (comp_whiskerRight s1 (r0 ◁ chi23) a1).symm
  have hMoveOuterInv :
      (α_ h0 r1 a1).inv ≫ ((chiAll ▷ r1) ▷ a1) =
        (chiAll ▷ W1) ≫ (α_ h3 r1 a1).inv :=
    (associator_inv_naturality_left chiAll r1 a1).symm
  have hXi : Xi = (chiAll ▷ W1) ≫ Xicanonical := by
    calc
      Xi = (α_ h0 r1 a1).inv ≫ (s1 ▷ a1) ≫ (α_ r0 h1 a1).hom ≫
          (r0 ◁ (chi23 ▷ a1)) ≫ (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv := by
        simp only [Xi, hB, whiskerLeft_comp, Category.assoc]
      _ = (α_ h0 r1 a1).inv ≫ (s1 ▷ a1) ≫ ((r0 ◁ chi23) ▷ a1) ≫
          (α_ r0 h3 a1).hom ≫ (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv := by
        have h := congrArg
          (fun q : ((r0 ≫ h1) ≫ a1) ⟶ (r0 ≫ (h3 ≫ a1)) =>
            (α_ h0 r1 a1).inv ≫ (s1 ▷ a1) ≫ q ≫
              (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv) hMoveOuter
        simpa only [Category.assoc] using h
      _ = (α_ h0 r1 a1).inv ≫ ((s1 ≫ (r0 ◁ chi23)) ▷ a1) ≫
          (α_ r0 h3 a1).hom ≫ (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv := by
        have h := congrArg
          (fun q : ((h0 ≫ r1) ≫ a1) ⟶ ((r0 ≫ h3) ≫ a1) =>
            (α_ h0 r1 a1).inv ≫ q ≫ (α_ r0 h3 a1).hom ≫
              (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv) hFuseOuter
        simpa only [Category.assoc] using h
      _ = (α_ h0 r1 a1).inv ≫ (((chiAll ▷ r1) ≫ NR h3) ▷ a1) ≫
          (α_ r0 h3 a1).hom ≫ (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv :=
        congrArg
          (fun q : (h0 ≫ r1) ⟶ (r0 ≫ h3) =>
            (α_ h0 r1 a1).inv ≫ (q ▷ a1) ≫ (α_ r0 h3 a1).hom ≫
              (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv) hS1After
      _ = (α_ h0 r1 a1).inv ≫ ((chiAll ▷ r1) ▷ a1) ≫ (NR h3 ▷ a1) ≫
          (α_ r0 h3 a1).hom ≫ (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv := by
        simp only [comp_whiskerRight, Category.assoc]
      _ = (chiAll ▷ W1) ≫ (α_ h3 r1 a1).inv ≫ (NR h3 ▷ a1) ≫
          (α_ r0 h3 a1).hom ≫ (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv := by
        have h := congrArg
          (fun q : (h0 ≫ W1) ⟶ ((h3 ≫ r1) ≫ a1) =>
            q ≫ (NR h3 ▷ a1) ≫ (α_ r0 h3 a1).hom ≫
              (r0 ◁ Bcanonical) ≫ (α_ r0 a0 h3).inv) hMoveOuterInv
        simpa only [Category.assoc] using h
      _ = (chiAll ▷ W1) ≫ Xicanonical := rfl
  -- Both COMPLETE four-factor M Isos remain the values in the statement.
  let mw0 : W0 ⟶ j0 :=
    (KR0.hom ▷ a0) ≫ (j0 ◁ (j0 ◁ KL0.hom)) ≫
      (j0 ◁ (λ_ j0).hom) ≫ (λ_ j0).hom
  let mw1 : W1 ⟶ j1 :=
    (KR1.hom ▷ a1) ≫ (j1 ◁ (j1 ◁ KL1.hom)) ≫
      (j1 ◁ (λ_ j1).hom) ≫ (λ_ j1).hom
  have hM0 : M0.hom = mw0 := by
    simp only [M0, mw0, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have hM1 : M1.hom = mw1 := by
    simp only [M1, mw1, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have hLoopWord :
      Xicanonical ≫ (mw0 ▷ h3) = (h3 ◁ mw1) ≫ beta h3 :=
    @muCanonical_loopPaste C instC x y h3 r0 l0 r1 l1 KR0 KR1 KL0 KL1
  have hLoop :
      Xicanonical ≫ (M0.hom ▷ h3) = (h3 ◁ M1.hom) ≫ beta h3 := by
    rw [hM0, hM1]
    exact hLoopWord
  have hExchange :
      (chiAll ▷ W1) ≫ (h3 ◁ M1.hom) =
        (h0 ◁ M1.hom) ≫ (chiAll ▷ j1) :=
    (whisker_exchange chiAll M1.hom).symm
  have hRightComposite :
      (chiAll ▷ j1) ≫ (ρ_ h3).hom = (ρ_ h0).hom ≫ chiAll :=
    rightUnitor_naturality chiAll
  calc
    Xi ≫ (M0.hom ▷ h3) =
        (chiAll ▷ W1) ≫ (Xicanonical ≫ (M0.hom ▷ h3)) := by
      have h := congrArg
        (fun q : (h0 ≫ W1) ⟶ (W0 ≫ h3) => q ≫ (M0.hom ▷ h3)) hXi
      simpa only [Category.assoc] using h
    _ = (chiAll ▷ W1) ≫ ((h3 ◁ M1.hom) ≫ beta h3) :=
      congrArg
        (fun q : (h3 ≫ W1) ⟶ (j0 ≫ h3) => (chiAll ▷ W1) ≫ q) hLoop
    _ = (h0 ◁ M1.hom) ≫ (chiAll ▷ j1) ≫ beta h3 := by
      have h := congrArg
        (fun q : (h0 ≫ W1) ⟶ (h3 ≫ j1) => q ≫ beta h3) hExchange
      simpa only [Category.assoc] using h
    _ = (h0 ◁ M1.hom) ≫ (ρ_ h0).hom ≫ chiAll ≫ (λ_ h3).inv := by
      have h := congrArg
        (fun q : (h0 ≫ j1) ⟶ h3 =>
          (h0 ◁ M1.hom) ≫ q ≫ (λ_ h3).inv) hRightComposite
      simpa only [beta, Category.assoc] using h
    _ = (h0 ◁ M1.hom) ≫ (ρ_ h0).hom ≫
        (chi1 ≫ chi2 ≫ chi3) ≫ (λ_ h3).inv := rfl

public theorem piTwoSquare_unitEnvelope
    {C : Type u} [instC : Bicategory.{w, v} C] {x y : C}
    (h0 h1 h2 : x ⟶ y) (chi1 : h0 ⟶ h1) (chi2 : h1 ⟶ h2) :
    let j0 : x ⟶ x := 𝟙 x
    let j1 : y ⟶ y := 𝟙 y
    let C0 := x ⟶ x
    let HC0 : Category C0 := @Bicategory.homCategory C instC x x
    let C1 := y ⟶ y
    let HC1 : Category C1 := @Bicategory.homCategory C instC y y
    let PC := x ⟶ y
    let _HC : Category PC := @Bicategory.homCategory C instC x y
    let T0 : C0 := j0 ≫ j0
    let T1 : C1 := j1 ≫ j1
    let L0 : @Iso C0 HC0 T0 j0 := λ_ j0
    let L1 : @Iso C1 HC1 T1 j1 := λ_ j1
    let _beta : (q : PC) → (q ≫ j1) ⟶ (j0 ≫ q) :=
      fun q => (ρ_ q).hom ≫ (λ_ q).inv
    let s1 : (h0 ≫ j1) ⟶ (j0 ≫ h1) :=
      (ρ_ h0).hom ≫ chi1 ≫ (λ_ h1).inv
    let s2 : (h1 ≫ j1) ⟶ (j0 ≫ h2) :=
      (ρ_ h1).hom ≫ chi2 ≫ (λ_ h2).inv
    let B : (h0 ≫ T1) ⟶ (T0 ≫ h2) :=
      (α_ h0 j1 j1).inv ≫ (s1 ▷ j1) ≫ (α_ j0 h1 j1).hom ≫
        (j0 ◁ s2) ≫ (α_ j0 j0 h2).inv
    B ≫ (L0.hom ▷ h2) =
      (h0 ◁ L1.hom) ≫ (ρ_ h0).hom ≫ (chi1 ≫ chi2) ≫ (λ_ h2).inv := by
  intro j0 j1 C0 HC0 C1 HC1 PC HC T0 T1 L0 L1 beta s1 s2 B
  let : Category C0 := HC0
  let : Category C1 := HC1
  let : Category PC := HC
  let chiAll : h0 ⟶ h2 := chi1 ≫ chi2
  -- These are actual existing identity/vertical-composition/left-unitor data.
  let P : @Pseudofunctor C instC C instC := @Pseudofunctor.id C instC
  let J : @StrongTrans C instC C instC P P := @StrongTrans.id C instC C instC P
  let MC := @StrongTrans C instC C instC P P
  let HMC : Category MC := @StrongTrans.homCategory C instC C instC P P
  let : Category MC := HMC
  let J2 : MC := @StrongTrans.vcomp C instC C instC P P P J J
  let U : @Iso MC HMC J2 J := @StrongTrans.leftUnitor C instC C instC P P J
  have hJNat1 : (J.naturality h1).hom = beta h1 := rfl
  have hJNat2 : (J.naturality h2).hom = beta h2 := rfl
  -- Use the genuine arbitrary-two-cell field, NOT the IsIso-only companion lemma.
  have hBeta :
      beta h1 ≫ (j0 ◁ chi2) = (chi2 ▷ j1) ≫ beta h2 := by
    have h := J.naturality_naturality chi2
    change (chi2 ▷ j1) ≫ (J.naturality h2).hom =
      (J.naturality h1).hom ≫ (j0 ◁ chi2) at h
    rw [hJNat1, hJNat2] at h
    exact h.symm
  have hS1 : s1 = (chi1 ▷ j1) ≫ beta h1 := by
    have h := congrArg
      (fun q : (h0 ≫ j1) ⟶ h1 => q ≫ (λ_ h1).inv)
      (rightUnitor_naturality chi1).symm
    simpa only [s1, beta, Category.assoc] using h
  have hS2 : s2 = (chi2 ▷ j1) ≫ beta h2 := by
    have h := congrArg
      (fun q : (h1 ≫ j1) ⟶ h2 => q ≫ (λ_ h2).inv)
      (rightUnitor_naturality chi2).symm
    simpa only [s2, beta, Category.assoc] using h
  have hS1After :
      s1 ≫ (j0 ◁ chi2) = (chiAll ▷ j1) ≫ beta h2 := by
    calc
      s1 ≫ (j0 ◁ chi2) =
          (chi1 ▷ j1) ≫ (beta h1 ≫ (j0 ◁ chi2)) := by
        have h := congrArg
          (fun q : (h0 ≫ j1) ⟶ (j0 ≫ h1) => q ≫ (j0 ◁ chi2)) hS1
        simpa only [Category.assoc] using h
      _ = (chi1 ▷ j1) ≫ (chi2 ▷ j1) ≫ beta h2 :=
        congrArg
          (fun q : (h1 ≫ j1) ⟶ (j0 ≫ h2) => (chi1 ▷ j1) ≫ q) hBeta
      _ = (chiAll ▷ j1) ≫ beta h2 := by
        have h := congrArg
          (fun q : (h0 ≫ j1) ⟶ (h2 ≫ j1) => q ≫ beta h2)
          (comp_whiskerRight chi1 chi2 j1).symm
        simpa only [chiAll, Category.assoc] using h
  let Bcanonical : (h2 ≫ T1) ⟶ (T0 ≫ h2) :=
    (α_ h2 j1 j1).inv ≫ (beta h2 ▷ j1) ≫ (α_ j0 h2 j1).hom ≫
      (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv
  have hMove :
      (α_ j0 h1 j1).hom ≫ (j0 ◁ (chi2 ▷ j1)) =
        ((j0 ◁ chi2) ▷ j1) ≫ (α_ j0 h2 j1).hom :=
    (associator_naturality_middle j0 chi2 j1).symm
  have hFuse :
      (s1 ▷ j1) ≫ ((j0 ◁ chi2) ▷ j1) = (s1 ≫ (j0 ◁ chi2)) ▷ j1 :=
    (comp_whiskerRight s1 (j0 ◁ chi2) j1).symm
  have hMoveInv :
      (α_ h0 j1 j1).inv ≫ ((chiAll ▷ j1) ▷ j1) =
        (chiAll ▷ T1) ≫ (α_ h2 j1 j1).inv :=
    (associator_inv_naturality_left chiAll j1 j1).symm
  have hB : B = (chiAll ▷ T1) ≫ Bcanonical := by
    calc
      B = (α_ h0 j1 j1).inv ≫ (s1 ▷ j1) ≫ (α_ j0 h1 j1).hom ≫
          (j0 ◁ (chi2 ▷ j1)) ≫ (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv := by
        simp only [B, hS2, whiskerLeft_comp, Category.assoc]
      _ = (α_ h0 j1 j1).inv ≫ (s1 ▷ j1) ≫ ((j0 ◁ chi2) ▷ j1) ≫
          (α_ j0 h2 j1).hom ≫ (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv := by
        have h := congrArg
          (fun q : ((j0 ≫ h1) ≫ j1) ⟶ (j0 ≫ (h2 ≫ j1)) =>
            (α_ h0 j1 j1).inv ≫ (s1 ▷ j1) ≫ q ≫
              (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv) hMove
        simpa only [Category.assoc] using h
      _ = (α_ h0 j1 j1).inv ≫ ((s1 ≫ (j0 ◁ chi2)) ▷ j1) ≫
          (α_ j0 h2 j1).hom ≫ (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv := by
        have h := congrArg
          (fun q : ((h0 ≫ j1) ≫ j1) ⟶ ((j0 ≫ h2) ≫ j1) =>
            (α_ h0 j1 j1).inv ≫ q ≫ (α_ j0 h2 j1).hom ≫
              (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv) hFuse
        simpa only [Category.assoc] using h
      _ = (α_ h0 j1 j1).inv ≫ (((chiAll ▷ j1) ≫ beta h2) ▷ j1) ≫
          (α_ j0 h2 j1).hom ≫ (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv :=
        congrArg
          (fun q : (h0 ≫ j1) ⟶ (j0 ≫ h2) =>
            (α_ h0 j1 j1).inv ≫ (q ▷ j1) ≫ (α_ j0 h2 j1).hom ≫
              (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv) hS1After
      _ = (α_ h0 j1 j1).inv ≫ ((chiAll ▷ j1) ▷ j1) ≫ (beta h2 ▷ j1) ≫
          (α_ j0 h2 j1).hom ≫ (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv := by
        simp only [comp_whiskerRight, Category.assoc]
      _ = (chiAll ▷ T1) ≫ (α_ h2 j1 j1).inv ≫ (beta h2 ▷ j1) ≫
          (α_ j0 h2 j1).hom ≫ (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv := by
        have h := congrArg
          (fun q : (h0 ≫ T1) ⟶ ((h2 ≫ j1) ≫ j1) =>
            q ≫ (beta h2 ▷ j1) ≫ (α_ j0 h2 j1).hom ≫
              (j0 ◁ beta h2) ≫ (α_ j0 j0 h2).inv) hMoveInv
        simpa only [Category.assoc] using h
      _ = (chiAll ▷ T1) ≫ Bcanonical := rfl
  -- Capture the WHOLE native evaluated Isos before projecting either point hom.
  let ux : @Iso C0 HC0 T0 j0 :=
    @Pseudofunctor.modIsoApp C instC C instC P P J2 J U x
  let uy : @Iso C1 HC1 T1 j1 :=
    @Pseudofunctor.modIsoApp C instC C instC P P J2 J U y
  have hUx : ux = L0 := by
    apply Iso.ext
    rfl
  have hUy : uy = L1 := by
    apply Iso.ext
    rfl
  have hUxHom : U.hom.as.app x = L0.hom :=
    congrArg (fun q : @Iso C0 HC0 T0 j0 => q.hom) hUx
  have hUyHom : U.hom.as.app y = L1.hom :=
    congrArg (fun q : @Iso C1 HC1 T1 j1 => q.hom) hUy
  have hJ2Nat : (J2.naturality h2).hom = Bcanonical := rfl
  have hCanonical :
      Bcanonical ≫ (L0.hom ▷ h2) = (h2 ◁ L1.hom) ≫ beta h2 := by
    have h := (@Iso.hom MC HMC J2 J U).as.naturality h2
    change h2 ◁ U.hom.as.app y ≫ (J.naturality h2).hom =
      (J2.naturality h2).hom ≫ U.hom.as.app x ▷ h2 at h
    rw [hUxHom, hUyHom, hJNat2, hJ2Nat] at h
    exact h.symm
  have hExchange :
      (chiAll ▷ T1) ≫ (h2 ◁ L1.hom) =
        (h0 ◁ L1.hom) ≫ (chiAll ▷ j1) :=
    (whisker_exchange chiAll L1.hom).symm
  have hRight :
      (chiAll ▷ j1) ≫ (ρ_ h2).hom = (ρ_ h0).hom ≫ chiAll :=
    rightUnitor_naturality chiAll
  calc
    B ≫ (L0.hom ▷ h2) =
        (chiAll ▷ T1) ≫ (Bcanonical ≫ (L0.hom ▷ h2)) := by
      have h := congrArg
        (fun q : (h0 ≫ T1) ⟶ (T0 ≫ h2) => q ≫ (L0.hom ▷ h2)) hB
      simpa only [Category.assoc] using h
    _ = (chiAll ▷ T1) ≫ ((h2 ◁ L1.hom) ≫ beta h2) :=
      congrArg
        (fun q : (h2 ≫ T1) ⟶ (j0 ≫ h2) => (chiAll ▷ T1) ≫ q) hCanonical
    _ = (h0 ◁ L1.hom) ≫ (chiAll ▷ j1) ≫ beta h2 := by
      have h := congrArg
        (fun q : (h0 ≫ T1) ⟶ (h2 ≫ j1) => q ≫ beta h2) hExchange
      simpa only [Category.assoc] using h
    _ = (h0 ◁ L1.hom) ≫ (ρ_ h0).hom ≫ chiAll ≫ (λ_ h2).inv := by
      have h := congrArg
        (fun q : (h0 ≫ j1) ⟶ h2 =>
          (h0 ◁ L1.hom) ≫ q ≫ (λ_ h2).inv) hRight
      simpa only [beta, Category.assoc] using h
    _ = (h0 ◁ L1.hom) ≫ (ρ_ h0).hom ≫ (chi1 ≫ chi2) ≫ (λ_ h2).inv := rfl

end CategoryTheory.Bicategory
