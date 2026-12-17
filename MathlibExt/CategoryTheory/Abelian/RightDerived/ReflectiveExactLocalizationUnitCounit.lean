/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalizationNaturality

/-!
# Unit and counit transport under right derivation

For $L:E\to D\dashv R$ write $η:1_E\to RL$, $ε:LR\to1_D$.
Right derivation preserves the coefficient triangles for additive
$F:C\to E$ and $H:C\to D$. The canonical unit on $RH$ satisfies
$(u_{RH}^n)^{-1}=L\mathrm R^n(Rε_H)$ and is natural in $H$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
coefficients and adjunction; $L$ left exact, $R$ fully faithful.

**Source.** Adjunction triangles and functoriality of right derivation.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uE vE uD vD

namespace CategoryTheory.Adjunction

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : E ⥤ D} {R : D ⥤ E}
  [L.Additive] [R.Additive] [PreservesFiniteLimits L]
  [R.Full] [R.Faithful] (adj : L ⊣ R)

include adj

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]

/-- **Derived left triangle.** For $F:C\to E$, $n\ge0$,
$\mathrm R^n(ε_{LF})\circ\mathrm R^n(Lη_F)=1_{\mathrm R^n(LF)}$,
where $η_F:F\to RLF$ and $ε_{LF}:LRLF\to LF$ are unit and counit.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F$ and $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** The left adjunction triangle and right derivation. -/
theorem rightDerived_coefficient_left_triangle
    (F : C ⥤ E) [F.Additive] (n : ℕ) :
    NatTrans.rightDerived (whiskerRight (whiskerLeft F adj.unit) L) n ≫
        NatTrans.rightDerived (whiskerLeft (F ⋙ L) adj.counit) n =
      𝟙 ((F ⋙ L).rightDerived n) := by
  have h : whiskerRight (whiskerLeft F adj.unit) L ≫
      whiskerLeft (F ⋙ L) adj.counit = 𝟙 (F ⋙ L) := by
    apply NatTrans.ext'
    funext X
    exact adj.left_triangle_components (F.obj X)
  simpa only [NatTrans.rightDerived_comp, NatTrans.rightDerived_id] using
    congrArg (fun τ : F ⋙ L ⟶ F ⋙ L => NatTrans.rightDerived τ n) h

/-- **Derived right triangle.** For $H:C\to D$, $n\ge0$,
$\mathrm R^n(Rε_H)\circ\mathrm R^n(η_{RH})=1_{\mathrm R^n(RH)}$,
where $η_{RH}:RH\to RLRH$, $ε_H:LRH\to H$ are unit and counit.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$H$ and $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** The right adjunction triangle and right derivation. -/
theorem rightDerived_coefficient_right_triangle
    (H : C ⥤ D) [H.Additive] (n : ℕ) :
    NatTrans.rightDerived (whiskerLeft (H ⋙ R) adj.unit) n ≫
        NatTrans.rightDerived (whiskerRight (whiskerLeft H adj.counit) R) n =
      𝟙 ((H ⋙ R).rightDerived n) := by
  have h : whiskerLeft (H ⋙ R) adj.unit ≫
      whiskerRight (whiskerLeft H adj.counit) R = 𝟙 (H ⋙ R) := by
    apply NatTrans.ext'
    funext X
    exact adj.right_triangle_components (H.obj X)
  simpa only [NatTrans.rightDerived_comp, NatTrans.rightDerived_id] using
    congrArg (fun τ : H ⋙ R ⟶ H ⋙ R => NatTrans.rightDerived τ n) h

/-- **Localized right triangle.** For $H:C\to D$, $n\ge0$,
$L\mathrm R^n(Rε_H)\circ L\mathrm R^n(η_{RH})=1_{L\mathrm R^n(RH)}$,
where $η_{RH}:RH\to RLRH$, $ε_H:LRH\to H$ are unit and counit.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$H$ and $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Applying $L$ to the derived right triangle. -/
theorem rightDerived_localization_right_triangle
    (H : C ⥤ D) [H.Additive] (n : ℕ) :
    whiskerRight (NatTrans.rightDerived (whiskerLeft (H ⋙ R) adj.unit) n) L ≫
        whiskerRight
          (NatTrans.rightDerived (whiskerRight (whiskerLeft H adj.counit) R) n) L =
      𝟙 ((H ⋙ R).rightDerived n ⋙ L) := by
  apply NatTrans.ext'
  funext X
  change L.map ((NatTrans.rightDerived (whiskerLeft (H ⋙ R) adj.unit) n).app X) ≫
      L.map
        ((NatTrans.rightDerived (whiskerRight (whiskerLeft H adj.counit) R) n).app X) =
    𝟙 (L.obj (((H ⋙ R).rightDerived n).obj X))
  rw [← L.map_comp]
  have h :
      (NatTrans.rightDerived (whiskerLeft (H ⋙ R) adj.unit) n).app X ≫
          (NatTrans.rightDerived (whiskerRight (whiskerLeft H adj.counit) R) n).app X =
        𝟙 (((H ⋙ R).rightDerived n).obj X) := by
    exact congrArg
      (fun τ : (H ⋙ R).rightDerived n ⟶ (H ⋙ R).rightDerived n => τ.app X)
      (adj.rightDerived_coefficient_right_triangle H n)
  rw [h, L.map_id]

/-- **Inverse-unit counit formula.** For $H:C\to D$, $n\ge0$,
$u_{RH}^n:L\mathrm R^n(RH)\cong L\mathrm R^n(RLRH)$ satisfies
$(u_{RH}^n)^{-1}=L\mathrm R^n(Rε_H)$, with counit $ε_H:LRH\to H$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$H$ and $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** The localized right triangle and uniqueness of the inverse. -/
theorem rightDerivedLocalizationUnitIso_inv_eq_counit
    (H : C ⥤ D) [H.Additive] (n : ℕ) :
    (adj.rightDerivedLocalizationUnitIso (H ⋙ R) n).inv =
      whiskerRight
        (NatTrans.rightDerived (whiskerRight (whiskerLeft H adj.counit) R) n) L := by
  let u := adj.rightDerivedLocalizationUnitIso (H ⋙ R) n
  let c := whiskerRight
    (NatTrans.rightDerived (whiskerRight (whiskerLeft H adj.counit) R) n) L
  have hc : u.hom ≫ c = 𝟙 ((H ⋙ R).rightDerived n ⋙ L) :=
    adj.rightDerived_localization_right_triangle H n
  change u.inv = c
  apply (cancel_epi u.hom).mp
  rw [u.hom_inv_id]
  exact hc.symm

/-- **Pointwise inverse-unit formula.** For $H:C\to D$, $n\ge0$,
$X\in C$, $(u_{RH}^n)^{-1}_X=L((\mathrm R^n(Rε_H))_X)$, where
$u_{RH}^n:L\mathrm R^n(RH)\cong L\mathrm R^n(RLRH)$ is the unit
and $ε_H:LRH\to H$ the counit.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$H$ and $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Evaluation of the inverse-unit counit formula. -/
@[simp]
theorem rightDerivedLocalizationUnitIso_inv_app_eq_counit
    (H : C ⥤ D) [H.Additive] (n : ℕ) (X : C) :
    (adj.rightDerivedLocalizationUnitIso (H ⋙ R) n).inv.app X =
      L.map
        ((NatTrans.rightDerived (whiskerRight (whiskerLeft H adj.counit) R) n).app X) := by
  exact congrArg
    (fun τ : ((H ⋙ R) ⋙ (L ⋙ R)).rightDerived n ⋙ L ⟶
        (H ⋙ R).rightDerived n ⋙ L => τ.app X)
    (adj.rightDerivedLocalizationUnitIso_inv_eq_counit H n)

/-- **Counit naturality.** For $β:H\to K$, $n\ge0$,
$L\mathrm R^n(Rε_K)\circ L\mathrm R^n(RLRβ)
=L\mathrm R^n(Rβ)\circ L\mathrm R^n(Rε_H)$, where $ε_H,ε_K$ are counits.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$H,K:C\to D$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Unit naturality and the explicit inverse counit. -/
theorem rightDerived_localization_counit_naturality
    (H K : C ⥤ D) [H.Additive] [K.Additive] (β : H ⟶ K) (n : ℕ) :
    whiskerRight (NatTrans.rightDerived (whiskerRight β ((R ⋙ L) ⋙ R)) n) L ≫
        whiskerRight
          (NatTrans.rightDerived (whiskerRight (whiskerLeft K adj.counit) R) n) L =
      whiskerRight
          (NatTrans.rightDerived (whiskerRight (whiskerLeft H adj.counit) R) n) L ≫
        whiskerRight (NatTrans.rightDerived (whiskerRight β R) n) L := by
  rw [← adj.rightDerivedLocalizationUnitIso_inv_eq_counit K n,
    ← adj.rightDerivedLocalizationUnitIso_inv_eq_counit H n]
  let u := adj.rightDerivedLocalizationUnitIso (H ⋙ R) n
  let v := adj.rightDerivedLocalizationUnitIso (K ⋙ R) n
  let a := whiskerRight (NatTrans.rightDerived (whiskerRight β R) n) L
  let b := whiskerRight
    (NatTrans.rightDerived (whiskerRight (whiskerRight β R) (L ⋙ R)) n) L
  have hs : u.hom ≫ b = a ≫ v.hom :=
    adj.rightDerivedLocalizationUnitIso_naturality
      (H ⋙ R) (K ⋙ R) (whiskerRight β R) n
  change b ≫ v.inv = u.inv ≫ a
  calc
    b ≫ v.inv = (u.inv ≫ (u.hom ≫ b)) ≫ v.inv := by simp [Category.assoc]
    _ = (u.inv ≫ (a ≫ v.hom)) ≫ v.inv := by rw [hs]
    _ = u.inv ≫ a := by simp [Category.assoc]

end CategoryTheory.Adjunction
