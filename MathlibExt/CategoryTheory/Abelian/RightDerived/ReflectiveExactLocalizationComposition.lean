/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalizationUnitCounit
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension

/-!
# Composite reflective localization

For $L:E\to D\dashv R$, $M:D\to B\dashv S$, write units
$η_1:1_E\to RL$, $η_2:1_D\to SM$ and counits $ε_1:LR\to1_D$,
$ε_2:MS\to1_B$. The composite is $ML\dashv RS$. Its coefficient unit
factors as $F\to RLF\to RSMLF$. After right derivation and $ML$, both
stages are invertible and natural in $F$, with explicit inverse counit factors.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
coefficients and adjunctions; $L,M$ left exact, $R,S$ fully faithful.

**Source.** Composite adjunction formulas, triangles, and right derivation.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uE vE uD vD uB vB

namespace CategoryTheory.Adjunction

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  {L : E ⥤ D} {R : D ⥤ E} {M : D ⥤ B} {S : B ⥤ D}
  [L.Additive] [R.Additive] [M.Additive] [S.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteLimits M]
  [R.Full] [R.Faithful] [S.Full] [S.Faithful]
  (adj₁ : L ⊣ R) (adj₂ : M ⊣ S)

include adj₁ adj₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]

/-- **Composite coefficient unit.** For additive $F:C\to E$, put
$θ_1=η_{1,F}:F\to RLF$, $θ_2=Rη_{2,LF}:RLF\to RSMLF$. The composite
unit $θ_{12}:F\to RSMLF$ equals $θ_2\circ θ_1$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact and $R,S$
fully faithful. $η_1,η_2$ are their units.

**Source.** The composite adjunction unit formula. -/
theorem localization_coefficient_comp_unit (F : C ⥤ E) [F.Additive] :
    whiskerLeft F (adj₁.comp adj₂).unit =
      whiskerLeft F adj₁.unit ≫
        whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R := by
  apply NatTrans.ext'
  funext X
  change (adj₁.comp adj₂).unit.app (F.obj X) =
    adj₁.unit.app (F.obj X) ≫ R.map (adj₂.unit.app (L.obj (F.obj X)))
  rw [Adjunction.comp_unit_app]

/-- **Composite coefficient counit.** For additive $H:C\to B$,
$ε_{12,H}=ε_{2,H}\circ Mε_{1,SH}$, where $ε_1:LR\to1_D$,
$ε_2:MS\to1_B$ are the counits and $ε_{12}:MLRS\to1_B$ is composite.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact and $R,S$
fully faithful.

**Source.** The composite adjunction counit formula. -/
theorem localization_coefficient_comp_counit (H : C ⥤ B) [H.Additive] :
    whiskerLeft H (adj₁.comp adj₂).counit =
      whiskerRight (whiskerLeft (H ⋙ S) adj₁.counit) M ≫
        whiskerLeft H adj₂.counit := by
  apply NatTrans.ext'
  funext X
  change (adj₁.comp adj₂).counit.app (H.obj X) =
    M.map (adj₁.counit.app (S.obj (H.obj X))) ≫ adj₂.counit.app (H.obj X)
  rw [Adjunction.comp_counit_app]

/-- **Derived composite unit.** For additive $F:C\to E$, $n\ge0$,
set $θ_1=η_{1,F}$, $θ_2=Rη_{2,LF}$, $θ_{12}=η_{12,F}$. Then
$\mathrm R^nθ_{12}=\mathrm R^nθ_2\circ\mathrm R^nθ_1$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully
faithful. $η_1,η_2,η_{12}$ are the individual and composite units.

**Source.** The composite unit and right-derivation functoriality. -/
theorem rightDerived_coefficient_comp_unit
    (F : C ⥤ E) [F.Additive] (n : ℕ) :
    NatTrans.rightDerived (whiskerLeft F (adj₁.comp adj₂).unit) n =
      NatTrans.rightDerived (whiskerLeft F adj₁.unit) n ≫
        NatTrans.rightDerived (whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R) n := by
  rw [adj₁.localization_coefficient_comp_unit adj₂ F, NatTrans.rightDerived_comp]

/-- **Derived composite counit.** For additive $H:C\to B$, $n\ge0$,
$\mathrm R^nε_{12,H}=\mathrm R^nε_{2,H}\circ\mathrm R^n(Mε_{1,SH})$,
with $ε_1:LR\to1_D$, $ε_2:MS\to1_B$, $ε_{12}:MLRS\to1_B$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact and $R,S$
fully faithful.

**Source.** The composite counit and right-derivation functoriality. -/
theorem rightDerived_coefficient_comp_counit
    (H : C ⥤ B) [H.Additive] (n : ℕ) :
    NatTrans.rightDerived (whiskerLeft H (adj₁.comp adj₂).counit) n =
      NatTrans.rightDerived (whiskerRight (whiskerLeft (H ⋙ S) adj₁.counit) M) n ≫
        NatTrans.rightDerived (whiskerLeft H adj₂.counit) n := by
  rw [adj₁.localization_coefficient_comp_counit adj₂ H, NatTrans.rightDerived_comp]

/-- **Localized unit factorization.** For additive $F:C\to E$, $n\ge0$,
put $u_1=L\mathrm R^nη_{1,F}$, $v_F=ML\mathrm R^n(Rη_{2,LF})$,
$u_{12}=ML\mathrm R^nη_{12,F}$. Then $u_{12}=v_F\circ M u_1$, through
$ML\mathrm R^nF\to ML\mathrm R^n(RLF)\to ML\mathrm R^n(RSMLF)$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully
faithful. The maps $η$ are their coefficient units.

**Source.** The derived unit factorization followed by $ML$. -/
theorem rightDerived_localization_comp_unit_factorization
    (F : C ⥤ E) [F.Additive] (n : ℕ) :
    whiskerRight (NatTrans.rightDerived (whiskerLeft F (adj₁.comp adj₂).unit) n)
        (L ⋙ M) =
      whiskerRight (NatTrans.rightDerived (whiskerLeft F adj₁.unit) n) (L ⋙ M) ≫
        whiskerRight
          (NatTrans.rightDerived (whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R) n)
          (L ⋙ M) := by
  apply NatTrans.ext'
  funext X
  change (L ⋙ M).map
      ((NatTrans.rightDerived (whiskerLeft F (adj₁.comp adj₂).unit) n).app X) =
    (L ⋙ M).map ((NatTrans.rightDerived (whiskerLeft F adj₁.unit) n).app X) ≫
      (L ⋙ M).map
        ((NatTrans.rightDerived (whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R) n).app X)
  simp only [adj₁.rightDerived_coefficient_comp_unit adj₂ F n,
    NatTrans.comp_app, CategoryTheory.Functor.map_comp]

/-- **Invertible second stage.** For additive $F:C\to E$, $n\ge0$,
$Rη_{2,LF}:RLF\to RSMLF$ induces an invertible map
$v_F:ML\mathrm R^n(RLF)\to ML\mathrm R^n(RSMLF)$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact and $R,S$
fully faithful. $η_2:1_D\to SM$ is the second unit.

**Source.** Cancellation between the first and composite unit isomorphisms. -/
theorem rightDerived_localization_second_unit_isIso
    (F : C ⥤ E) [F.Additive] (n : ℕ) :
    IsIso (whiskerRight
      (NatTrans.rightDerived (whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R) n)
      (L ⋙ M)) := by
  let a := whiskerRight (NatTrans.rightDerived (whiskerLeft F adj₁.unit) n) (L ⋙ M)
  let b := whiskerRight
    (NatTrans.rightDerived (whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R) n) (L ⋙ M)
  let c := whiskerRight
    (NatTrans.rightDerived (whiskerLeft F (adj₁.comp adj₂).unit) n) (L ⋙ M)
  letI : IsIso a := by
    change IsIso
      (whiskerRight
        (whiskerRight (NatTrans.rightDerived (whiskerLeft F adj₁.unit) n) L) M)
    letI := adj₁.rightDerived_localization_unit_isIso F n
    infer_instance
  letI : IsIso c := (adj₁.comp adj₂).rightDerived_localization_unit_isIso F n
  have h : c = a ≫ b := adj₁.rightDerived_localization_comp_unit_factorization adj₂ F n
  have hb : b = inv a ≫ c := by
    calc
      b = inv a ≫ (a ≫ b) := by simp [Category.assoc]
      _ = inv a ≫ c := by rw [← h]
  change IsIso b
  rw [hb]
  infer_instance

/-- **Second-stage isomorphism.** For additive $F:C\to E$, $n\ge0$,
$Rη_{2,LF}$ defines $v_F:ML\mathrm R^n(RLF)\cong ML\mathrm R^n(RSMLF)$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact and $R,S$
fully faithful. $η_2:1_D\to SM$ is the second unit.

**Source.** Invertibility of the mapped derived second unit. -/
def rightDerivedLocalizationSecondUnitIso
    (F : C ⥤ E) [F.Additive] (n : ℕ) :
    (F ⋙ (L ⋙ R)).rightDerived n ⋙ (L ⋙ M) ≅
      (F ⋙ ((L ⋙ M) ⋙ (S ⋙ R))).rightDerived n ⋙ (L ⋙ M) := by
  letI := adj₁.rightDerived_localization_second_unit_isIso adj₂ F n
  exact asIso (whiskerRight
    (NatTrans.rightDerived (whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R) n) (L ⋙ M))

/-- **Canonical unit coherence.** For additive $F:C\to E$, $n\ge0$,
the coefficient-unit isomorphisms $u_1:L\mathrm R^nF\cong L\mathrm R^n(RLF)$,
$v_F:ML\mathrm R^n(RLF)\cong ML\mathrm R^n(RSMLF)$ and
$u_{12}:ML\mathrm R^nF\cong ML\mathrm R^n(RSMLF)$ obey
$u_{12}=v_F\circ M u_1$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully faithful.

**Source.** The defining maps and composite unit factorization. -/
theorem rightDerivedLocalizationUnitIso_comp
    (F : C ⥤ E) [F.Additive] (n : ℕ) :
    (adj₁.comp adj₂).rightDerivedLocalizationUnitIso F n =
      isoWhiskerRight (adj₁.rightDerivedLocalizationUnitIso F n) M ≪≫
        adj₁.rightDerivedLocalizationSecondUnitIso adj₂ F n := by
  apply Iso.ext
  change whiskerRight (NatTrans.rightDerived (whiskerLeft F (adj₁.comp adj₂).unit) n)
      (L ⋙ M) =
    whiskerRight (NatTrans.rightDerived (whiskerLeft F adj₁.unit) n) (L ⋙ M) ≫
      whiskerRight
        (NatTrans.rightDerived (whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R) n) (L ⋙ M)
  exact adj₁.rightDerived_localization_comp_unit_factorization adj₂ F n

/-- **Inverse unit coherence.** For additive $F:C\to E$, $n\ge0$,
the coefficient-unit isomorphisms along
$ML\mathrm R^nF\to ML\mathrm R^n(RLF)\to ML\mathrm R^n(RSMLF)$ satisfy
$u_{12}^{-1}=(M u_1)^{-1}\circ v_F^{-1}$, with
$u_1:L\mathrm R^nF\cong L\mathrm R^n(RLF)$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully faithful.

**Source.** Inversion of the canonical factorization. -/
theorem rightDerivedLocalizationUnitIso_comp_inv
    (F : C ⥤ E) [F.Additive] (n : ℕ) :
    ((adj₁.comp adj₂).rightDerivedLocalizationUnitIso F n).inv =
      (adj₁.rightDerivedLocalizationSecondUnitIso adj₂ F n).inv ≫
        (isoWhiskerRight (adj₁.rightDerivedLocalizationUnitIso F n) M).inv := by
  rw [adj₁.rightDerivedLocalizationUnitIso_comp adj₂ F n]
  rfl

/-- **Second-stage naturality.** For additive $F,G:C\to E$,
$α:F\to G$, $n\ge0$, set $a=ML\mathrm R^n(RLα)$,
$b=ML\mathrm R^n(RSMLα)$. Units
$v_H:ML\mathrm R^n(RLH)\cong ML\mathrm R^n(RSMLH)$ satisfy
$b\circ v_F=v_G\circ a$, and are induced by $Rη_{2,LH}$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully faithful.

**Source.** Second-unit naturality followed by $R$, right derivation, and $ML$. -/
theorem rightDerivedLocalizationSecondUnitIso_naturality
    (F G : C ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G) (n : ℕ) :
    (adj₁.rightDerivedLocalizationSecondUnitIso adj₂ F n).hom ≫
        whiskerRight
          (NatTrans.rightDerived (whiskerRight α ((L ⋙ M) ⋙ (S ⋙ R))) n) (L ⋙ M) =
      whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) (L ⋙ M) ≫
        (adj₁.rightDerivedLocalizationSecondUnitIso adj₂ G n).hom := by
  have hcoef :
      whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R ≫
          whiskerRight α ((L ⋙ M) ⋙ (S ⋙ R)) =
        whiskerRight α (L ⋙ R) ≫
          whiskerRight (whiskerLeft (G ⋙ L) adj₂.unit) R := by
    apply NatTrans.ext'
    funext X
    change R.map (adj₂.unit.app (L.obj (F.obj X))) ≫
        R.map ((M ⋙ S).map (L.map (α.app X))) =
      R.map (L.map (α.app X)) ≫ R.map (adj₂.unit.app (L.obj (G.obj X)))
    rw [← R.map_comp, ← R.map_comp]
    exact congrArg (fun f => R.map f)
      (adj₂.unit.naturality (L.map (α.app X))).symm
  apply NatTrans.ext'
  funext X
  change (L ⋙ M).map
      ((NatTrans.rightDerived (whiskerRight (whiskerLeft (F ⋙ L) adj₂.unit) R) n).app X) ≫
        (L ⋙ M).map
          ((NatTrans.rightDerived (whiskerRight α ((L ⋙ M) ⋙ (S ⋙ R))) n).app X) =
    (L ⋙ M).map ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X) ≫
      (L ⋙ M).map
        ((NatTrans.rightDerived (whiskerRight (whiskerLeft (G ⋙ L) adj₂.unit) R) n).app X)
  have hd := congrArg
    (fun γ : F ⋙ (L ⋙ R) ⟶ G ⋙ ((L ⋙ M) ⋙ (S ⋙ R)) =>
      (NatTrans.rightDerived γ n).app X) hcoef
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app,
    CategoryTheory.Functor.map_comp] using congrArg (fun f => (L ⋙ M).map f) hd

/-- **Second-stage support.** For additive $F:C\to E$, put
$V_n=ML\mathrm R^n(RLF)$, $W_n=ML\mathrm R^n(RSMLF)$. Then
$\{n:\exists X, V_n(X)\ne0\}=\{n:\exists X, W_n(X)\ne0\}$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully
faithful; nonnegative indices and $X\in C$.

**Source.** Second-stage isomorphisms in every degree. -/
theorem rightDerived_localization_second_unit_support
    (F : C ⥤ E) [F.Additive] :
    FunctorFamily.support (fun n => (F ⋙ (L ⋙ R)).rightDerived n ⋙ (L ⋙ M)) =
      FunctorFamily.support
        (fun n => (F ⋙ ((L ⋙ M) ⋙ (S ⋙ R))).rightDerived n ⋙ (L ⋙ M)) := by
  apply FunctorFamily.support_natIso
  intro n
  exact adj₁.rightDerivedLocalizationSecondUnitIso adj₂ F n

/-- **Inverse through actual counits.** For additive $H:C\to B$,
$n\ge0$, and counits $ε_1:LR\to1_D$, $ε_2:MS\to1_B$, the inverse
composite unit on $RSH$ is
$ML\mathrm R^n(RSε_{2,H})\circ ML\mathrm R^n(RSMε_{1,SH})$.
Form the coefficient maps after $RS$, right derive, then apply $ML$.

**Hypotheses.** $C,E,D,B$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully faithful.

**Source.** The composite counit and localized right triangle. -/
theorem rightDerivedLocalizationUnitIso_comp_inv_eq_counit_factors
    (H : C ⥤ B) [H.Additive] (n : ℕ) :
    ((adj₁.comp adj₂).rightDerivedLocalizationUnitIso (H ⋙ (S ⋙ R)) n).inv =
      whiskerRight
          (NatTrans.rightDerived
            (whiskerRight
              (whiskerRight (whiskerLeft (H ⋙ S) adj₁.counit) M) (S ⋙ R)) n)
          (L ⋙ M) ≫
        whiskerRight
          (NatTrans.rightDerived (whiskerRight (whiskerLeft H adj₂.counit) (S ⋙ R)) n)
          (L ⋙ M) := by
  rw [(adj₁.comp adj₂).rightDerivedLocalizationUnitIso_inv_eq_counit H n]
  have hcoef :
      whiskerRight (whiskerLeft H (adj₁.comp adj₂).counit) (S ⋙ R) =
        whiskerRight
            (whiskerRight (whiskerLeft (H ⋙ S) adj₁.counit) M) (S ⋙ R) ≫
          whiskerRight (whiskerLeft H adj₂.counit) (S ⋙ R) := by
    apply NatTrans.ext'
    funext X
    change (S ⋙ R).map ((whiskerLeft H (adj₁.comp adj₂).counit).app X) =
      (S ⋙ R).map
          ((whiskerRight (whiskerLeft (H ⋙ S) adj₁.counit) M).app X) ≫
        (S ⋙ R).map ((whiskerLeft H adj₂.counit).app X)
    simp only [adj₁.localization_coefficient_comp_counit adj₂ H,
      NatTrans.comp_app, CategoryTheory.Functor.map_comp]
  apply NatTrans.ext'
  funext X
  have hd := congrArg
    (fun γ : ((H ⋙ (S ⋙ R)) ⋙ ((L ⋙ M) ⋙ (S ⋙ R))) ⟶ H ⋙ (S ⋙ R) =>
      (NatTrans.rightDerived γ n).app X) hcoef
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app,
    CategoryTheory.Functor.map_comp] using congrArg (fun f => (L ⋙ M).map f) hd

end CategoryTheory.Adjunction
