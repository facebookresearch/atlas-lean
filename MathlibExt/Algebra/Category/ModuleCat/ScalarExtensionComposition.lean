/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionRestrictionAdjunction
public import Mathlib.Algebra.Homology.Additive

/-!
**Composition of right scalar extension through restriction adjunctions.**

Let $f:R\to S$ and $g:S\to T$ be homomorphisms of arbitrary rings.
Use a common carrier height for the three right-module categories.
The extension–restriction adjunctions and the canonical composition
$U_{gf}\simeq U_gU_f$ construct $E_fE_g\simeq E_{gf}$ by uniqueness of left adjoints.

The comparison sends the successive coefficient units
$(m\otimes1_S)\otimes1_T$ to $m\otimes1_T$.
No flatness, preservation of projective resolutions, or supplied tensor comparison is assumed.
Mapping homological complexes uses the corresponding existing functor isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace ModuleCat.RegularElement

universe uR uS uT v

variable (R : Type uR) (S : Type uS) (T : Type uT) [Ring R] [Ring S] [Ring T]
  (f : R →+* S) (g : S →+* T)

/-- **Composite extension adjunction at the original carrier height.**

For $f:R\to S$, $g:S\to T$ and $h=\max(u_R,u_S,u_T,v)$,
successive right scalar extension $E_fE_g$ is left adjoint to $U_{gf}$
on the right-module categories at height $h$.
The right adjoint is identified through the canonical restriction composition.

Source: derived here.
-/
def principalScalarExtensionCompAdjunction :
    principalScalarExtension.{uR, uS, max uT v} R S f ⋙
      principalScalarExtension.{uS, uT, max uR v} S T g ⊣
        ModuleCat.restrictScalars (g.comp f).op :=
  ((principalScalarExtensionRestrictionAdjunction.{uR, uS, max uT v} R S f).comp
      (principalScalarExtensionRestrictionAdjunction.{uS, uT, max uR v} S T g)).ofNatIsoRight
    (ModuleCat.restrictScalarsComp.{max uR uS uT v} f.op g.op).symm

/-- **Canonical right scalar-extension composition isomorphism.**

For ring homomorphisms $f:R\to S$, $g:S\to T$ and the common carrier height,
uniqueness of the left adjoint to restriction constructs $E_fE_g\simeq E_{gf}$.
It identifies successive balanced tensor extension with extension along $g\circ f$.

Source: derived here.
-/
def principalScalarExtensionCompIso :
    principalScalarExtension.{uR, uS, max uT v} R S f ⋙
      principalScalarExtension.{uS, uT, max uR v} S T g ≅
        principalScalarExtension.{uR, uT, max uS v} R T (g.comp f) :=
  Adjunction.leftAdjointUniq (principalScalarExtensionCompAdjunction R S T f g)
    (principalScalarExtensionRestrictionAdjunction.{uR, uT, max uS v} R T (g.comp f))

/-- **Coefficient-unit formula for the composite adjunction.**

For $f:R\to S$, $g:S\to T$ and a right $R$-module $M$, the unit of
$E_fE_g\dashv U_{gf}$ is $j_M^f$ followed by $U_f(j^g_{E_fM})$
and the inverse restriction-composition coordinate. Here $j_M^f(m)=m\otimes1_S$.

Source: derived here.
-/
theorem principalScalarExtensionCompAdjunction_unit
    (M : ModuleCat.{max uR uS uT v} Rᵐᵒᵖ) :
    (principalScalarExtensionCompAdjunction.{uR, uS, uT, v} R S T f g).unit.app M =
      principalScalarExtensionUnit.{uR, uS, max uT v} R S f M ≫
        (ModuleCat.restrictScalars f.op).map
          (principalScalarExtensionUnit.{uS, uT, max uR v} S T g
            ((principalScalarExtension.{uR, uS, max uT v} R S f).obj M)) ≫
        (ModuleCat.restrictScalarsComp.{max uR uS uT v} f.op g.op).inv.app
          ((principalScalarExtension.{uS, uT, max uR v} S T g).obj
            ((principalScalarExtension.{uR, uS, max uT v} R S f).obj M)) := by
  change ((principalScalarExtensionRestrictionAdjunction.{uR, uS, max uT v} R S f).comp
      (principalScalarExtensionRestrictionAdjunction.{uS, uT, max uR v} S T g)).unit.app M ≫
      (ModuleCat.restrictScalarsComp.{max uR uS uT v} f.op g.op).inv.app _ = _
  rw [Adjunction.comp_unit_app, principalScalarExtensionRestrictionAdjunction_unit,
    principalScalarExtensionRestrictionAdjunction_unit, Category.assoc]

/-- **Unit normalization of the extension composition comparison.**

For $f:R\to S$, $g:S\to T$ and a right $R$-module $M$, the comparison
$\mu:E_fE_g\simeq E_{gf}$ satisfies
$U_{gf}(\mu_M)\eta_M^{f,g}=j_M^{gf}$, where $\eta^{f,g}$ is the composite-adjunction unit.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionCompIso_unit
    (M : ModuleCat.{max uR uS uT v} Rᵐᵒᵖ) :
    (principalScalarExtensionCompAdjunction.{uR, uS, uT, v} R S T f g).unit.app M ≫
        (ModuleCat.restrictScalars (g.comp f).op).map
          ((principalScalarExtensionCompIso R S T f g).hom.app M) =
      principalScalarExtensionUnit.{uR, uT, max uS v} R T (g.comp f) M := by
  rw [principalScalarExtensionCompIso]
  simpa only [principalScalarExtensionRestrictionAdjunction_unit] using
    Adjunction.unit_leftAdjointUniq_hom_app (principalScalarExtensionCompAdjunction R S T f g)
      (principalScalarExtensionRestrictionAdjunction.{uR, uT, max uS v} R T (g.comp f)) M

/-- **Successive unit classes have the composite unit coordinate.**

For $f:R\to S$, $g:S\to T$, a right $R$-module $M$ and $m\in M$,
the comparison $\mu:E_fE_g\simeq E_{gf}$ sends
$(m\otimes1_S)\otimes1_T$ to $m\otimes1_T$.
The assertion concerns the coefficient units of the constructed adjunctions.

Source: derived here.
-/
theorem principalScalarExtensionCompIso_unit_apply
    (M : ModuleCat.{max uR uS uT v} Rᵐᵒᵖ) (m : M) :
    ((principalScalarExtensionCompIso.{uR, uS, uT, v} R S T f g).hom.app M).hom
        ((principalScalarExtensionUnit.{uS, uT, max uR v} S T g
          ((principalScalarExtension.{uR, uS, max uT v} R S f).obj M)).hom
          ((principalScalarExtensionUnit.{uR, uS, max uT v} R S f M).hom m)) =
      (principalScalarExtensionUnit.{uR, uT, max uS v} R T (g.comp f) M).hom m := by
  have h := congrArg (fun k : M ⟶ (ModuleCat.restrictScalars (g.comp f).op).obj
      ((principalScalarExtension.{uR, uT, max uS v} R T (g.comp f)).obj M) => k.hom)
    (principalScalarExtensionCompIso_unit.{uR, uS, uT, v} R S T f g M)
  rw [principalScalarExtensionCompAdjunction_unit, ModuleCat.hom_comp] at h
  have he := DFunLike.congr_fun h m
  change ((principalScalarExtensionCompIso R S T f g).hom.app M).hom
      ((principalScalarExtensionUnit.{uS, uT, max uR v} S T g
        ((principalScalarExtension.{uR, uS, max uT v} R S f).obj M)).hom
        ((principalScalarExtensionUnit.{uR, uS, max uT v} R S f M).hom m)) =
    (principalScalarExtensionUnit.{uR, uT, max uS v} R T (g.comp f) M).hom m at he
  exact he

/-- **Homological-complex comparison for successive scalar extension.**

For $f:R\to S$, $g:S\to T$ and any complex shape $c$, the constructed
isomorphism $E_fE_g\simeq E_{gf}$ induces an isomorphism between the mapped
homological-complex functors. This does not assert that either extension is exact.

Source: derived here.
-/
def principalScalarExtensionCompComplexIso {ι : Type*} (c : ComplexShape ι) :
    (principalScalarExtension.{uR, uS, max uT v} R S f).mapHomologicalComplex c ⋙
      (principalScalarExtension.{uS, uT, max uR v} S T g).mapHomologicalComplex c ≅
        (principalScalarExtension.{uR, uT, max uS v} R T (g.comp f)).mapHomologicalComplex c :=
  Functor.mapHomologicalComplexCompIso (principalScalarExtensionCompIso R S T f g) c

/-- **Identity scalar-extension adjunction.**

For a ring $R$, right scalar extension along $\mathrm{id}_R$ is left adjoint
to the identity functor on right $R$-modules. The right-adjoint identification
is the canonical identity restriction comparison.

Source: derived here.
-/
def principalScalarExtensionIdentityAdjunction :
    principalScalarExtension.{uR, uR, v} R R (RingHom.id R) ⊣
      𝟭 (ModuleCat.{max uR v} Rᵐᵒᵖ) :=
  (principalScalarExtensionRestrictionAdjunction.{uR, uR, v} R R (RingHom.id R)).ofNatIsoRight
    (ModuleCat.restrictScalarsId Rᵐᵒᵖ)

/-- **Canonical identity scalar-extension isomorphism.**

For a ring $R$, uniqueness of the left adjoint to the identity gives
$E_{\mathrm{id}_R}\simeq\mathrm{id}$ on right $R$-modules.
Its coefficient unit is normalized by $m\otimes1\mapsto m$.

Source: derived here.
-/
def principalScalarExtensionIdentityIso :
    principalScalarExtension.{uR, uR, v} R R (RingHom.id R) ≅
      𝟭 (ModuleCat.{max uR v} Rᵐᵒᵖ) :=
  Adjunction.leftAdjointUniq (principalScalarExtensionIdentityAdjunction.{uR, v} R) Adjunction.id

/-- **Identity extension-adjunction coefficient unit.**

For a ring $R$ and a right $R$-module $M$, the unit of
$E_{\mathrm{id}_R}\dashv\mathrm{id}$ is $j_M(m)=m\otimes1$ followed by
the identity restriction coordinate on $E_{\mathrm{id}_R}(M)$.

Source: derived here.
-/
theorem principalScalarExtensionIdentityAdjunction_unit
    (M : ModuleCat.{max uR v} Rᵐᵒᵖ) :
    (principalScalarExtensionIdentityAdjunction.{uR, v} R).unit.app M =
      principalScalarExtensionUnit.{uR, uR, v} R R (RingHom.id R) M ≫
        (ModuleCat.restrictScalarsId Rᵐᵒᵖ).hom.app
          ((principalScalarExtension.{uR, uR, v} R R (RingHom.id R)).obj M) := by
  change (principalScalarExtensionRestrictionAdjunction.{uR, uR, v}
    R R (RingHom.id R)).unit.app M ≫ _ = _
  rw [principalScalarExtensionRestrictionAdjunction_unit]

/-- **Identity extension comparison on coefficient units.**

For a ring $R$, a right $R$-module $M$ and $m\in M$, the canonical identity
comparison $E_{\mathrm{id}_R}(M)\to M$ sends the coefficient unit $m\otimes1$ to $m$.

Source: derived here.
-/
theorem principalScalarExtensionIdentityIso_unit_apply
    (M : ModuleCat.{max uR v} Rᵐᵒᵖ) (m : M) :
    ((principalScalarExtensionIdentityIso.{uR, v} R).hom.app M).hom
        ((principalScalarExtensionUnit.{uR, uR, v} R R (RingHom.id R) M).hom m) = m := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (principalScalarExtensionIdentityAdjunction.{uR, v} R) Adjunction.id M
  rw [principalScalarExtensionIdentityAdjunction_unit] at h
  have he := ConcreteCategory.congr_hom h m
  change ((principalScalarExtensionIdentityIso.{uR, v} R).hom.app M).hom
    ((principalScalarExtensionUnit.{uR, uR, v} R R (RingHom.id R) M).hom m) = m at he
  exact he

end ModuleCat.RegularElement
