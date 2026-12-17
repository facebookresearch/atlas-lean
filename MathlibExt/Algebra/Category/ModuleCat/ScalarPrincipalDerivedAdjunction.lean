/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.LocalMappedProjectiveAdjunction
public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionPrincipalResolution
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalProjectivePresentationMaps

/-!
**Local derived extension–restriction adjunction for a regular principal quotient.**

Let $f:R\to S$ be a ring homomorphism and write $E_f$ for the original right-module
scalar-extension functor and $U_f$ for restriction along $f^{\mathrm{op}}$.
If $a$ and $f(a)$ are left regular, the published mapped principal resolution
earns the local augmentation quasi-isomorphism needed for the Ext adjunction.

For every right $S$-module $N$ and natural degree $n$, this gives
$\operatorname{Ext}^n_S(E_f(R/aR),N)\simeq\operatorname{Ext}^n_R(R/aR,U_fN)$.
The original full quotient isomorphism then gives the equivalent formulation
with $S/f(a)S$ as the source. Scalar extension is not assumed exact or flat.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.ProjectiveResolution

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S] (f : R →+* S)

/-- **The generic mapped augmentation is the original principal augmentation.**

For left-regular $a\in R$, the generic mapped augmentation of the original
principal projective resolution is the displayed scalar-extended principal
augmentation. Both degree-zero maps are $E_f$ of the original quotient projection.
The comparison retains the full lift height $h=\max(u_R,u_S,v)$.

Source: derived here.
-/
theorem principalScalarLocalAugmentation_eq (a : R) (ha : IsLeftRegular a) :
    localMappedAugmentation (principalScalarExtension.{uR, uS, v} R S f)
        (projectiveResolution.{uR, max uR uS v} R a ha) =
      principalScalarExtensionMappedAugmentation R S f a ha := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (localMappedAugmentation (principalScalarExtension.{uR, uS, v} R S f)
      (projectiveResolution.{uR, max uR uS v} R a ha)).f 0 =
    (principalScalarExtensionMappedAugmentation R S f a ha).f 0
  rw [localMappedAugmentation_f_zero, principalScalarExtensionMappedAugmentation_f_zero]
  change (principalScalarExtension R S f).map
      (cokernel.π (leftMultiplication.{uR, max uR uS v} R a)) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- **Local projectivity of the mapped principal complex.**

For left-regular $a\in R$, every term of the scalar-extended original
principal projective resolution is projective over $S$. This follows from the
published extension–restriction adjunction and its earned projectivity preservation.

Source: derived here.
-/
theorem principalScalarLocalDegreewiseProjective (a : R) (ha : IsLeftRegular a) (n : ℕ) :
    Projective ((principalScalarExtension.{uR, uS, v} R S f).obj
      ((projectiveResolution.{uR, max uR uS v} R a ha).complex.X n)) := by
  letI : (principalScalarExtension.{uR, uS, v} R S f).PreservesProjectiveObjects :=
    principalScalarExtension_preservesProjectiveObjects R S f
  letI : Projective ((projectiveResolution.{uR, max uR uS v} R a ha).complex.X n) :=
    (projectiveResolution.{uR, max uR uS v} R a ha).projective n
  infer_instance

/-- **Earned local augmentation quasi-isomorphism.**

For left-regular $a,f(a)$, the displayed generic mapped augmentation is
a quasi-isomorphism because it equals the original scalar principal augmentation.
The result is local to this principal model and does not assert global exactness of $E_f$.

Source: derived here.
-/
theorem principalScalarLocalAugmentation_quasiIso (a : R)
    (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a)) :
    HomologicalComplex.QuasiIso
      (localMappedAugmentation (principalScalarExtension.{uR, uS, v} R S f)
        (projectiveResolution.{uR, max uR uS v} R a ha)) := by
  rw [principalScalarLocalAugmentation_eq]
  exact principalScalarExtensionMappedAugmentation_quasiIso R S f a ha hfa

/-- **All-degree local Ext adjunction on the scalar-extended principal source.**

For left-regular $a,f(a)$, a right $S$-module $N$ and $n\in\mathbb N$,
the original extension–restriction adjunction gives
$\operatorname{Ext}^n_S(E_f(R/aR),N)\simeq\operatorname{Ext}^n_R(R/aR,U_fN)$.
It uses the locally mapped projective model above, without assuming $E_f$ exact.

Source: derived here.
-/
def principalScalarLocalExtAddEquiv (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (N : ModuleCat.{max uR uS v} Sᵐᵒᵖ) (n : ℕ) :
    Ext.{max uR uS v}
        ((principalScalarExtension.{uR, uS, v} R S f).obj (quotient.{uR, max uR uS v} R a)) N n ≃+
      Ext.{max uR uS v} (quotient.{uR, max uR uS v} R a)
        ((ModuleCat.restrictScalars f.op).obj N) n :=
  (principalScalarExtensionRestrictionAdjunction R S f).extAddEquivOfLocalMappedResolution
    (projectiveResolution.{uR, max uR uS v} R a ha)
    (principalScalarLocalDegreewiseProjective R S f a ha)
    (principalScalarLocalAugmentation_quasiIso R S f a ha hfa) N n

/-- **Canonical principal-quotient formulation of the local Ext adjunction.**

For left-regular $a,f(a)$, the full quotient isomorphism
$E_f(R/aR)\simeq S/f(a)S$ identifies the local Ext comparison with
$\operatorname{Ext}^n_S(S/f(a)S,N)\simeq\operatorname{Ext}^n_R(R/aR,U_fN)$.
Source transport is the existing Ext functor applied to the opposite quotient isomorphism.

Source: derived here.
-/
def principalScalarQuotientExtAddEquiv (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (N : ModuleCat.{max uR uS v} Sᵐᵒᵖ) (n : ℕ) :
    Ext.{max uR uS v} (quotient.{uS, max uR uS v} S (f a)) N n ≃+
      Ext.{max uR uS v} (quotient.{uR, max uR uS v} R a)
        ((ModuleCat.restrictScalars f.op).obj N) n :=
  ((((extFunctor n).flip.obj N).mapIso
      (principalScalarExtensionFullQuotientIso.{uR, uS, v} R S f a).op).addCommGroupIsoToAddEquiv).trans
    (principalScalarLocalExtAddEquiv R S f a ha hfa N n)

/-- **The local scalar Ext comparison reads every native model generator.**

For a closed coefficient map $c:E_f(P_n)\to N$ in the original principal
model, its native generator maps to the native generator of the adjoint
$\widehat c:P_n\to U_fN$. The comparison uses the original full lift and all natural degrees.

Source: derived here.
-/
theorem principalScalarLocalExtAddEquiv_extMk (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (N : ModuleCat.{max uR uS v} Sᵐᵒᵖ) (n : ℕ)
    (c : (principalScalarExtension.{uR, uS, v} R S f).obj
        ((projectiveResolution.{uR, max uR uS v} R a ha).complex.X n) ⟶ N)
    (hc : (principalScalarExtension R S f).map
      ((projectiveResolution.{uR, max uR uS v} R a ha).complex.d (n + 1) n) ≫ c = 0) :
    principalScalarLocalExtAddEquiv R S f a ha hfa N n
      ((localMappedResolution (principalScalarExtension R S f)
        (projectiveResolution.{uR, max uR uS v} R a ha)
        (principalScalarLocalDegreewiseProjective R S f a ha)
        (principalScalarLocalAugmentation_quasiIso R S f a ha hfa)).extMk c (n + 1) rfl hc) =
      (projectiveResolution.{uR, max uR uS v} R a ha).extMk
        ((principalScalarExtensionRestrictionAdjunction R S f).homEquiv
          ((projectiveResolution.{uR, max uR uS v} R a ha).complex.X n) N c)
        (n + 1) rfl (by
          simpa only [Adjunction.homEquiv_naturality_left, Adjunction.homAddEquiv_zero] using
            congrArg ((principalScalarExtensionRestrictionAdjunction R S f).homEquiv
              ((projectiveResolution.{uR, max uR uS v} R a ha).complex.X (n + 1)) N) hc) :=
  (principalScalarExtensionRestrictionAdjunction R S f).extAddEquivOfLocalMappedResolution_extMk
    (projectiveResolution.{uR, max uR uS v} R a ha)
    (principalScalarLocalDegreewiseProjective R S f a ha)
    (principalScalarLocalAugmentation_quasiIso R S f a ha hfa) N n c hc

/-- **All-degree source naturality for a principal presentation square.**

For $sa=br$, left-regular $a,b,f(a),f(b)$ and the original quotient map
$q_{r,s}:R/aR\to R/bR$, the local Ext adjunction commutes with pullback by
$E_f(q_{r,s})$ and by $q_{r,s}$ in every natural degree. The supplied comparison
has the original degree-zero parameter $s$ and degree-one parameter $r$.
No global exactness of scalar extension is assumed.

Source: derived here.
-/
theorem principalScalarLocalExtAddEquiv_source
    (a b r s : R) (h : s * a = b * r)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (hfa : IsLeftRegular (f a)) (hfb : IsLeftRegular (f b))
    (N : ModuleCat.{max uR uS v} Sᵐᵒᵖ) (n : ℕ)
    (e : Ext.{max uR uS v}
      ((principalScalarExtension.{uR, uS, v} R S f).obj (quotient.{uR, max uR uS v} R b)) N n) :
    principalScalarLocalExtAddEquiv R S f a ha hfa N n
        ((Ext.mk₀ ((principalScalarExtension R S f).map
          (principalQuotientMap.{uR, max uR uS v} R a b r s h))).comp e (zero_add n)) =
      (Ext.mk₀ (principalQuotientMap.{uR, max uR uS v} R a b r s h)).comp
        (principalScalarLocalExtAddEquiv R S f b hb hfb N n e) (zero_add n) :=
  (principalScalarExtensionRestrictionAdjunction R S f).extAddEquivOfLocalMappedResolution_source
    (projectiveResolution.{uR, max uR uS v} R a ha)
    (principalScalarLocalDegreewiseProjective R S f a ha)
    (principalScalarLocalAugmentation_quasiIso R S f a ha hfa)
    (projectiveResolution.{uR, max uR uS v} R b hb)
    (principalScalarLocalDegreewiseProjective R S f b hb)
    (principalScalarLocalAugmentation_quasiIso R S f b hb hfb)
    (principalProjectivePresentationHom.{uR, max uR uS v} R a b r s h ha hb) N n e

end ModuleCat.RegularElement
