/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarLocalMappedModelComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.LocalDerivedAdjunctionComposition
public import MathlibExt.CategoryTheory.Abelian.Ext.LocalDerivedAdjunctionRightIso
public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionComposition

/-!
**Two nonexact scalar extensions through their actual principal mapped models.**

Let $f:R\to S$ and $g:S\to T$ be ring homomorphisms and let
$a,f(a),g(f(a))$ be left regular. All right-module categories use the original
common height $h=\max(u_R,u_S,u_T,v)$.

The first locally mapped principal resolution is compared with the canonical
target resolution over $S$ by its actual full quotient isomorphism. Mapping
that supplied comparison under $E_g$ transfers the locally earned target
augmentation quasi-isomorphism to the actual first mapped model. Hence the
two-stage local derived adjunction is justified without exactness of either extension.

The composite comparison is the iterated comparison in every natural Ext degree.
The canonical restriction composition then gives its right-adjoint coefficient normalization.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.ProjectiveResolution

namespace ModuleCat.RegularElement

universe uR uS uT v

variable (R : Type uR) (S : Type uS) (T : Type uT) [Ring R] [Ring S] [Ring T]
  (f : R →+* S) (g : S →+* T)

/-- **Second-stage image projectivity of the actual first mapped model.**

For left-regular $a,f(a)$, each term of $E_g$ of the locally mapped
$E_f(R/aR)$ resolution is projective over $T$. The first model is projective,
and the original $E_g\dashv U_g$ adjunction preserves projectivity.

Source: derived here.
-/
theorem principalScalarSecondLocalDegreewiseProjective
    (a : R) (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a)) (n : ℕ) :
    Projective ((principalScalarExtension.{uS, uT, max uR v} S T g).obj
      ((localMappedResolution (principalScalarExtension.{uR, uS, max uT v} R S f)
        (projectiveResolution.{uR, max uR uS uT v} R a ha)
        (principalScalarLocalDegreewiseProjective R S f a ha)
        (principalScalarLocalAugmentation_quasiIso R S f a ha hfa)).complex.X n)) := by
  letI : (principalScalarExtension.{uS, uT, max uR v} S T g).PreservesProjectiveObjects :=
    principalScalarExtension_preservesProjectiveObjects S T g
  letI : Projective
      ((localMappedResolution (principalScalarExtension.{uR, uS, max uT v} R S f)
        (projectiveResolution.{uR, max uR uS uT v} R a ha)
        (principalScalarLocalDegreewiseProjective R S f a ha)
        (principalScalarLocalAugmentation_quasiIso R S f a ha hfa)).complex.X n) := by
    infer_instance
  infer_instance

/-- **Second-stage augmentation exactness is earned from the canonical target model.**

For left-regular $a,f(a),g(f(a))$, the actual $E_g$-mapped augmentation
of the first $E_f$ local model is a quasi-isomorphism. Its comparison to
$E_g$ of the canonical $S/f(a)S$ model is the actual supplied isomorphism
over the full quotient isomorphism.

Source: derived here.
-/
theorem principalScalarSecondLocalAugmentation_quasiIso
    (a : R) (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a))
    (hgfa : IsLeftRegular (g (f a))) :
    HomologicalComplex.QuasiIso
      (localMappedAugmentation (principalScalarExtension.{uS, uT, max uR v} S T g)
        (localMappedResolution (principalScalarExtension.{uR, uS, max uT v} R S f)
          (projectiveResolution.{uR, max uR uS uT v} R a ha)
          (principalScalarLocalDegreewiseProjective R S f a ha)
          (principalScalarLocalAugmentation_quasiIso R S f a ha hfa))) := by
  let φ := principalScalarLocalModelHomToCanonical.{uR, uS, max uT v} R S f a ha hfa
  letI : IsIso φ.hom := principalScalarLocalModelHomToCanonical_isIso R S f a ha hfa
  exact localMappedAugmentation_quasiIso_of_comparison
    (principalScalarExtension.{uS, uT, max uR v} S T g) φ
      (principalScalarLocalAugmentation_quasiIso.{uS, uT, max uR v} S T g (f a) hfa hgfa)

/-- **Actual two-stage principal local Ext comparison.**

For left-regular $a,f(a),g(f(a))$, a right $T$-module $N$ and natural $n$,
the local Ext adjunction for $E_g\circ E_f$ equals the $E_g\dashv U_g$ comparison
on the actual first mapped model followed by the $E_f\dashv U_f$ comparison.
Both second-stage structural hypotheses are earned from the original principal models.

Source: derived here.
-/
theorem principalScalarLocalExtAddEquiv_comp
    (a : R) (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a))
    (hgfa : IsLeftRegular (g (f a))) (N : ModuleCat.{max uR uS uT v} Tᵐᵒᵖ) (n : ℕ)
    (e : Ext.{max uR uS uT v}
      ((principalScalarExtension.{uS, uT, max uR v} S T g).obj
        ((principalScalarExtension.{uR, uS, max uT v} R S f).obj
          (quotient.{uR, max uR uS uT v} R a))) N n) :
    let F₁ := principalScalarExtension.{uR, uS, max uT v} R S f
    let F₂ := principalScalarExtension.{uS, uT, max uR v} S T g
    let P := projectiveResolution.{uR, max uR uS uT v} R a ha
    let hP₁ := principalScalarLocalDegreewiseProjective.{uR, uS, max uT v} R S f a ha
    let hπ₁ := principalScalarLocalAugmentation_quasiIso.{uR, uS, max uT v} R S f a ha hfa
    let Q := localMappedResolution F₁ P hP₁ hπ₁
    let hP₂ := principalScalarSecondLocalDegreewiseProjective R S T f g a ha hfa
    let hπ₂ := principalScalarSecondLocalAugmentation_quasiIso R S T f g a ha hfa hgfa
    ((principalScalarExtensionRestrictionAdjunction.{uR, uS, max uT v} R S f).comp
      (principalScalarExtensionRestrictionAdjunction.{uS, uT, max uR v} S T g)).extAddEquivOfLocalMappedResolution
        P (localMappedResolution_comp_projective F₁ F₂ P hP₁ hπ₁ hP₂)
        (localMappedResolution_comp_quasiIso F₁ F₂ P hP₁ hπ₁ hπ₂) N n e =
      principalScalarLocalExtAddEquiv.{uR, uS, max uT v} R S f a ha hfa
        ((ModuleCat.restrictScalars g.op).obj N) n
          ((principalScalarExtensionRestrictionAdjunction.{uS, uT, max uR v} S T g).extAddEquivOfLocalMappedResolution
            Q hP₂ hπ₂ N n e) := by
  dsimp only
  exact Adjunction.extAddEquivOfLocalMappedResolution_comp
    (principalScalarExtensionRestrictionAdjunction.{uR, uS, max uT v} R S f)
    (principalScalarExtensionRestrictionAdjunction.{uS, uT, max uR v} S T g)
    (projectiveResolution.{uR, max uR uS uT v} R a ha)
    (principalScalarLocalDegreewiseProjective R S f a ha)
    (principalScalarLocalAugmentation_quasiIso R S f a ha hfa)
    (principalScalarSecondLocalDegreewiseProjective R S T f g a ha hfa)
    (principalScalarSecondLocalAugmentation_quasiIso R S T f g a ha hfa hgfa) N n e

/-- **Coefficient normalization of the two-stage local Ext comparison.**

Let $f:R\to S$, $g:S\to T$ and $a,f(a),g(f(a))$ be left regular.
For a right $T$-module $N$, let $\rho_N:U_{g\circ f}N\simeq U_fU_gN$
be the original restriction-composition isomorphism. In every natural degree,
the locally derived comparison for $(E_g\circ E_f)\dashv U_{g\circ f}$ is the iterated
comparison followed by the coefficient map $\rho_N^{-1}$. All models and
structural hypotheses are the two earned principal mapped models.

Source: derived here.
-/
theorem principalScalarLocalExtAddEquiv_comp_restriction
    (a : R) (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a))
    (hgfa : IsLeftRegular (g (f a))) (N : ModuleCat.{max uR uS uT v} Tᵐᵒᵖ) (n : ℕ)
    (e : Ext.{max uR uS uT v}
      ((principalScalarExtension.{uS, uT, max uR v} S T g).obj
        ((principalScalarExtension.{uR, uS, max uT v} R S f).obj
          (quotient.{uR, max uR uS uT v} R a))) N n) :
    let F₁ := principalScalarExtension.{uR, uS, max uT v} R S f
    let F₂ := principalScalarExtension.{uS, uT, max uR v} S T g
    let P := projectiveResolution.{uR, max uR uS uT v} R a ha
    let hP₁ := principalScalarLocalDegreewiseProjective.{uR, uS, max uT v} R S f a ha
    let hπ₁ := principalScalarLocalAugmentation_quasiIso.{uR, uS, max uT v} R S f a ha hfa
    let Q := localMappedResolution F₁ P hP₁ hπ₁
    let hP₂ := principalScalarSecondLocalDegreewiseProjective R S T f g a ha hfa
    let hπ₂ := principalScalarSecondLocalAugmentation_quasiIso R S T f g a ha hfa hgfa
    (principalScalarExtensionCompAdjunction.{uR, uS, uT, v} R S T f g).extAddEquivOfLocalMappedResolution
        P (localMappedResolution_comp_projective F₁ F₂ P hP₁ hπ₁ hP₂)
        (localMappedResolution_comp_quasiIso F₁ F₂ P hP₁ hπ₁ hπ₂) N n e =
      (principalScalarLocalExtAddEquiv.{uR, uS, max uT v} R S f a ha hfa
        ((ModuleCat.restrictScalars g.op).obj N) n
          ((principalScalarExtensionRestrictionAdjunction.{uS, uT, max uR v} S T g).extAddEquivOfLocalMappedResolution
            Q hP₂ hπ₂ N n e)).comp
              (Ext.mk₀ ((ModuleCat.restrictScalarsComp.{max uR uS uT v} f.op g.op).inv.app N))
                (add_zero n) := by
  dsimp only [principalScalarExtensionCompAdjunction]
  rw [Adjunction.extAddEquivOfLocalMappedResolution_ofNatIsoRight]
  rw [principalScalarLocalExtAddEquiv_comp R S T f g a ha hfa hgfa N n e]

end ModuleCat.RegularElement
