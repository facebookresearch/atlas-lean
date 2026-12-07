/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerEndpointConjugation
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerEndpointTransport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerSourceTransport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerIdentitySides

/-! # Ordinary clients of whole interchanger endpoint and identity comparisons -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

universe uA vA wA uB vB wB uC vC wC uD vD wD

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

section WholeTransport
variable {F₀ F₁ F₂ G₀ G₁ G₂ H₀ H₁ : A ⥤ᵖ B}
  (hF₀ : F₀ = F₁) (hG₀ : G₀ = G₁) (hF₁ : F₁ = F₂) (hG₁ : G₁ = G₂)

example (η : F₂ ⟶ G₂) :
    StrongTrans.transportEndpoints hF₀ hG₀
        (StrongTrans.transportEndpoints hF₁ hG₁ η) =
      StrongTrans.transportEndpoints (hF₀.trans hF₁) (hG₀.trans hG₁) η :=
  StrongTrans.transportEndpoints_trans hF₀ hG₀ hF₁ hG₁ η

example (η : F₁ ⟶ G₁) (Q : B ⥤ᵖ C) :
    HEq (pfWhiskerRight (StrongTrans.transportEndpoints hF₀ hG₀ η) Q)
      (pfWhiskerRight η Q) :=
  StrongTrans.transportRight_heq hF₀ hG₀ η Q

example (η : F₁ ⟶ G₁) (Q : B ⥤ᵖ C) :
    pfWhiskerRight (StrongTrans.transportEndpoints hF₀ hG₀ η) Q ≅
      StrongTrans.transportEndpoints (congrArg (fun F => F.comp Q) hF₀)
        (congrArg (fun G => G.comp Q) hG₀) (pfWhiskerRight η Q) :=
  StrongTrans.transportRight hF₀ hG₀ η Q

example (hH : H₀ = H₁) (η : F₁ ⟶ G₁) (θ : G₁ ⟶ H₁) :
    StrongTrans.vcomp (StrongTrans.transportEndpoints hF₀ hG₀ η)
        (StrongTrans.transportEndpoints hG₀ hH θ) =
      StrongTrans.transportEndpoints hF₀ hH (StrongTrans.vcomp η θ) :=
  StrongTrans.transportEndpoints_comp hF₀ hG₀ hH η θ

example (h : F₁ = G₁) :
    StrongTrans.transportEndpoints hF₀ hG₀ (equalityStrong h) ≅
      equalityStrong (hF₀.trans (h.trans hG₀.symm)) :=
  StrongTrans.transportEquality hF₀ hG₀ h

example (e : Bicategory.Equivalence F₁ G₁) :
    (Bicategory.Equivalence.rebase hF₀ hG₀ e).hom =
      StrongTrans.transportEndpoints hF₀ hG₀ e.hom :=
  StrongTrans.rebase_hom_eq_transport hF₀ hG₀ e

end WholeTransport

section Whiskering
variable {F G : A ⥤ᵖ B} (η : F ⟶ G) (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D)

example : pfWhiskerRight (pfWhiskerRight η L) Q ≅
    StrongTrans.transportEndpoints (comp_assoc F L Q) (comp_assoc G L Q)
      (pfWhiskerRight η (L.comp Q)) :=
  StrongTrans.rightComposite η L Q

example {L' : B ⥤ᵖ C} (hL : L = L') :
    HEq (pfWhiskerRight η L) (pfWhiskerRight η L') :=
  StrongTrans.changeRight_heq η hL

example {L' : B ⥤ᵖ C} (hL : L = L') :
    pfWhiskerRight η L ≅
      StrongTrans.transportEndpoints (congrArg (fun H => F.comp H) hL)
        (congrArg (fun H => G.comp H) hL) (pfWhiskerRight η L') :=
  StrongTrans.changeRight η hL

example (h : F = G) : pfWhiskerRight (equalityStrong h) L ≅
    equalityStrong (congrArg (fun F => F.comp L) h) :=
  StrongTrans.equalityRight h L

example {R₀ R₁ S₀ S₁ : B ⥤ᵖ C} (hR : R₀ = R₁) (hS : S₀ = S₁)
    (θ : R₁ ⟶ S₁) (K : A ⥤ᵖ B) :
    pfWhiskerLeft K (StrongTrans.transportEndpoints hR hS θ) ≅
      StrongTrans.transportEndpoints (congrArg (fun F => K.comp F) hR)
        (congrArg (fun G => K.comp G) hS) (pfWhiskerLeft K θ) :=
  StrongTrans.transportLeft hR hS θ K

example {R S : B ⥤ᵖ C} (θ : R ⟶ S) {K K' : A ⥤ᵖ B} (hK : K = K') :
    pfWhiskerLeft K θ ≅
      StrongTrans.transportEndpoints (congrArg (fun H => H.comp R) hK)
        (congrArg (fun H => H.comp S) hK) (pfWhiskerLeft K' θ) :=
  StrongTrans.changeLeft θ hK

example {R S : B ⥤ᵖ C} (θ : R ⟶ S) (K : A ⥤ᵖ B) :
    pfWhiskerRight (pfWhiskerLeft K θ) Q ≅
      StrongTrans.transportEndpoints (comp_assoc K R Q) (comp_assoc K S Q)
        (pfWhiskerLeft K (pfWhiskerRight θ Q)) :=
  StrongTrans.mixed θ K Q

example {R S : B ⥤ᵖ C} (h : R = S) (K : A ⥤ᵖ B) :
    pfWhiskerLeft K (equalityStrong h) ≅
      equalityStrong (congrArg (fun F => K.comp F) h) :=
  StrongTrans.equalityLeft h K

example {R S : B ⥤ᵖ C} (K : A ⥤ᵖ B) {θ θ' : R ⟶ S} (Γ : θ ⟶ θ') :
    (StrongTrans.leftWhiskeringFunctor K R S).map Γ = pfWhiskerLeftMod K Γ := rfl

end Whiskering

section EndpointComparison
variable {F G : A ⥤ᵖ B} {R S : B ⥤ᵖ C} (η : F ⟶ G)
  {θ θ' : R ⟶ S} (ν : θ ≅ θ')

example : InterchangerEndpointComparison.Data F G R S :=
  InterchangerEndpointComparison.ofIso η ν

example (d : InterchangerEndpointComparison.Data F G R S) :
    whiskerLeftIso (pfWhiskerRight d.source R)
        (InterchangerEndpointComparison.secondImage d) ≪≫
      interchanger d.source d.second =
    interchanger d.source d.first ≪≫
      whiskerRightIso (InterchangerEndpointComparison.firstImage d)
        (pfWhiskerRight d.source S) :=
  (InterchangerEndpointComparison.realize d).square

example (d : InterchangerEndpointComparison.Data F G R S) :
    InterchangerEndpointComparison.Statement d :=
  (InterchangerEndpointComparison.realize d).square

example : InterchangerEndpointComparison.Realization
    (InterchangerEndpointConjugation.data η ν) :=
  InterchangerEndpointComparison.realize (InterchangerEndpointConjugation.data η ν)

example : (InterchangerEndpointConjugation.source η ν).symm ≪≫
    interchanger η θ ≪≫ InterchangerEndpointConjugation.target η ν =
      interchanger η θ' :=
  InterchangerEndpointConjugation.whole η ν

example : InterchangerEndpointConjugation.square η ν = interchanger η θ' :=
  InterchangerEndpointConjugation.whole η ν

end EndpointComparison

section EndpointRetyping
variable {F G : A ⥤ᵖ B} {R₀ R₁ S₀ S₁ : B ⥤ᵖ C}
  (hR : R₀ = R₁) (hS : S₀ = S₁) (η : F ⟶ G) (θ : R₁ ⟶ S₁)

example (e : hcomp η θ ≅ hcomp' η θ) :
    HEq (InterchangerEndpointTransport.transport hR hS η θ e) e :=
  InterchangerEndpointTransport.transport_heq hR hS η θ e

example : InterchangerEndpointTransport.transport hR hS η θ (interchanger η θ) =
    interchanger η (StrongTrans.transportEndpoints hR hS θ) :=
  InterchangerEndpointTransport.transport_interchanger hR hS η θ

example {R S : B ⥤ᵖ C} {θ₀ θ₁ : R ⟶ S} (h : θ₀ = θ₁) :
    InterchangerEndpointTransport.changeEndpoint h η (interchanger η θ₁) =
      interchanger η θ₀ :=
  InterchangerEndpointTransport.changeEndpoint_interchanger h η

end EndpointRetyping

section SourceRetyping
variable {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} {R S : B ⥤ᵖ C}
  (hF : F₀ = F₁) (hG : G₀ = G₁) (η : F₁ ⟶ G₁) (θ : R ⟶ S)

example (e : hcomp η θ ≅ hcomp' η θ) :
    HEq (InterchangerSourceTransport.transport hF hG η θ e) e :=
  InterchangerSourceTransport.transport_heq hF hG η θ e

example : InterchangerSourceTransport.transport hF hG η θ (interchanger η θ) =
    interchanger (StrongTrans.transportEndpoints hF hG η) θ :=
  InterchangerSourceTransport.transport_interchanger hF hG η θ

example {F G : A ⥤ᵖ B} {η₀ η₁ : F ⟶ G} (h : η₀ = η₁) :
    InterchangerSourceTransport.changeSource h θ (interchanger η₁ θ) =
      interchanger η₀ θ :=
  InterchangerSourceTransport.changeSource_interchanger h θ

end SourceRetyping

section IdentitySides
variable {H K : A ⥤ᵖ B} {R₀ R₁ : B ⥤ᵖ C}
  (τ : H ⟶ K) (α : R₀ ⟶ R₁) (X Y : A ⥤ᵖ C)
  (hH₀ : X = H.comp R₀) (hH₁ : Y = H.comp R₁)
  (hK₀ : X = K.comp R₀) (hK₁ : Y = K.comp R₁)

example (i₀ : interchangerFirstSide τ X hH₀ hK₀ ≅ 𝟙 X)
    (i₁ : interchangerSecondSide τ Y hH₁ hK₁ ≅ 𝟙 Y) :
    interchangerFirstWord α X Y hH₀ hH₁ ≅ interchangerSecondWord α X Y hK₀ hK₁ :=
  interchangerIdentitySides τ α X Y hH₀ hH₁ hK₀ hK₁ i₀ i₁

end IdentitySides

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_comp
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.rightComposite
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.mixed
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.rebase_hom_eq_transport
#print axioms CategoryTheory.Pseudofunctor.InterchangerEndpointComparison.realize
#print axioms CategoryTheory.Pseudofunctor.InterchangerEndpointConjugation.whole
#print axioms CategoryTheory.Pseudofunctor.InterchangerEndpointTransport.transport_interchanger
#print axioms CategoryTheory.Pseudofunctor.InterchangerSourceTransport.transport_interchanger
#print axioms CategoryTheory.Pseudofunctor.interchangerIdentitySides
