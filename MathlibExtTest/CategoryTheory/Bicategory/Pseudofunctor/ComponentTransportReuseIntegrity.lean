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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransportIso
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransportIso
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransport
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ComponentTransportPasting
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransportCoherence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEndpointTransport
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEndpointNaturality
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEndpointNaturality
public import
 MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEqualityComponentReadbacks.Naturality
import all
 MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEqualityComponentReadbacks.Naturality
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEqualityComponentReadbacks
import Batteries.Tactic.Lint

/-!
# Clients of the retained component and endpoint operations

The actual definitions and proofs use standard axioms. Clients retain the
supplied component Isos and entire naturality squares at independent
bicategory universe levels.
-/

public section

run_cmd Lean.Elab.Command.liftCoreM do
  let rows : Array Lean.Name := #[
    `CategoryTheory.Pseudofunctor.StrongTrans.componentTransportNaturality,
    `CategoryTheory.Pseudofunctor.StrongTrans.componentTransport_twoCell,
    `CategoryTheory.Pseudofunctor.StrongTrans.componentTransport_identity,
    `CategoryTheory.Pseudofunctor.StrongTrans.componentTransport_composition,
    `CategoryTheory.Pseudofunctor.StrongTrans.componentTransport,
    `CategoryTheory.Pseudofunctor.StrongTrans.componentTransportIso,
    `CategoryTheory.Pseudofunctor.StrongTrans.componentTransportIso_hom_app,
    `CategoryTheory.Pseudofunctor.StrongTrans.componentTransportIso_inv_app,
    `CategoryTheory.Bicategory.horizontalNaturalityPaste,
    `CategoryTheory.Bicategory.horizontalNaturalityPaste_componentTransport,
    `CategoryTheory.Pseudofunctor.StrongTrans.leftWhiskeringFunctor,
    `CategoryTheory.Pseudofunctor.StrongTrans.equalityComponent,
    `CategoryTheory.Pseudofunctor.StrongTrans.equalityComponentIso,
    `CategoryTheory.Pseudofunctor.StrongTrans.equalityComponent_naturality_hom,
    `CategoryTheory.Pseudofunctor.StrongTrans.equalityComponent_naturality_heq,
    `CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_naturality_heq]
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  for name in rows do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry || info.isUnsafe || info.isPartial then
      throwError "invalid type/kind {name}"
    match info with
    | .thmInfo value =>
        if value.value.hasSorry then throwError "invalid proof {name}"
    | .defnInfo value =>
        if value.value.hasSorry then throwError "invalid definition {name}"
    | _ => throwError "body unavailable {name}"
    for ax in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "nonstandard axiom {name}: {ax}"
    let results ← Batteries.Tactic.Lint.lintCore #[name] checks
    for (_, findings) in results do
      if !findings.isEmpty then throwError "unused arguments {name}"
    Lean.logInfo m!"{name}: actual body/type/kind, safe, standard axioms, unused0"

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

example {F G : A ⥤ᵖ B} (eta : F ⟶ G)
    (c : ∀ a, F.obj a ⟶ G.obj a) (k : ∀ a, c a ≅ eta.app a) (a : A) :
    (componentTransportIso eta c k).hom.as.app a = (k a).hom :=
  componentTransportIso_hom_app eta c k a

example {F G : A ⥤ᵖ B} (eta : F ⟶ G)
    (c : ∀ a, F.obj a ⟶ G.obj a) (k : ∀ a, eta.app a ≅ c a) (a : A) :
    ((componentTransportIso eta c (fun a => (k a).symm)).symm).hom.as.app a =
      (k a).hom := rfl

example {F G : A ⥤ᵖ B} (eta : F ⟶ G)
    (c : ∀ a, F.obj a ⟶ G.obj a) (h : ∀ a, eta.app a = c a)
    {a b : A} (f : a ⟶ b) :
    HEq (eta.naturality f) ((equalityComponent eta c h).naturality f) :=
  equalityComponent_naturality_heq eta c h f

example (K : A ⥤ᵖ B) {F G : B ⥤ᵖ C} {eta theta : F ⟶ G}
    (m : eta ⟶ theta) :
    (leftWhiskeringFunctor K F G).map m = pfWhiskerLeftMod K m := rfl

example {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    (eta : StrongTrans F₁ G₁) {a b : A} (f : a ⟶ b) :
    HEq (eta.naturality f) ((transportEndpoints hF hG eta).naturality f) :=
  (transportEndpoints_naturality_heq hF hG eta f).symm

end CategoryTheory.Pseudofunctor.StrongTrans
