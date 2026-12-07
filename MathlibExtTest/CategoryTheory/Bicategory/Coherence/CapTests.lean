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

import MathlibExt.CategoryTheory.Bicategory.Coherence.Cap
import Batteries.Tactic.Lint

/-!
# Public neutral cap coherence contracts

Six complete cap/factor/loop/envelope clients need only the bicategory
coherence owner. Distinct vertices, arbitrary noninvertible comparison
cells and the original whole caps are retained without a Bicat import.
-/

namespace CategoryTheory.Bicategory

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

example
    {C : Type u} [Bicategory.{w, v} C] {x y : C}
    (r0 : x ⟶ x) (r1 : y ⟶ y) (K0 : r0 ≅ 𝟙 x) (K1 : r1 ≅ 𝟙 y)
    {h h' : x ⟶ y} (chi : h ⟶ h') :
    let j0 : x ⟶ x := 𝟙 x
    let j1 : y ⟶ y := 𝟙 y
    let beta : (q : x ⟶ y) → (q ≫ j1) ⟶ (j0 ≫ q) :=
      fun q => (ρ_ q).hom ≫ (λ_ q).inv
    let nu : (q : x ⟶ y) → (q ≫ r1) ⟶ (r0 ≫ q) :=
      fun q => q ◁ K1.hom ≫ beta q ≫ K0.inv ▷ q
    nu h ≫ (r0 ◁ chi) = (chi ▷ r1) ≫ nu h' :=
  muCapSquare_naturality r0 r1 K0 K1 chi

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

example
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
    B23 = (h ◁ CL1.hom) ≫ BJ ≫ (CL0.inv ▷ h) :=
  muCanonical_innerFactor h l0 l1 KL0 KL1

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

example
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
    Xi = (h ◁ C1.hom) ≫ XiJ ≫ (C0.inv ▷ h) :=
  muCanonical_outerFactor h r0 l0 r1 l1 KR0 KR1 KL0 KL1

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

example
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
    Xi ≫ (M0 ▷ h) = (h ◁ M1) ≫ beta :=
  muCanonical_loopPaste h r0 l0 r1 l1 KR0 KR1 KL0 KL1

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

example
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
      (h0 ◁ M1.hom) ≫ (ρ_ h0).hom ≫ (chi1 ≫ chi2 ≫ chi3) ≫ (λ_ h3).inv :=
  piThreeSquare_capEnvelope r0 l0 r1 l1 KR0 KR1 KL0 KL1 h0 h1 h2 h3 chi1 chi2 chi3

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

example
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
      (h0 ◁ L1.hom) ≫ (ρ_ h0).hom ≫ (chi1 ≫ chi2) ≫ (λ_ h2).inv :=
  piTwoSquare_unitEnvelope h0 h1 h2 chi1 chi2

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

universe wCap vCap uCap

-- Full arbitrary-cap contract at fresh levels; no IsIso cap is assumed.
example {B : Type uCap} [Bicategory.{wCap, vCap} B] {x : B}
    (p q r : x ⟶ x) (cp : p ⟶ 𝟙 x) (cq : q ⟶ 𝟙 x) (cr : r ⟶ 𝟙 x) :
    (α_ p q r).hom ≫ (cp ▷ (q ≫ r)) ≫ (λ_ (q ≫ r)).hom ≫
      (cq ▷ r) ≫ (λ_ r).hom ≫ cr =
      (((cp ▷ q) ≫ (λ_ q).hom ≫ cq) ▷ r) ≫ (λ_ r).hom ≫ cr :=
  cap_associator_hom p q r cp cq cr

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.cap_associator_hom

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[
    ``CategoryTheory.Bicategory.cap_associator_hom,
    ``CategoryTheory.Bicategory.muCapSquare_naturality,
    ``CategoryTheory.Bicategory.muCanonical_innerFactor,
    ``CategoryTheory.Bicategory.muCanonical_outerFactor,
    ``CategoryTheory.Bicategory.muCanonical_loopPaste,
    ``CategoryTheory.Bicategory.piThreeSquare_capEnvelope,
    ``CategoryTheory.Bicategory.piTwoSquare_unitEnvelope]
  if declarations.size != 7 || declarations.toList.eraseDups.length != 7 then
    throwError "neutral cap public boundary audit requires 7 distinct interfaces"
  let env ← Lean.getEnv
  for declarationName in declarations do
    let info ← Lean.getConstInfo declarationName
    if Lean.isPrivateName declarationName || info.isUnsafe || info.isPartial ||
        info.type.hasSorry then
      throwError "unsafe, partial, private or sorry-typed public point interface"
    if env.isAutoDecl declarationName || env.isProjectionFn declarationName ||
        Lean.Linter.isDeprecated env declarationName then
      throwError "unusedArguments would skip a public point interface"
    if !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments declarationName) then
      throwError "public point interface has unusedArguments suppression"
    for axiomName in (← Lean.collectAxioms declarationName) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected public point axiom {axiomName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if linters.size != 1 then
    throwError "point/support linter scope is not singular"
  for linter in linters do
    if linter.name != `unusedArguments then
      throwError "point/support selected an incorrect linter"
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  if results.size != 1 then
    throwError "point/support linter result is not singular"
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"neutral cap public boundary: 7 interfaces checked"
