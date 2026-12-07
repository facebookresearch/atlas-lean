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

import MathlibExt.CategoryTheory.Tricategory.Duality.Co
import Batteries.Tactic.Lint

/-!
# Original right-pentagon packing coefficients

The fresh four-axis clients keep the full characteristic and bind the shared
coefficients to the original faces and remaining right path.
-/

namespace CategoryTheory.TriDual.Co
open Bicategory TricategoryStruct TricategoryData TricategoryCells
open scoped Pseudofunctor.StrongTrans
universe xJ12Fresh wJ12Fresh vJ12Fresh uJ12Fresh

example
    {T : Type uJ12Fresh} [TricategoryCells.{xJ12Fresh, wJ12Fresh, vJ12Fresh, uJ12Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let U := assoc₂ f g (h ≫ i) ▷ₜ j
    let V := assoc₂ f (g ≫ (h ≫ i)) j
    let W := f ◁ₜ assoc₂ g (h ≫ i) j
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    k5RightJoin12Iso' f g h i j =
      (α_ p U (V ≫ (W ≫ chi))) ≪≫
        whiskerLeftIso p
          (whiskerLeftIso U (α_ V W chi).symm ≪≫ (α_ U (V ≫ W) chi).symm) := by
  exact k5RightJoin12Iso'_eq f g h i j

example {T : Type uJ12Fresh} [TricategoryCells.{xJ12Fresh, wJ12Fresh, vJ12Fresh, uJ12Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let U := assoc₂ f g (h ≫ i) ▷ₜ j
    let V := assoc₂ f (g ≫ (h ≫ i)) j
    let W := f ◁ₜ assoc₂ g (h ≫ i) j
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    let First := whiskerRightIso (pentagonatorWhiskerRight f g h i j)
      (V ≫ (W ≫ chi))
    ∀ R : p ≫ ((U ≫ (V ≫ W)) ≫ chi) ≅ k5Tgt f g h i j,
      (First ≪⊗≫ R) = First ≪≫ k5RightJoin12Iso' f g h i j ≪≫ R := by
  intro p U V W chi First R
  rfl

example {T : Type uJ12Fresh} [TricategoryCells.{xJ12Fresh, wJ12Fresh, vJ12Fresh, uJ12Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let U := assoc₂ f g (h ≫ i) ▷ₜ j
    let V := assoc₂ f (g ≫ (h ≫ i)) j
    let W := f ◁ₜ assoc₂ g (h ≫ i) j
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    let First := whiskerRightIso (pentagonatorWhiskerRight f g h i j)
      (V ≫ (W ≫ chi))
    let Rest : p ≫ ((U ≫ (V ≫ W)) ≫ chi) ≅ k5Tgt f g h i j :=
      whiskerLeftIso p (whiskerRightIso (pentagonator f g (h ≫ i) j) chi) ≪⊗≫
      whiskerLeftIso (p ≫ assoc₂ (f ≫ g) (h ≫ i) j)
        (assocNatR f g (assoc₂ h i j)).symm ≪⊗≫
      whiskerRightIso (pentagonator (f ≫ g) h i j)
        (assoc₂ f g (h ≫ (i ≫ j))) ≪⊗≫ Iso.refl _
    First ≪⊗≫ Rest = First ≪≫ k5RightJoin12Iso' f g h i j ≪≫ Rest := by
  intro p U V W chi First Rest
  rfl

example {T : Type uJ12Fresh}
    [TricategoryCells.{xJ12Fresh, wJ12Fresh, vJ12Fresh, uJ12Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    (k5RightIso' f g h i j).hom = k5Right f g h i j := rfl

universe xCoef wCoef vCoef uCoef

-- The suffix is actual Iso data, not an assumed coherence equality.
example
    {T : Type uCoef} [TricategoryCells.{xCoef, wCoef, vCoef, uCoef} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let t1 := assoc₂ f g ((h ≫ i) ≫ j)
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    let Second := whiskerLeftIso p
      (whiskerRightIso (pentagonator f g (h ≫ i) j) chi)
    ∀ R : (p ≫ t0) ≫ (t1 ≫ chi) ≅ k5Tgt f g h i j,
      (Second ≪⊗≫ R) = Second ≪≫ k5RightJoin23Iso' f g h i j ≪≫ R := by
  intro p t0 t1 chi Second R
  rfl

universe xJ23Fresh wJ23Fresh vJ23Fresh uJ23Fresh

example {T : Type uJ23Fresh}
    [TricategoryCells.{xJ23Fresh, wJ23Fresh, vJ23Fresh, uJ23Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let t1 := assoc₂ f g ((h ≫ i) ≫ j)
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    k5RightJoin23Iso' f g h i j =
      whiskerLeftIso p (α_ t0 t1 chi) ≪≫ (α_ p t0 (t1 ≫ chi)).symm := by
  exact k5RightJoin23Iso'_eq f g h i j

example {T : Type uJ23Fresh}
    [TricategoryCells.{xJ23Fresh, wJ23Fresh, vJ23Fresh, uJ23Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let t1 := assoc₂ f g ((h ≫ i) ≫ j)
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    let Second := whiskerLeftIso p
      (whiskerRightIso (pentagonator f g (h ≫ i) j) chi)
    let Rest : (p ≫ t0) ≫ (t1 ≫ chi) ≅ k5Tgt f g h i j :=
      whiskerLeftIso (p ≫ t0) (assocNatR f g (assoc₂ h i j)).symm ≪⊗≫
      whiskerRightIso (pentagonator (f ≫ g) h i j)
        (assoc₂ f g (h ≫ (i ≫ j))) ≪⊗≫ Iso.refl _
    Second ≪⊗≫ Rest = Second ≪≫ k5RightJoin23Iso' f g h i j ≪≫ Rest := by
  intro p t0 t1 chi Second Rest
  rfl

example {T : Type uJ23Fresh}
    [TricategoryCells.{xJ23Fresh, wJ23Fresh, vJ23Fresh, uJ23Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    (k5RightIso' f g h i j).hom = k5Right f g h i j := rfl

universe xMirror wMirror vMirror uMirror

-- Preserve the complete original constructor, including the outside padding.
example {T : Type uMirror}
    [TricategoryCells.{xMirror, wMirror, vMirror, uMirror} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let t1 := assoc₂ f g ((h ≫ i) ≫ j)
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    let V := assoc₂ f (g ≫ (h ≫ i)) j
    let W := f ◁ₜ assoc₂ g (h ≫ i) j
    let First := whiskerRightIso (pentagonatorWhiskerRight f g h i j)
      (V ≫ (W ≫ chi))
    let Second := whiskerLeftIso p
      (whiskerRightIso (pentagonator f g (h ≫ i) j) chi)
    let Rest : (p ≫ t0) ≫ (t1 ≫ chi) ≅ k5Tgt f g h i j :=
      whiskerLeftIso (p ≫ t0) (assocNatR f g (assoc₂ h i j)).symm ≪⊗≫
      whiskerRightIso (pentagonator (f ≫ g) h i j)
        (assoc₂ f g (h ≫ (i ≫ j))) ≪⊗≫ Iso.refl _
    k5RightIso' (B := T) f g h i j =
      Iso.refl _ ≪⊗≫ (First ≪⊗≫ (Second ≪⊗≫ Rest)) := by
  intro p t0 t1 chi V W First Second Rest
  rfl

-- Inversion reverses the two factors; it does not commute the cap factors.
example {T : Type uMirror}
    [TricategoryCells.{xMirror, wMirror, vMirror, uMirror} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let t1 := assoc₂ f g ((h ≫ i) ≫ j)
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    (k5RightJoin23Iso' f g h i j).inv =
      (α_ p t0 (t1 ≫ chi)).hom ≫ p ◁ (α_ t0 t1 chi).inv := by
  intro p t0 t1 chi
  have characteristic := k5RightJoin23Iso'_eq f g h i j
  exact (congrArg Iso.inv characteristic).trans (by rfl)

universe x34Fresh w34Fresh v34Fresh u34Fresh

example {T : Type u34Fresh}
    [TricategoryCells.{x34Fresh, w34Fresh, v34Fresh, u34Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let m := (f ≫ g) ◁ₜ assoc₂ h i j
    let s := assoc₂ f g (h ≫ (i ≫ j))
    k5RightJoin34Iso' f g h i j =
      (α_ (p ≫ t0) m s).symm ≪≫ whiskerRightIso (α_ p t0 m) s := by
  exact k5RightJoin34Iso'_eq f g h i j

example {T : Type u34Fresh}
    [TricategoryCells.{x34Fresh, w34Fresh, v34Fresh, u34Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let s := assoc₂ f g (h ≫ (i ≫ j))
    let Third := whiskerLeftIso (p ≫ t0)
      (assocNatR f g (assoc₂ h i j)).symm
    let Last := whiskerRightIso (pentagonator (f ≫ g) h i j) s
    let Rest := Last ≪⊗≫ Iso.refl (k5Tgt f g h i j)
    Third ≪⊗≫ Rest = Third ≪≫ k5RightJoin34Iso' f g h i j ≪≫ Rest := by
  intro p t0 s Third Last Rest
  rfl

example {T : Type u34Fresh}
    [TricategoryCells.{x34Fresh, w34Fresh, v34Fresh, u34Fresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let m := (f ≫ g) ◁ₜ assoc₂ h i j
    let s := assoc₂ f g (h ≫ (i ≫ j))
    (k5RightJoin34Iso' f g h i j).inv =
      (α_ p t0 m).inv ▷ s ≫ (α_ (p ≫ t0) m s).hom := by
  intro p t0 m s
  exact (congrArg Iso.inv (k5RightJoin34Iso'_eq f g h i j)).trans (by rfl)

universe xBoundaryFresh wBoundaryFresh vBoundaryFresh uBoundaryFresh

example {T : Type uBoundaryFresh}
    [TricategoryCells.{xBoundaryFresh, wBoundaryFresh, vBoundaryFresh, uBoundaryFresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let q0 := (assoc₂ f g h ▷ₜ i) ▷ₜ j
    let q1 := assoc₂ f (g ≫ h) i ▷ₜ j
    let q2 := (f ◁ₜ assoc₂ g h i) ▷ₜ j
    let sigma := assoc₂ f (g ≫ (h ≫ i)) j ≫
      (f ◁ₜ assoc₂ g (h ≫ i) j) ≫ (f ◁ₜ (g ◁ₜ assoc₂ h i j))
    k5RightEntryIso' f g h i j =
      whiskerLeftIso q0 (α_ q1 q2 sigma).symm ≪≫
        (α_ q0 (q1 ≫ q2) sigma).symm := k5RightEntryIso'_eq f g h i j

example {T : Type uBoundaryFresh}
    [TricategoryCells.{xBoundaryFresh, wBoundaryFresh, vBoundaryFresh, uBoundaryFresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let z0 := assoc₂ ((f ≫ g) ≫ h) i j
    let z1 := assoc₂ (f ≫ g) h (i ≫ j)
    let s := assoc₂ f g (h ≫ (i ≫ j))
    k5RightTerminalIso' f g h i j = α_ z0 z1 s :=
  k5RightTerminalIso'_eq f g h i j

example {T : Type uBoundaryFresh}
    [TricategoryCells.{xBoundaryFresh, wBoundaryFresh, vBoundaryFresh, uBoundaryFresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let s := assoc₂ f g (h ≫ (i ≫ j))
    let Last := whiskerRightIso (pentagonator (f ≫ g) h i j) s
    Last ≪⊗≫ Iso.refl (k5Tgt f g h i j) =
      Last ≪≫ k5RightTerminalIso' f g h i j ≪≫ Iso.refl (k5Tgt f g h i j) := by
  intro s Last
  rfl

example {T : Type uBoundaryFresh}
    [TricategoryCells.{xBoundaryFresh, wBoundaryFresh, vBoundaryFresh, uBoundaryFresh} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let q := assoc₂ (f ≫ g) (h ≫ i) j
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    let sigma := assoc₂ f (g ≫ (h ≫ i)) j ≫
      (f ◁ₜ assoc₂ g (h ≫ i) j) ≫ chi
    let s := assoc₂ f g (h ≫ (i ≫ j))
    let First := whiskerRightIso (pentagonatorWhiskerRight f g h i j) sigma
    let Second := whiskerLeftIso p (whiskerRightIso (pentagonator f g (h ≫ i) j) chi)
    let Third := whiskerLeftIso (p ≫ q) (assocNatR f g (assoc₂ h i j)).symm
    let Last := whiskerRightIso (pentagonator (f ≫ g) h i j) s
    k5RightIso' (B := T) f g h i j =
      Iso.refl (k5Src f g h i j) ≪≫ k5RightEntryIso' f g h i j ≪≫
        First ≪≫ k5RightJoin12Iso' f g h i j ≪≫
        Second ≪≫ k5RightJoin23Iso' f g h i j ≪≫
        Third ≪≫ k5RightJoin34Iso' f g h i j ≪≫
        Last ≪≫ k5RightTerminalIso' f g h i j ≪≫ Iso.refl (k5Tgt f g h i j) := by
  intro p q chi sigma s First Second Third Last
  rfl

#print axioms k5RightEntryIso'
#print axioms k5RightEntryIso'_eq
#print axioms k5RightTerminalIso'
#print axioms k5RightTerminalIso'_eq

-- Audit imported public interfaces; no claim about unavailable opaque bodies.
run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[``k5RightEntryIso', ``k5RightEntryIso'_eq,
    ``k5RightTerminalIso', ``k5RightTerminalIso'_eq]
  if targets.size != 4 || targets.toList.eraseDups.length != 4 then
    throwError "right boundary guard requires four distinct public declarations"
  let env ← Lean.getEnv
  for name in targets do
    let info ← Lean.getConstInfo name
    if Lean.isPrivateName name || info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "invalid right boundary public interface {name}"
    if env.isAutoDecl name || env.isProjectionFn name ||
        Lean.Linter.isDeprecated env name ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
      throwError "right boundary interface skips unusedArguments {name}"
    for axiomName in (← Lean.collectAxioms name) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected recursive right boundary axiom {axiomName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if linters.size != 1 then throwError "right boundary linter selection not singular"
  for linter in linters do
    if linter.name != `unusedArguments then
      throwError "wrong selected right boundary linter"
  let results ← Batteries.Tactic.Lint.lintCore targets linters
  if results.size != 1 then throwError "right boundary returned lint result not singular"
  for (linter, findings) in results do
    if linter.name != `unusedArguments then
      throwError "wrong returned right boundary linter"
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"Right boundaries: four public types/Std3/no-skip/lint"

end CategoryTheory.TriDual.Co
