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

import MathlibExt.CategoryTheory.Tricategory.Coherence.CapUnitor
import MathlibExt.CategoryTheory.Tricategory.Coherence.InversePentagon
import Batteries.Tactic.Lint

/-!
# Public consumers for native cap and pentagon pastings

Both cap terminals use arbitrary actual two-cells. The corner is tested with
four general composable one-cells and a periodic specialization. Every
comparison retains the chosen native constraints; no full biadjoint identity
is asserted.
-/

namespace CategoryTheory.TricategoryCells

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x w v u

variable {T : Type u} [instT : TricategoryCells.{x, w, v, u} T]

section Terminals
variable {A X : T}

-- An arbitrary actual cap gives the whole native terminal word, not just existence.
example (u : A ⟶ X) (v : X ⟶ A) (c : (u ≫ v) ⟶ 𝟙 A) :
    (((c ▷ₜ u) ▷ₜ v) ≫ (TricategoryData.lUnit₂ u ▷ₜ v)) ≫ c ≅
      ((TricategoryData.assoc₂ (u ≫ v) u v ≫ (c ▷ₜ (u ≫ v))) ≫
        (𝟙 A ◁ₜ c)) ≫ TricategoryData.lUnit₂ (𝟙 A) :=
  leftCapUnitorTerminalIso u v c

-- A preceding actual two-cell can consume the terminal without any cap triangle.
example (u : A ⟶ X) (v : X ⟶ A) (c : (u ≫ v) ⟶ 𝟙 A)
    {K : A ⟶ A} (p : K ⟶ ((u ≫ v) ≫ u) ≫ v) :
    p ≫ ((((c ▷ₜ u) ▷ₜ v) ≫ (TricategoryData.lUnit₂ u ▷ₜ v)) ≫ c) ≅
      p ≫ (((TricategoryData.assoc₂ (u ≫ v) u v ≫ (c ▷ₜ (u ≫ v))) ≫
        (𝟙 A ◁ₜ c)) ≫ TricategoryData.lUnit₂ (𝟙 A)) :=
  Bicategory.whiskerLeftIso (B := A ⟶ A) p (leftCapUnitorTerminalIso u v c)


noncomputable section

-- The complete right terminal is available for an arbitrary actual cap.
example (u : A ⟶ X) (v : X ⟶ A) (c : (v ≫ u) ⟶ 𝟙 X) :
    ((v ◁ₜ (u ◁ₜ c)) ≫ (v ◁ₜ TricategoryData.rUnit₂ u)) ≫ c ≅
      (((TricategoryData.assocEquiv v u (v ≫ u)).inv ≫
        ((v ≫ u) ◁ₜ c)) ≫ (c ▷ₜ 𝟙 X)) ≫ TricategoryData.rUnit₂ (𝟙 X) :=
  rightCapUnitorTerminalIso u v c

-- A preceding actual two-cell consumes the same native comparison without a triangle.
example (u : A ⟶ X) (v : X ⟶ A) (c : (v ≫ u) ⟶ 𝟙 X)
    {K : X ⟶ X} (p : K ⟶ v ≫ (u ≫ (v ≫ u))) :
    p ≫ (((v ◁ₜ (u ◁ₜ c)) ≫ (v ◁ₜ TricategoryData.rUnit₂ u)) ≫ c) ≅
      p ≫ ((((TricategoryData.assocEquiv v u (v ≫ u)).inv ≫
        ((v ≫ u) ◁ₜ c)) ≫ (c ▷ₜ 𝟙 X)) ≫ TricategoryData.rUnit₂ (𝟙 X)) :=
  Bicategory.whiskerLeftIso (B := X ⟶ X) p (rightCapUnitorTerminalIso u v c)

end


end Terminals

section Corner
variable {a b c d e : T}

noncomputable section

-- All five objects and four composable one-cells are independent.
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (((TricategoryData.assocEquiv f (g ≫ h) i).inv ≫
        ((TricategoryData.assocEquiv f g h).inv ▷ₜ i)) ≫
      TricategoryData.assoc₂ (f ≫ g) h i) ≅
    (f ◁ₜ TricategoryData.assoc₂ g h i) ≫
      (TricategoryData.assocEquiv f g (h ≫ i)).inv :=
  inversePentagonCornerIso f g h i

-- The public hom pins the general mapped/composite native mate.
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    let P : a ⟶ c := f ≫ g
    let R : (a ⟶ d) ⥤ᵖ (a ⟶ e) := TricategoryStruct.postComp a i
    let E1 : ((P ≫ h) ≫ i) ≌ ((f ≫ (g ≫ h)) ≫ i) :=
      R.mapEquivalenceViaAdjunction (TricategoryData.assocEquiv f g h)
    let E2 : ((f ≫ (g ≫ h)) ≫ i) ≌ (f ≫ ((g ≫ h) ≫ i)) :=
      TricategoryData.assocEquiv f (g ≫ h) i
    let E12 : ((P ≫ h) ≫ i) ≌ (f ≫ ((g ≫ h) ≫ i)) :=
      E1.transViaAdjunction E2
    let E5 : (P ≫ (h ≫ i)) ≌ (f ≫ (g ≫ (h ≫ i))) :=
      TricategoryData.assocEquiv f g (h ≫ i)
    let a1 : ((P ≫ h) ≫ i) ⟶ ((f ≫ (g ≫ h)) ≫ i) :=
      TricategoryData.assoc₂ f g h ▷ₜ i
    let a2 : ((f ≫ (g ≫ h)) ≫ i) ⟶ (f ≫ ((g ≫ h) ≫ i)) :=
      TricategoryData.assoc₂ f (g ≫ h) i
    let a3 : (f ≫ ((g ≫ h) ≫ i)) ⟶ (f ≫ (g ≫ (h ≫ i))) :=
      f ◁ₜ TricategoryData.assoc₂ g h i
    let a4 : ((P ≫ h) ≫ i) ⟶ (P ≫ (h ≫ i)) :=
      TricategoryData.assoc₂ P h i
    let theta : E12.hom ≫ a3 ≅ a4 ≫ E5.hom :=
      Bicategory.associator (B := a ⟶ e) a1 a2 a3 ≪≫
        TricategoryCells.pentagonator f g h i
    (inversePentagonCornerIso f g h i).hom =
      Bicategory.mateEquiv E12.toAdjunction E5.toAdjunction theta.inv :=
  inversePentagonCornerIso_hom_eq_mate f g h i

-- The periodic tricategory application specializes the same general constructor.
example {A X : T} (u : A ⟶ X) (v : X ⟶ A) :
    (((TricategoryData.assocEquiv u (v ≫ u) v).inv ≫
        ((TricategoryData.assocEquiv u v u).inv ▷ₜ v)) ≫
      TricategoryData.assoc₂ (u ≫ v) u v) ≅
    (u ◁ₜ TricategoryData.assoc₂ v u v) ≫
      (TricategoryData.assocEquiv u v (u ≫ v)).inv :=
  inversePentagonCornerIso u v u v

end


end Corner

#print axioms leftCapUnitorTerminalIso
#print axioms rightCapUnitorTerminalIso
#print axioms inversePentagonCornerIso
#print axioms inversePentagonCornerIso_hom_eq_mate

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``leftCapUnitorTerminalIso, ``rightCapUnitorTerminalIso,
    ``inversePentagonCornerIso, ``inversePentagonCornerIso_hom_eq_mate]
  if declarations.size != 4 || declarations.toList.eraseDups.length != 4 then
    throwError "cap coherence audit requires four distinct declarations"
  for name in declarations do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {name}"
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  for (_, findings) in ← Batteries.Tactic.Lint.lintCore declarations checks do
    unless findings.isEmpty do
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo "cap coherence audit: four passed"

end CategoryTheory.TricategoryCells
