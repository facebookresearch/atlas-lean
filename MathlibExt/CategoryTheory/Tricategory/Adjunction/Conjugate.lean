/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Adjunction.Pasting
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Conjugate isomorphisms for tricategory unit axioms

The three generic conjugate isomorphisms used by opposite tricategory bridges.
Each is the mate of a unit axiom component along the neutral pasting adjunctions.

These live in the neutral `TricategoryCells` namespace so `Identity.lean` can
import them without depending on duality.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory TricategoryStruct TricategoryData

namespace TricategoryCells

universe x w v u

variable {B : Type u} [TricategoryCells.{x, w, v, u} B] {a b c : B}

/-- The conjugate of `μ`: `μ`'s mate along `unitSrcAdj` and the identity adjunction. -/
noncomputable def unitorConjIso {d : B} (g : b ⟶ c) (h : c ⟶ d) :
    (whiskerLeft₂ g (lUnit₂Inv h) ≫ assoc₂Inv g (𝟙 c) h ≫ whiskerRight₂ (rUnit₂ g) h)
      ≅ 𝟙 (g ≫ h) :=
  Bicategory.conjugateIsoEquiv (unitSrcAdj g h) (Bicategory.Adjunction.id (g ≫ h))
    (TricategoryCells.unitor g h).symm

/-- The conjugate of `λ`. -/
noncomputable def leftUnitorCompConjIso (f : a ⟶ b) (g : b ⟶ c) :=
  Bicategory.conjugateIsoEquiv (lUnitSrcAdj f g) (lUnitTgtAdj f g)
    (TricategoryCells.leftUnitorComp f g).symm

/-- The conjugate of `ρ`. -/
noncomputable def rightUnitorCompConjIso (f : a ⟶ b) (g : b ⟶ c) :=
  Bicategory.conjugateIsoEquiv (rUnitSrcAdj f g) (rUnitTgtAdj f g)
    (TricategoryCells.rightUnitorComp f g).symm

end TricategoryCells

end CategoryTheory
