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

public import MathlibExt.CategoryTheory.Tricategory.Adjunction

/-!
# Pasting adjunctions for tricategory modifications

The seven source and target 2-cells appearing in the definitions of
`pentSrc`, `pentTgt`, `unitSrc`, `lUnitSrc`, `lUnitTgt`, `rUnitSrc`,
`rUnitTgt` are each left adjoints. Their right adjoints are the reverse
composite of the chosen pseudo-inverses `α•`, `λ•`, `ρ`.

These are the neutral adjunctions needed before mate transport.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x w v u

namespace TricategoryData

variable {B : Type u} [TricategoryData.{x, w, v, u} B] {a b c d e : B}

/-- `pentSrc f g h i ⊣ (f ◁ₜ α•) ≫ α• ≫ (α• ▷ₜ i)`. -/
def pentSrcAdj (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentSrc f g h i ⊣
      (whiskerLeft₂ f (assoc₂Inv g h i) ≫ assoc₂Inv f (g ≫ h) i ≫
        whiskerRight₂ (assoc₂Inv f g h) i) :=
  Bicategory.Adjunction.comp₃ (adjWhiskerRight (adjAssoc f g h) i)
    (adjAssoc f (g ≫ h) i) (adjWhiskerLeft f (adjAssoc g h i))

/-- `pentTgt f g h i ⊣ α• ≫ α•`. -/
def pentTgtAdj (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentTgt f g h i ⊣ (assoc₂Inv f g (h ≫ i) ≫ assoc₂Inv (f ≫ g) h i) :=
  (adjAssoc (f ≫ g) h i).comp (adjAssoc f g (h ≫ i))

/-- `unitSrc f g ⊣ (f ◁ₜ λ•) ≫ α• ≫ (ρ ▷ₜ g)`. -/
def unitSrcAdj (f : a ⟶ b) (g : b ⟶ c) :
    unitSrc f g ⊣
      (whiskerLeft₂ f (lUnit₂Inv g) ≫ assoc₂Inv f (𝟙 b) g ≫ whiskerRight₂ (rUnit₂ f) g) :=
  Bicategory.Adjunction.comp₃ (adjWhiskerRight (adjRUnitInv f) g)
    (adjAssoc f (𝟙 b) g) (adjWhiskerLeft f (adjLUnit g))

/-- `lUnitSrc f g ⊣ λ• ▷ₜ g`. -/
def lUnitSrcAdj (f : a ⟶ b) (g : b ⟶ c) : lUnitSrc f g ⊣ whiskerRight₂ (lUnit₂Inv f) g :=
  adjWhiskerRight (adjLUnit f) g

/-- `lUnitTgt f g ⊣ λ• ≫ α•`. -/
def lUnitTgtAdj (f : a ⟶ b) (g : b ⟶ c) :
    lUnitTgt f g ⊣ (lUnit₂Inv (f ≫ g) ≫ assoc₂Inv (𝟙 a) f g) :=
  (adjAssoc (𝟙 a) f g).comp (adjLUnit (f ≫ g))

/-- `rUnitSrc f g ⊣ f ◁ₜ ρ`. -/
def rUnitSrcAdj (f : a ⟶ b) (g : b ⟶ c) : rUnitSrc f g ⊣ whiskerLeft₂ f (rUnit₂ g) :=
  adjWhiskerLeft f (adjRUnitInv g)

/-- `rUnitTgt f g ⊣ α• ≫ ρ`. -/
def rUnitTgtAdj (f : a ⟶ b) (g : b ⟶ c) :
    rUnitTgt f g ⊣ (assoc₂Inv f g (𝟙 c) ≫ rUnit₂ (f ≫ g)) :=
  (adjRUnitInv (f ≫ g)).comp (adjAssoc f g (𝟙 c))

end TricategoryData

end CategoryTheory
