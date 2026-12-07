/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Adjunction.Conjugate

/-!
# Public neutral tricategory adjunction, pasting, and unitor-conjugate API

These examples use the exported whiskering adjunctions, the three coherence
adjunctions, the seven pasting adjunctions, and the three unitor conjugate
isomorphisms through ordinary imports, with every boundary written out. The
chosen unit and counit of the whiskered adjunctions are pinned as well, so a
later change of the selected caps is visible here and not only inside the
production modules.

No duality, opposite, or bridge declaration is used, and no identity between a
conjugate isomorphism and an externally selected paste is asserted.
-/

namespace CategoryTheory.Tricategory.Adjunction.NeutralAdjunctionImportIntegrity

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.TricategoryData
open CategoryTheory.TricategoryStruct
open scoped Pseudofunctor.StrongTrans

universe x w v u

section Whiskering

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c : B}

/-- Left whiskering of an adjunction of 2-cells by a 1-cell. -/
example (f : a ⟶ b) {P Q : b ⟶ c} {p : P ⟶ Q} {q : Q ⟶ P} (adj : p ⊣ q) :
    whiskerLeft₂ f p ⊣ whiskerLeft₂ f q :=
  adjWhiskerLeft f adj

/-- Right whiskering of an adjunction of 2-cells by a 1-cell. -/
example {P Q : a ⟶ b} {p : P ⟶ Q} {q : Q ⟶ P} (adj : p ⊣ q) (h : b ⟶ c) :
    whiskerRight₂ p h ⊣ whiskerRight₂ q h :=
  adjWhiskerRight adj h

/-- The unit of the left-whiskered adjunction is the chosen mapped unit. -/
example (f : a ⟶ b) {P Q : b ⟶ c} {p : P ⟶ Q} {q : Q ⟶ P} (adj : p ⊣ q) :
    (adjWhiskerLeft f adj).unit = (comp'.mapAdjunction
      (Bicategory.Adjunction.prodAdj (Bicategory.Adjunction.id f) adj)).unit :=
  adjWhiskerLeft_unit f adj

/-- The counit of the right-whiskered adjunction is the chosen mapped counit. -/
example {P Q : a ⟶ b} {p : P ⟶ Q} {q : Q ⟶ P} (adj : p ⊣ q) (h : b ⟶ c) :
    (adjWhiskerRight adj h).counit = (comp'.mapAdjunction
      (Bicategory.Adjunction.prodAdj adj (Bicategory.Adjunction.id h))).counit :=
  adjWhiskerRight_counit adj h

end Whiskering

section Coherence

variable {B : Type u} [TricategoryData.{x, w, v, u} B] {a b c d : B}

/-- `α•` is the inverse component of the associator equivalence. -/
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    assoc₂Inv f g h = (TricategoryData.associator (B := B)).inv.app (f, g, h) :=
  rfl

/-- The associator hom is left adjoint to its chosen pseudo-inverse. -/
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : assoc₂ f g h ⊣ assoc₂Inv f g h :=
  adjAssoc f g h

/-- The left unitor hom is left adjoint to its chosen pseudo-inverse. -/
example (f : a ⟶ b) : lUnit₂ f ⊣ lUnit₂Inv f :=
  adjLUnit f

/-- The inverse right unitor is left adjoint to the right unitor. -/
example (f : a ⟶ b) : rUnit₂Inv f ⊣ rUnit₂ f :=
  adjRUnitInv f

end Coherence

section Pasting

variable {B : Type u} [TricategoryData.{x, w, v, u} B] {a b c d e : B}

/-- Pentagon source 2-cell, with its composite right adjoint. -/
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentSrc f g h i ⊣
      (whiskerLeft₂ f (assoc₂Inv g h i) ≫ assoc₂Inv f (g ≫ h) i ≫
        whiskerRight₂ (assoc₂Inv f g h) i) :=
  pentSrcAdj f g h i

/-- Pentagon target 2-cell, with its composite right adjoint. -/
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentTgt f g h i ⊣ (assoc₂Inv f g (h ≫ i) ≫ assoc₂Inv (f ≫ g) h i) :=
  pentTgtAdj f g h i

/-- Unit source 2-cell, with its composite right adjoint. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    unitSrc f g ⊣
      (whiskerLeft₂ f (lUnit₂Inv g) ≫ assoc₂Inv f (𝟙 b) g ≫ whiskerRight₂ (rUnit₂ f) g) :=
  unitSrcAdj f g

/-- Left unitor source 2-cell, with its right adjoint. -/
example (f : a ⟶ b) (g : b ⟶ c) : lUnitSrc f g ⊣ whiskerRight₂ (lUnit₂Inv f) g :=
  lUnitSrcAdj f g

/-- Left unitor target 2-cell, with its composite right adjoint. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    lUnitTgt f g ⊣ (lUnit₂Inv (f ≫ g) ≫ assoc₂Inv (𝟙 a) f g) :=
  lUnitTgtAdj f g

/-- Right unitor source 2-cell, with its right adjoint. -/
example (f : a ⟶ b) (g : b ⟶ c) : rUnitSrc f g ⊣ whiskerLeft₂ f (rUnit₂ g) :=
  rUnitSrcAdj f g

/-- Right unitor target 2-cell, with its composite right adjoint. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    rUnitTgt f g ⊣ (assoc₂Inv f g (𝟙 c) ≫ rUnit₂ (f ≫ g)) :=
  rUnitTgtAdj f g

end Pasting

section Conjugates

open CategoryTheory.TricategoryCells

variable {B : Type u} [TricategoryCells.{x, w, v, u} B] {a b c d : B}

/-- The conjugate of `μ` spans the stated boundary. -/
noncomputable example (g : b ⟶ c) (h : c ⟶ d) :
    (whiskerLeft₂ g (lUnit₂Inv h) ≫ assoc₂Inv g (𝟙 c) h ≫ whiskerRight₂ (rUnit₂ g) h)
      ≅ 𝟙 (g ≫ h) :=
  unitorConjIso g h

/-- The conjugate of `λ` spans the right adjoints of the two `λ` pastings. -/
noncomputable example (f : a ⟶ b) (g : b ⟶ c) :
    whiskerRight₂ (lUnit₂Inv f) g ≅ (lUnit₂Inv (f ≫ g) ≫ assoc₂Inv (𝟙 a) f g) :=
  leftUnitorCompConjIso f g

/-- The conjugate of `ρ` spans the right adjoints of the two `ρ` pastings. -/
noncomputable example (f : a ⟶ b) (g : b ⟶ c) :
    whiskerLeft₂ f (rUnit₂ g) ≅ (assoc₂Inv f g (𝟙 c) ≫ rUnit₂ (f ≫ g)) :=
  rightUnitorCompConjIso f g

end Conjugates

end CategoryTheory.Tricategory.Adjunction.NeutralAdjunctionImportIntegrity
