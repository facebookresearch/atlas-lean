/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Bicategory.UnitPastingWord

/-! Whole five-face unit pastings at separate equal bicategory receivers. -/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

/-- Equal whole receivers, every coefficient and all five full faces preserve the entire pasting. -/
theorem rightUnitPasting_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a0 a1 a2 a3 a4 a5 a6 : B} {a0' a1' a2' a3' a4' a5' a6' : B'}
    (hB : B = B') (hStruct : HEq bB bB')
    (h0 : HEq a0 a0') (h1 : HEq a1 a1') (h2 : HEq a2 a2')
    (h3 : HEq a3 a3') (h4 : HEq a4 a4') (h5 : HEq a5 a5') (h6 : HEq a6 a6')
    {p : @Quiver.Hom B bB.toCategoryStruct.toQuiver a0 a1}
    {q : @Quiver.Hom B bB.toCategoryStruct.toQuiver a1 a2}
    {r : @Quiver.Hom B bB.toCategoryStruct.toQuiver a2 a0}
    {s : @Quiver.Hom B bB.toCategoryStruct.toQuiver a0 a6}
    {t : @Quiver.Hom B bB.toCategoryStruct.toQuiver a2 a3}
    {u : @Quiver.Hom B bB.toCategoryStruct.toQuiver a3 a6}
    {v : @Quiver.Hom B bB.toCategoryStruct.toQuiver a3 a4}
    {w : @Quiver.Hom B bB.toCategoryStruct.toQuiver a4 a6}
    {k : @Quiver.Hom B bB.toCategoryStruct.toQuiver a1 a5}
    {l : @Quiver.Hom B bB.toCategoryStruct.toQuiver a5 a4}
    {m : @Quiver.Hom B bB.toCategoryStruct.toQuiver a6 a5}
    {p' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a0' a1'}
    {q' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a1' a2'}
    {r' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a2' a0'}
    {s' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a0' a6'}
    {t' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a2' a3'}
    {u' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a3' a6'}
    {v' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a3' a4'}
    {w' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a4' a6'}
    {k' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a1' a5'}
    {l' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a5' a4'}
    {m' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a6' a5'}
    (hp : HEq p p')
    (hq : HEq q q')
    (hr : HEq r r')
    (hs : HEq s s')
    (ht : HEq t t')
    (hu : HEq u u')
    (hv : HEq v v')
    (hw : HEq w w')
    (hk : HEq k k')
    (hl : HEq l l')
    (hm : HEq m m')
    {E1 : letI := bB; r ≫ s ≅ t ≫ u} {E1' : letI := bB'; r' ≫ s' ≅ t' ≫ u'}
    {E2 : letI := bB; u ≅ v ≫ w} {E2' : letI := bB'; u' ≅ v' ≫ w'}
    {E3 : letI := bB; q ≫ t ≫ v ≅ k ≫ l} {E3' : letI := bB'; q' ≫ t' ≫ v' ≅ k' ≫ l'}
    {E4 : letI := bB; p ≫ k ≅ s ≫ m} {E4' : letI := bB'; p' ≫ k' ≅ s' ≫ m'}
    {E5 : letI := bB; m ≫ l ≫ w ≅ 𝟙 a6} {E5' : letI := bB'; m' ≫ l' ≫ w' ≅ 𝟙 a6'}
    (hE1 : HEq E1 E1') (hE2 : HEq E2 E2') (hE3 : HEq E3 E3')
    (hE4 : HEq E4 E4') (hE5 : HEq E5 E5') :
    HEq (@rightUnitPasting B bB a0 a1 a2 a3 a4 a5 a6
      p q r s t u v w k l m E1 E2 E3 E4 E5)
      (@rightUnitPasting B' bB' a0' a1' a2' a3' a4' a5' a6'
        p' q' r' s' t' u' v' w' k' l' m' E1' E2' E3' E4' E5') := by
  cases hB
  cases hStruct
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases hp
  cases hq
  cases hr
  cases hs
  cases ht
  cases hu
  cases hv
  cases hw
  cases hk
  cases hl
  cases hm
  cases hE1
  cases hE2
  cases hE3
  cases hE4
  cases hE5
  rfl

/-- Equal whole receivers, every coefficient and all five full faces preserve the entire pasting. -/
theorem leftUnitPasting_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a0 a1 a2 a3 a4 a5 a6 : B} {a0' a1' a2' a3' a4' a5' a6' : B'}
    (hB : B = B') (hStruct : HEq bB bB')
    (h0 : HEq a0 a0') (h1 : HEq a1 a1') (h2 : HEq a2 a2')
    (h3 : HEq a3 a3') (h4 : HEq a4 a4') (h5 : HEq a5 a5') (h6 : HEq a6 a6')
    {s : @Quiver.Hom B bB.toCategoryStruct.toQuiver a0 a1}
    {p : @Quiver.Hom B bB.toCategoryStruct.toQuiver a1 a2}
    {q : @Quiver.Hom B bB.toCategoryStruct.toQuiver a2 a3}
    {r : @Quiver.Hom B bB.toCategoryStruct.toQuiver a3 a1}
    {t : @Quiver.Hom B bB.toCategoryStruct.toQuiver a0 a4}
    {u : @Quiver.Hom B bB.toCategoryStruct.toQuiver a4 a2}
    {v : @Quiver.Hom B bB.toCategoryStruct.toQuiver a0 a5}
    {w : @Quiver.Hom B bB.toCategoryStruct.toQuiver a5 a4}
    {k : @Quiver.Hom B bB.toCategoryStruct.toQuiver a5 a6}
    {l : @Quiver.Hom B bB.toCategoryStruct.toQuiver a6 a3}
    {m : @Quiver.Hom B bB.toCategoryStruct.toQuiver a6 a0}
    {s' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a0' a1'}
    {p' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a1' a2'}
    {q' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a2' a3'}
    {r' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a3' a1'}
    {t' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a0' a4'}
    {u' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a4' a2'}
    {v' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a0' a5'}
    {w' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a5' a4'}
    {k' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a5' a6'}
    {l' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a6' a3'}
    {m' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a6' a0'}
    (hs : HEq s s')
    (hp : HEq p p')
    (hq : HEq q q')
    (hr : HEq r r')
    (ht : HEq t t')
    (hu : HEq u u')
    (hv : HEq v v')
    (hw : HEq w w')
    (hk : HEq k k')
    (hl : HEq l l')
    (hm : HEq m m')
    {E1 : letI := bB; s ≫ p ≅ t ≫ u} {E1' : letI := bB'; s' ≫ p' ≅ t' ≫ u'}
    {E2 : letI := bB; t ≅ v ≫ w} {E2' : letI := bB'; t' ≅ v' ≫ w'}
    {E3 : letI := bB; w ≫ u ≫ q ≅ k ≫ l} {E3' : letI := bB'; w' ≫ u' ≫ q' ≅ k' ≫ l'}
    {E4 : letI := bB; l ≫ r ≅ m ≫ s} {E4' : letI := bB'; l' ≫ r' ≅ m' ≫ s'}
    {E5 : letI := bB; v ≫ k ≫ m ≅ 𝟙 a0} {E5' : letI := bB'; v' ≫ k' ≫ m' ≅ 𝟙 a0'}
    (hE1 : HEq E1 E1') (hE2 : HEq E2 E2') (hE3 : HEq E3 E3')
    (hE4 : HEq E4 E4') (hE5 : HEq E5 E5') :
    HEq (@leftUnitPasting B bB a0 a1 a2 a3 a4 a5 a6
      s p q r t u v w k l m E1 E2 E3 E4 E5)
      (@leftUnitPasting B' bB' a0' a1' a2' a3' a4' a5' a6'
        s' p' q' r' t' u' v' w' k' l' m' E1' E2' E3' E4' E5') := by
  cases hB
  cases hStruct
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases hs
  cases hp
  cases hq
  cases hr
  cases ht
  cases hu
  cases hv
  cases hw
  cases hk
  cases hl
  cases hm
  cases hE1
  cases hE2
  cases hE3
  cases hE4
  cases hE5
  rfl

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.rightUnitPasting_HEq_of_receiver_eq
#print axioms CategoryTheory.Bicategory.leftUnitPasting_HEq_of_receiver_eq
