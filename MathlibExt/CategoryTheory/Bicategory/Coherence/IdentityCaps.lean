/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

import MathlibExt.CategoryTheory.Bicategory.Adjunction.IdentityCaps
import MathlibExt.CategoryTheory.Bicategory.Coherence.Cap
import MathlibExt.CategoryTheory.Bicategory.NormalizedIdentityTriangleComparisons

/-!
# Pasting isomorphisms through independently chosen identity caps

Each cap is an actual isomorphism from a one-cell to the identity one-cell.
The comparison between two capped one-cells is determined by those two
caps. Composition, both whiskers, the associator and both unitors preserve
these comparisons. The cap choices are retained throughout the formulas.
-/

namespace CategoryTheory.Bicategory.IdentityCaps

universe w v u

variable {E : Type u} [Bicategory.{w, v} E]

noncomputable section

/-- The forward comparison keeps the first cap and the inverse second cap. -/
theorem comparison_hom {x : E} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    (NormalizedIdentityTriangles.comparison c d).hom = c.hom ≫ d.inv := rfl

/-- The inverse comparison keeps the second cap and the inverse first cap. -/
theorem comparison_inv {x : E} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    (NormalizedIdentityTriangles.comparison c d).inv = d.hom ≫ c.inv := rfl

/-- Both actual cap data may be transported across independently given component equalities. -/
theorem comparison_heq {x : E} {p q p' q' : x ⟶ x}
    (hp : p = p') (hq : q = q')
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (c' : p' ≅ 𝟙 x) (d' : q' ≅ 𝟙 x)
    (hc : HEq c c') (hd : HEq d d') :
    HEq (NormalizedIdentityTriangles.comparison c d)
      (NormalizedIdentityTriangles.comparison c' d') := by
  cases hp
  cases hq
  cases eq_of_heq hc
  cases eq_of_heq hd
  rfl

/-- The full composite cap transports both original factors independently. -/
theorem compIdentityCap_heq {x : E} {p q p' q' : x ⟶ x}
    (hp : p = p') (hq : q = q')
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (c' : p' ≅ 𝟙 x) (d' : q' ≅ 𝟙 x)
    (hc : HEq c c') (hd : HEq d d') :
    HEq (compIdentityCap c d) (compIdentityCap c' d') := by
  cases hp
  cases hq
  cases eq_of_heq hc
  cases eq_of_heq hd
  rfl

/-- An equality boundary gives its actual component cap to the native identity. -/
def capOfEq {x : E} {p : x ⟶ x} (h : p = 𝟙 x) : p ≅ 𝟙 x := eqToIso h

/-- The complete equality cap transports to the identity Iso across the given boundary. -/
theorem capOfEq_heq_refl {x : E} {p : x ⟶ x} (h : p = 𝟙 x) :
    HEq (capOfEq h) (Iso.refl (𝟙 x)) := by
  cases h
  rfl

/-- A given equality between two identity-capped components preserves their actual equality caps. -/
theorem eqToIso_capOfEq_comparison {x : E} {p q : x ⟶ x}
    (hp : p = 𝟙 x) (hq : q = 𝟙 x) (h : p = q) :
    eqToIso h = NormalizedIdentityTriangles.comparison (capOfEq hp) (capOfEq hq) := by
  cases hp
  cases hq
  apply Iso.ext
  simp only [capOfEq, NormalizedIdentityTriangles.comparison,
    eqToIso_refl, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, Category.id_comp]
  rfl

/-- Composing a comparison with its actual target cap recovers its source cap. -/
theorem comparison_trans_cap {x : E} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) : NormalizedIdentityTriangles.comparison c d ≪≫ d = c := by
  apply Iso.ext
  simp only [NormalizedIdentityTriangles.comparison,
     Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- A chosen cap is its comparison with the actual identity cap. -/
theorem cap_comparison {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    c = NormalizedIdentityTriangles.comparison c (Iso.refl (𝟙 x)) := by
  apply Iso.ext
  exact (Category.comp_id _).symm

/-- Reversing a chosen cap retains it as the target cap of the whole comparison. -/
theorem cap_symm_comparison {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    c.symm = NormalizedIdentityTriangles.comparison (Iso.refl (𝟙 x)) c := by
  apply Iso.ext
  exact (Category.id_comp _).symm

/-- The left identity counterpart retains the native left unitor before the actual cap. -/
theorem compIdentityCap_refl_left {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    compIdentityCap (Iso.refl (𝟙 x)) c = λ_ p ≪≫ c := by
  apply Iso.ext
  simp only [compIdentityCap, Iso.trans_hom, Iso.refl_hom,
    whiskerRightIso_hom, id_whiskerRight, Category.id_comp]

/-- The right identity counterpart retains the native right unitor before the same cap. -/
theorem compIdentityCap_refl_right {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    compIdentityCap c (Iso.refl (𝟙 x)) = ρ_ p ≪≫ c := by
  rw [compIdentityCap_eq_other]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerLeft_id, Category.id_comp]

/-- Both prescribed identity counterparts give the complete native two-identity cap. -/
theorem compIdentityCap_refl_refl (x : E) :
    compIdentityCap (Iso.refl (𝟙 x)) (Iso.refl (𝟙 x)) = λ_ (𝟙 x) := by
  rw [compIdentityCap_refl_left]
  apply Iso.ext
  exact Category.comp_id _

/-- A given whole Iso is the cap comparison precisely when its actual capped paste agrees. -/
theorem eq_comparison_of_trans_cap {x : E} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (X : p ≅ q) (h : X ≪≫ d = c) :
    X = NormalizedIdentityTriangles.comparison c d := by
  apply Iso.ext
  apply (cancel_mono d.hom).mp
  have hHom := congrArg Iso.hom h
  simpa only [NormalizedIdentityTriangles.comparison,
     Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] using hHom

/-- The complete comparison is equivalent to the complete cap compatibility equation. -/
theorem eq_comparison_iff {x : E} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (X : p ≅ q) :
    X = NormalizedIdentityTriangles.comparison c d ↔ X ≪≫ d = c := by
  constructor
  · intro h
    rw [h]
    exact comparison_trans_cap c d
  · exact eq_comparison_of_trans_cap c d X

/-- A comparison from a capped one-cell to itself is its entire identity Iso. -/
theorem comparison_self {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    NormalizedIdentityTriangles.comparison c c = Iso.refl p := by
  apply Iso.ext
  exact c.hom_inv_id

/-- Reversing the complete comparison exchanges the two independent caps. -/
theorem comparison_symm {x : E} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    (NormalizedIdentityTriangles.comparison c d).symm = NormalizedIdentityTriangles.comparison d c := by
  apply Iso.ext
  rfl

/-- A complete paste through a third chosen cap cancels only that same intervening cap. -/
theorem comparison_trans {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x) :
    NormalizedIdentityTriangles.comparison c d ≪≫ NormalizedIdentityTriangles.comparison d e =
      NormalizedIdentityTriangles.comparison c e := by
  apply Iso.ext
  simp only [NormalizedIdentityTriangles.comparison,
     Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- Two actual Iso values may be pasted after their separately proved cap computations. -/
theorem trans_eq_comparison {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x)
    (X : p ≅ q) (Y : q ≅ r)
    (hX : X = NormalizedIdentityTriangles.comparison c d) (hY : Y = NormalizedIdentityTriangles.comparison d e) :
    X ≪≫ Y = NormalizedIdentityTriangles.comparison c e := by
  rw [hX, hY]
  exact comparison_trans c d e

/-- An actual reversed value retains its separately proved original cap computation. -/
theorem symm_eq_comparison {x : E} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (X : p ≅ q)
    (hX : X = NormalizedIdentityTriangles.comparison c d) : X.symm = NormalizedIdentityTriangles.comparison d c := by
  rw [hX]
  exact comparison_symm c d

/-- Right whiskering preserves the complete comparison and the two full composite caps. -/
theorem whiskerRight_comparison {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x) :
    whiskerRightIso (NormalizedIdentityTriangles.comparison c d) r =
      NormalizedIdentityTriangles.comparison (compIdentityCap c e) (compIdentityCap d e) := by
  apply eq_comparison_of_trans_cap
  simpa only [comparison_trans_cap] using
    NormalizedIdentityTriangles.collapse_first
      (NormalizedIdentityTriangles.comparison c d) d e

/-- Left whiskering preserves both full composite caps in their original cap order. -/
theorem whiskerLeft_comparison {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x) :
    whiskerLeftIso p (NormalizedIdentityTriangles.comparison d e) =
      NormalizedIdentityTriangles.comparison (compIdentityCap c d) (compIdentityCap c e) := by
  apply eq_comparison_of_trans_cap
  simpa only [comparison_trans_cap] using
    NormalizedIdentityTriangles.collapse_second c
      (NormalizedIdentityTriangles.comparison d e) e

/-- The complete horizontal paste keeps the source and target cap of each factor. -/
theorem horizontal_comparison {x : E} {p p' q q' : x ⟶ x}
    (c : p ≅ 𝟙 x) (c' : p' ≅ 𝟙 x) (d : q ≅ 𝟙 x) (d' : q' ≅ 𝟙 x) :
    whiskerRightIso (NormalizedIdentityTriangles.comparison c c') q ≪≫
      whiskerLeftIso p' (NormalizedIdentityTriangles.comparison d d') =
        NormalizedIdentityTriangles.comparison (compIdentityCap c d) (compIdentityCap c' d') := by
  apply eq_comparison_of_trans_cap
  exact NormalizedIdentityTriangles.collapse_comparison c d c' d'

/-- The native associator agrees with reassociation of all three original cap values. -/
theorem associator_comparison {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x) :
    α_ p q r = NormalizedIdentityTriangles.comparison (compIdentityCap (compIdentityCap c d) e)
      (compIdentityCap c (compIdentityCap d e)) := by
  apply eq_comparison_of_trans_cap
  apply Iso.ext
  simpa only [compIdentityCap, Iso.trans_hom, whiskerRightIso_hom,
    Category.assoc] using cap_associator_hom p q r c.hom d.hom e.hom

/-- The original left unitor retains the actual cap on its nonidentity factor. -/
theorem leftUnitor_comparison {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    λ_ p = NormalizedIdentityTriangles.comparison (compIdentityCap (Iso.refl (𝟙 x)) c) c := by
  apply eq_comparison_of_trans_cap
  apply Iso.ext
  simp only [compIdentityCap, Iso.trans_hom, Iso.refl_hom,
    whiskerRightIso_hom, id_whiskerRight, Category.id_comp]

/-- The original right unitor retains the actual cap on its nonidentity factor. -/
theorem rightUnitor_comparison {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    ρ_ p = NormalizedIdentityTriangles.comparison (compIdentityCap c (Iso.refl (𝟙 x))) c := by
  apply eq_comparison_of_trans_cap
  apply Iso.ext
  rw [compIdentityCap_eq_other c (Iso.refl (𝟙 x))]
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerLeft_id, Category.id_comp]

/-- The weak mapped unitor cap differs from the two-identity cap by its actual cap map. -/
theorem leftUnitor_cap_comparison {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    NormalizedIdentityTriangles.comparison (λ_ p ≪≫ c) (λ_ (𝟙 x)) = whiskerLeftIso (𝟙 x) c := by
  symm
  apply eq_comparison_of_trans_cap
  apply Iso.ext
  exact leftUnitor_naturality c.hom

/-- Transporting an existing cap along an equality gives exactly the equality Iso. -/
theorem eqToIso_comparison {x : E} {p q : x ⟶ x}
    (h : p = q) (c : p ≅ 𝟙 x) :
    eqToIso h = NormalizedIdentityTriangles.comparison c (eqToIso h.symm ≪≫ c) := by
  cases h
  apply Iso.ext
  simp only [NormalizedIdentityTriangles.comparison,
     eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.comp_id,
    Category.id_comp, Iso.hom_inv_id]

/-- Right whiskering of an actual Iso uses its separately established cap equation. -/
theorem whiskerRight_eq_comparison {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x)
    (X : p ≅ q) (hX : X = NormalizedIdentityTriangles.comparison c d) :
    whiskerRightIso X r = NormalizedIdentityTriangles.comparison (compIdentityCap c e) (compIdentityCap d e) := by
  rw [hX]
  exact whiskerRight_comparison c d e

/-- Left whiskering of an actual Iso uses its separately established cap equation. -/
theorem whiskerLeft_eq_comparison {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x)
    (X : q ≅ r) (hX : X = NormalizedIdentityTriangles.comparison d e) :
    whiskerLeftIso p X = NormalizedIdentityTriangles.comparison (compIdentityCap c d) (compIdentityCap c e) := by
  rw [hX]
  exact whiskerLeft_comparison c d e

/-- A three-stage actual paste retains each intermediate cap until its own cancellation. -/
theorem trans_three_eq_comparison {x : E} {p q r s : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x) (f : s ≅ 𝟙 x)
    (X : p ≅ q) (Y : q ≅ r) (Z : r ≅ s)
    (hX : X = NormalizedIdentityTriangles.comparison c d) (hY : Y = NormalizedIdentityTriangles.comparison d e)
    (hZ : Z = NormalizedIdentityTriangles.comparison e f) :
    X ≪≫ Y ≪≫ Z = NormalizedIdentityTriangles.comparison c f := by
  rw [hX, hY, hZ, comparison_trans, comparison_trans]

/-- A closed three-stage actual paste is identity after all original cap computations. -/
theorem trans_three_eq_refl {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x)
    (X : p ≅ q) (Y : q ≅ r) (Z : r ≅ p)
    (hX : X = NormalizedIdentityTriangles.comparison c d) (hY : Y = NormalizedIdentityTriangles.comparison d e)
    (hZ : Z = NormalizedIdentityTriangles.comparison e c) : X ≪≫ Y ≪≫ Z = Iso.refl p := by
  rw [trans_three_eq_comparison c d e c X Y Z hX hY hZ, comparison_self]

end
end CategoryTheory.Bicategory.IdentityCaps
