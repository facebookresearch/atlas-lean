/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Basic

/-!
# The universal map of a homotopy pushout

Maps out of the signed-span cone correspond to two target maps and a specified
gluing homotopy. The equivalence is the native homotopy-cofiber `descEquiv`,
with its biproduct coordinates separated into the two legs of the span.
The source-summand coordinates record the homotopy witness; equality of the
two target restrictions alone does not determine a map from the cone.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {X Y Z W : CochainComplex C ℤ} {f : X ⟶ Y} {g : X ⟶ Z}

/-- A cone map is determined by its two target restrictions and its
shifted-source components. -/
theorem hom_ext {p q : obj f g ⟶ W}
    (hl : left f g ≫ p = left f g ≫ q)
    (hr : right f g ≫ p = right f g ≫ q)
    (hs : ∀ n : ℤ,
      (mappingCone.inl (signedSpanMap f g)).v (n + 1) n (by omega) ≫ p.f n =
        (mappingCone.inl (signedSpanMap f g)).v (n + 1) n (by omega) ≫ q.f n) :
    p = q := by
  have ht : mappingCone.inr (signedSpanMap f g) ≫ p =
      mappingCone.inr (signedSpanMap f g) ≫ q := by
    apply biprod.hom_ext'
    · simpa only [left, Category.assoc] using hl
    · simpa only [right, Category.assoc] using hr
  ext n
  apply mappingCone.ext_from (signedSpanMap f g) (n + 1) n rfl
  · exact hs n
  · exact HomologicalComplex.congr_hom ht n

namespace Cocone

/-- Equality of cocones includes the chosen gluing-homotopy components. -/
@[ext]
theorem ext {s t : Cocone f g W}
    (hl : s.left = t.left) (hr : s.right = t.right)
    (hh : ∀ i j : ℤ, s.homotopy.hom i j = t.homotopy.hom i j) : s = t := by
  cases s
  cases t
  cases hl
  cases hr
  congr 1
  ext i j
  exact hh i j

/-- Separate the native universal-map coordinates into the two span legs. -/
def nativeCoordinates : Cocone f g W ≃
    Σ (b : Y ⊞ Z ⟶ W), Homotopy (signedSpanMap f g ≫ b) 0 where
  toFun s := ⟨s.targetMap, s.targetHomotopy⟩
  invFun s :=
    { left := biprod.inl ≫ s.1
      right := biprod.inr ≫ s.1
      homotopy := (Homotopy.ofEq (by
        simp [signedSpanMap, biprod.lift_eq, Preadditive.add_comp,
          Preadditive.neg_comp, Category.assoc, sub_eq_add_neg])).trans s.2 }
  left_inv s := by
    apply ext
    · simp [targetMap]
    · simp [targetMap]
    · intro i j
      simp [targetHomotopy, Homotopy.trans, Homotopy.ofEq]
  right_inv s := by
    rw [HomologicalComplex.homotopyCofiber.descSigma_ext_iff]
    constructor
    · apply biprod.hom_ext' <;> simp [targetMap]
    · intro i j hij
      simp [targetHomotopy, Homotopy.trans, Homotopy.ofEq]

/-- The universal-map equivalence is obtained from the native cone owner. -/
def descEquiv : Cocone f g W ≃ (obj f g ⟶ W) :=
  nativeCoordinates.trans
    (HomologicalComplex.homotopyCofiber.descEquiv
      (signedSpanMap f g) W (fun j : ℤ => ⟨j - 1, by simp⟩))

@[simp]
theorem descEquiv_apply (s : Cocone f g W) : descEquiv s = s.desc := rfl

/-- Recover the two restrictions and the actual source homotopy of a cone map. -/
def ofMap (p : obj f g ⟶ W) : Cocone f g W := descEquiv.symm p

@[simp]
theorem ofMap_left (p : obj f g ⟶ W) : (ofMap p).left = left f g ≫ p := by
  change biprod.inl ≫ (mappingCone.inr (signedSpanMap f g) ≫ p) =
    (biprod.inl ≫ mappingCone.inr (signedSpanMap f g)) ≫ p
  rw [Category.assoc]

@[simp]
theorem ofMap_right (p : obj f g ⟶ W) : (ofMap p).right = right f g ≫ p := by
  change biprod.inr ≫ (mappingCone.inr (signedSpanMap f g) ≫ p) =
    (biprod.inr ≫ mappingCone.inr (signedSpanMap f g)) ≫ p
  rw [Category.assoc]

@[simp]
theorem ofMap_desc (s : Cocone f g W) : ofMap s.desc = s :=
  descEquiv.symm_apply_apply s

@[simp]
theorem desc_ofMap (p : obj f g ⟶ W) : (ofMap p).desc = p :=
  descEquiv.apply_symm_apply p

/-- Descendants remember the supplied homotopy on the shifted-source summand. -/
@[reassoc (attr := simp)]
theorem inl_desc_f (s : Cocone f g W) (i j : ℤ) (hij : i + (-1) = j) :
    (mappingCone.inl (signedSpanMap f g)).v i j hij ≫ s.desc.f j =
      s.homotopy.hom i j := by
  simpa [desc, targetHomotopy, Homotopy.trans, Homotopy.ofEq, mappingCone.inl] using
    HomologicalComplex.homotopyCofiber.inlX_desc_f (signedSpanMap f g)
      s.targetMap s.targetHomotopy i j (by omega)

/-- A cocone may be followed by any chain map, with its witness followed
by the same map. -/
def postcomp (s : Cocone f g W) {W' : CochainComplex C ℤ} (k : W ⟶ W') :
    Cocone f g W' where
  left := s.left ≫ k
  right := s.right ≫ k
  homotopy := (Homotopy.ofEq (by
    simp only [Preadditive.sub_comp, Category.assoc])).trans
      ((s.homotopy.compRight k).trans (Homotopy.ofEq (by simp)))

@[simp]
theorem postcomp_hom (s : Cocone f g W) {W' : CochainComplex C ℤ}
    (k : W ⟶ W') (i j : ℤ) :
    (s.postcomp k).homotopy.hom i j = s.homotopy.hom i j ≫ k.f j := by
  simp [postcomp, Homotopy.trans, Homotopy.ofEq]

/-- The universal descendant is natural in its receiving complex. -/
@[reassoc]
theorem desc_postcomp (s : Cocone f g W) {W' : CochainComplex C ℤ} (k : W ⟶ W') :
    (s.postcomp k).desc = s.desc ≫ k := by
  apply hom_ext
  · simp [postcomp]
  · simp [postcomp]
  · intro n
    simp [HomologicalComplex.comp_f, Category.assoc]

/-- Descendants are equal precisely when their full cocone data are equal. -/
theorem desc_injective : Function.Injective (desc (f := f) (g := g) (W := W)) :=
  descEquiv.injective

end Cocone

end CochainComplex.HomotopyPushout
