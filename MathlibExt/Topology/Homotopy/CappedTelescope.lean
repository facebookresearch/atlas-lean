/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.MappingCylinder
public import MathlibExt.Topology.Category.TopCat.MappingCone
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Finite telescopes, initial caps and the maps that extend the last stage

Prepending a strip to a space already marked by its initial sphere is an ordinary mapping
cylinder. This order of recursion keeps the initial cap and the maps of pairs explicit.
-/

@[expose] public noncomputable section
open CategoryTheory Limits
open scoped unitInterval

namespace CappedTelescope

variable {S : TopCat.{0}}

abbrev cyl {Y : TopCat} (u : S ⟶ Y) := TopCat.of (MappingCylinder u.hom)
abbrev left {Y : TopCat} (u : S ⟶ Y) : S ⟶ cyl u :=
  TopCat.ofHom (MappingCylinder.source u.hom)
abbrev right {Y : TopCat} (u : S ⟶ Y) : Y ⟶ cyl u :=
  TopCat.ofHom (MappingCylinder.target u.hom)
abbrev back {Y : TopCat} (u : S ⟶ Y) : cyl u ⟶ Y :=
  TopCat.ofHom (MappingCylinder.retract u.hom)

def changeTarget {A B : TopCat} (u : S ⟶ A) (v : S ⟶ B) (h : A ⟶ B) (w : u ≫ h = v) :
    cyl u ⟶ cyl v := TopCat.ofHom
  { toFun := Quot.lift (Sum.elim (MappingCylinder.cylinder v.hom)
      ((MappingCylinder.target v.hom).comp h.hom)) (by
        rintro _ _ ⟨x, rfl, rfl⟩; simp [← w])
    continuous_toFun := continuous_quot_lift _ ((MappingCylinder.cylinder v.hom).continuous.sumElim
      ((MappingCylinder.target v.hom).continuous.comp h.hom.continuous)) }

private lemma change_back {A B : TopCat} (u : S ⟶ A) (v : S ⟶ B) (h : A ⟶ B) (w : u ≫ h = v) :
    changeTarget u v h w ≫ back v = back u ≫ h := by
  apply TopCat.hom_ext; ext ⟨x | y⟩
  · exact (ConcreteCategory.congr_hom w x.1).symm
  · rfl

variable (f : S ⟶ S)

/-- **The finite mapping telescope is marked by its first space.** Starting with a space
and its identity inclusion, prepend one mapping cylinder at a time. For an endomorphism
of the space, the far end of each new strip is glued by that endomorphism to the previous
initial inclusion; the near end is the new initial inclusion.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, printed p. 312, for finite strings of mapping cylinders in
Examples 3F.3–4. The recursive marked version for a general self-map is derived here. -/
def finite : ℕ → Under S
  | 0 => Under.mk (𝟙 S)
  | i + 1 => Under.mk (left (f ≫ (finite i).hom))

abbrev bond (i : ℕ) := f ≫ (finite f i).hom

-- This is the prefix inclusion, not the inclusion discarding the first strip.
def extend : (i : ℕ) → finite f i ⟶ finite f (i + 1)
  | 0 => Under.homMk (finite f 1).hom (by simp [finite])
  | i + 1 => Under.homMk (changeTarget (bond f i) (bond f (i + 1)) (extend i).right
      (by simp [bond, Category.assoc, Under.w])) rfl

abbrev collapse : (i : ℕ) → (finite f i).right ⟶ S
  | 0 => 𝟙 _
  | i + 1 => back (bond f i) ≫ collapse i

lemma first_collapse (i : ℕ) : (finite f i).hom ≫ collapse f i = ((End.of f) ^ i).asHom := by
  induction i with
  | zero => simp [finite, collapse]
  | succ i ih =>
    change left (bond f i) ≫ back (bond f i) ≫ collapse f i = _
    rw [← Category.assoc, show left (bond f i) ≫ back (bond f i) = bond f i from rfl]
    simp [bond, Category.assoc, ih, pow_succ, End.mul_asHom]

/-- **Extending a finite telescope induces its bonding map on the last-space coordinate.**
Collapse the first $i$ strips successively onto the last copy of the space. Extending the
prefix by one more strip, followed by collapse, agrees with first collapsing and then
applying the given self-map.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Examples 3F.3–4, printed p. 312, for the bonding map on
retracted stages. The equality of marked maps for any self-map is derived here. -/
theorem extend_collapse (i : ℕ) : (extend f i).right ≫ collapse f (i + 1) = collapse f i ≫ f := by
  induction i with
  | zero => simp [extend, collapse, finite, bond]; rfl
  | succ i ih =>
    change changeTarget (bond f i) (bond f (i + 1)) (extend f i).right
      (by simp [bond, Category.assoc, Under.w]) ≫ back _ ≫ collapse f (i + 1) =
      (back _ ≫ collapse f i) ≫ f
    rw [← Category.assoc, change_back, Category.assoc, ih, Category.assoc]

def cap (i : ℕ) := TopCat.mappingCone (Arrow.mk (finite f i).hom)
abbrev capStep (i : ℕ) : cap f i ⟶ cap f (i + 1) :=
  TopCat.mappingConeMap (Arrow.homMk (𝟙 S) (extend f i).right (by simp [Under.w]))

end CappedTelescope
