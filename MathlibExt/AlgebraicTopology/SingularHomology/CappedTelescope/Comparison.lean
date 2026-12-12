/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.CappedTelescope.Homology

/-!
# The single topological cap and the simplicial comparison map
-/

@[expose] public noncomputable section
open CategoryTheory Limits
namespace CappedTelescope

variable {S : TopCat.{0}} (f : S ⟶ S)

abbrev prefixes := Functor.ofSequence (fun i => (extend f i).right)
abbrev prefixLeg (i : ℕ) := colimit.ι (prefixes f) i
abbrev anchor : S ⟶ colimit (prefixes f) := (finite f 0).hom ≫ prefixLeg f 0

private lemma leg_step (i : ℕ) : (extend f i).right ≫ prefixLeg f (i + 1) = prefixLeg f i := by
  have h := colimit.w (prefixes f) (homOfLE (Nat.le_succ i))
  rw [Functor.ofSequence_map_homOfLE_succ] at h; exact h

lemma first_leg (i : ℕ) : (finite f i).hom ≫ prefixLeg f i = anchor f := by
  induction i with
  | zero => rfl
  | succ i ih => erw [← Under.w (extend f i), Category.assoc, leg_step, ih]

abbrev space := pushout (anchor f) S.coneBase
abbrev caps := Functor.ofSequence (capStep f)
abbrev incl (i : ℕ) : (finite f i).right ⟶ cap f i := pushout.inl _ _
abbrev coneIncl (i : ℕ) : S.cone ⟶ cap f i := pushout.inr _ _

private lemma incl_step (i : ℕ) : incl f i ≫ capStep f i = (extend f i).right ≫ incl f (i + 1) :=
  TopCat.mappingConeMap_inl _

private lemma coneIncl_step (i : ℕ) : coneIncl f i ≫ capStep f i = coneIncl f (i + 1) :=
  (TopCat.mappingConeMap_inr _).trans (by erw [TopCat.coneMap_id, Category.id_comp])

def capLeg (i : ℕ) : cap f i ⟶ space f := pushout.desc (prefixLeg f i ≫ pushout.inl _ _)
  (pushout.inr _ _) (by erw [← Category.assoc, first_leg, pushout.condition]; rfl)

private lemma capLeg_step (i : ℕ) : capStep f i ≫ capLeg f (i + 1) = capLeg f i := by
  apply pushout.hom_ext
  · erw [← Category.assoc, incl_step, Category.assoc, pushout.inl_desc, ← Category.assoc,
      leg_step, pushout.inl_desc]
  · erw [← Category.assoc, coneIncl_step, pushout.inr_desc, pushout.inr_desc]

def topCocone : Cocone (caps f) where
  pt := space f
  ι := NatTrans.ofSequence (capLeg f) (fun i => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (capLeg_step f i).trans (Category.comp_id _).symm)

private lemma compat_leg (c : Cocone (caps f)) (i : ℕ) :
    capStep f i ≫ c.ι.app (i + 1) = c.ι.app i := by
  have h := c.w (homOfLE (Nat.le_succ i))
  rw [Functor.ofSequence_map_homOfLE_succ] at h; exact h

private def onPrefix (c : Cocone (caps f)) : Cocone (prefixes f) where
  pt := c.pt
  ι := NatTrans.ofSequence (fun i => incl f i ≫ c.ι.app i) (fun i => by
    erw [Functor.ofSequence_map_homOfLE_succ, ← Category.assoc, ← incl_step, Category.assoc,
      compat_leg, Functor.const_obj_map, Category.comp_id])

private lemma sameCone (c : Cocone (caps f)) (i : ℕ) : coneIncl f i ≫ c.ι.app i =
    coneIncl f 0 ≫ c.ι.app 0 := by
  induction i with
  | zero => rfl
  | succ i ih => erw [← coneIncl_step f i, Category.assoc, compat_leg, ih]

private def descendCap (c : Cocone (caps f)) : space f ⟶ c.pt :=
  pushout.desc (colimit.desc (prefixes f) (onPrefix f c)) (coneIncl f 0 ≫ c.ι.app 0) (by
    change ((finite f 0).hom ≫ colimit.ι (prefixes f) 0) ≫ _ = _
    erw [Category.assoc, colimit.ι_desc]; change (finite f 0).hom ≫ incl f 0 ≫ _ = _
    erw [← Category.assoc, pushout.condition, Category.assoc])

/-- **Attaching one cone to the telescope is the colimit of its finite caps.** Take the
sequential topological colimit of the finite strings of mapping cylinders of a self-map.
Attach the cone of the first space along its inclusion in that colimit. The resulting
space, with its maps from the finite capped prefixes, is a colimit of those prefixes in
topological spaces. The same cone is used at every stage.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the union of capped stages
of a sphere telescope. The colimit statement for any space and self-map is derived here. -/
@[no_expose] def capColimit : IsColimit (topCocone f) where
  desc := descendCap f
  fac c i := by
    apply pushout.hom_ext
    · change incl f i ≫ capLeg f i ≫ descendCap f c = _
      erw [← Category.assoc, pushout.inl_desc, Category.assoc, pushout.inl_desc, colimit.ι_desc]
      rfl
    · change coneIncl f i ≫ capLeg f i ≫ descendCap f c = _
      erw [← Category.assoc, pushout.inr_desc, pushout.inr_desc]; exact (sameCone f c i).symm
  uniq c m h := by
    apply pushout.hom_ext
    · apply colimit.hom_ext; intro i
      have e := congrArg (incl f i ≫ ·) (h i)
      change incl f i ≫ capLeg f i ≫ m = _ at e
      erw [← Category.assoc, pushout.inl_desc, Category.assoc] at e
      erw [pushout.inl_desc, colimit.ι_desc]; exact e
    · have e := congrArg (coneIncl f 0 ≫ ·) (h 0)
      change coneIncl f 0 ≫ capLeg f 0 ≫ m = _ at e
      erw [← Category.assoc, pushout.inr_desc] at e; erw [pushout.inr_desc]; exact e

private lemma inner_toCap (i : ℕ) : inner f i ≫ toCap f i = TopCat.toSSet.map (incl f i) :=
  inl_comp_pushoutComparison TopCat.toSSet (finite f i).hom S.coneBase

private lemma disk_toCap (i : ℕ) : disk f i ≫ toCap f i = TopCat.toSSet.map (coneIncl f i) :=
  inr_comp_pushoutComparison TopCat.toSSet (finite f i).hom S.coneBase

lemma comparison_step (i : ℕ) : next f i ≫ toCap f (i + 1) =
    toCap f i ≫ TopCat.toSSet.map (capStep f i) := by
  apply pushout.hom_ext
  · change inner f i ≫ _ = inner f i ≫ _
    erw [← Category.assoc, pushout.inl_desc, Category.assoc, inner_toCap, ← Category.assoc,
      inner_toCap, ← Functor.map_comp, ← Functor.map_comp, incl_step]
  · change disk f i ≫ _ = disk f i ≫ _
    erw [← Category.assoc, disk_next, disk_toCap, ← Category.assoc, disk_toCap,
      ← Functor.map_comp, coneIncl_step]

private def singularCocone : Cocone (tower f) where
  pt := TopCat.toSSet.obj (space f)
  ι := NatTrans.ofSequence (fun i => toCap f i ≫ TopCat.toSSet.map (capLeg f i)) (fun i => by
    erw [Functor.ofSequence_map_homOfLE_succ, ← Category.assoc, comparison_step, Category.assoc,
      ← Functor.map_comp, capLeg_step, Functor.const_obj_map, Category.comp_id])

@[no_expose] def comparison : model f ⟶ TopCat.toSSet.obj (space f) :=
  colimit.desc _ (singularCocone f)

/-- **The comparison with the singular set agrees on every finite cap.**
There is a canonical simplicial map from the sequential simplicial cap to the singular set
of the capped topological telescope. On each finite stage it first maps the glued singular
simplices into the singular set of the finite topological cap and then includes that cap.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the capped inclusions. This
compatibility of the comparison maps for arbitrary self-maps is derived here. -/
lemma comparison_leg (i : ℕ) : leg f i ≫ comparison f =
    toCap f i ≫ TopCat.toSSet.map (capLeg f i) := colimit.ι_desc (singularCocone f) i

end CappedTelescope
