/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomSuspensionGenerators

/-!
# The forward Hom of a free two-object suspension

For any simplicial set K, the free enriched suspension on the quiver with only K : left → right
has forward Hom isomorphic to K. A forward path has exactly one generating arrow, so the
generator and its inverse agree in every simplicial degree.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.CoherentRealization.HomSuspensionForward
open SimplicialQuiver HomSuspensionGenerators
variable (K : SSet.{u})

/-- Include K as the generating forward Hom in its free enriched suspension. -/
def generator : K ⟶ freeHom (quiver K) left right :=
  eqToHom (quiver_forward K).symm ≫ SimplicialQuiver.generator (quiver K) left right

/-- The forward generator map of the two-object suspension quiver is an isomorphism. -/
theorem generator_isIso : IsIso (SimplicialQuiver.generator (quiver K) left right) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  constructor
  · intro a b h
    let _ : Quiver Objects.{u} := quiverAt (quiver K) n
    have hA : a ≍ b := Quiver.Path.hom_heq_of_cons_eq_cons h
    exact eq_of_heq hA
  · intro p
    obtain ⟨a, ha⟩ := path_forward K p
    exact ⟨a, ha.symm⟩

/-- The generating simplicial set K is isomorphic to the forward Hom of its free suspension. -/
def homIso : K ≅ freeHom (quiver K) left right := by
  let _ := generator_isIso K
  exact (eqToIso (quiver_forward K).symm) ≪≫ asIso (SimplicialQuiver.generator (quiver
    K) left right)

/-- The forward map of the forward-Hom isomorphism is the generator inclusion. -/
theorem homIso_hom : (homIso K).hom = generator K := rfl

/-- The inverse forward-Hom map recovers each generating simplex of K. -/
theorem generator_readback (n : SimplexCategoryᵒᵖ) (a : K.obj n) :
    (homIso K).inv.app n ((generator K).app n a) = a :=
  congr($((homIso K).hom_inv_id).app n a)

/-- The generator inclusion recovers each forward path from its inverse image in K. -/
theorem inverse_readback (n : SimplexCategoryᵒᵖ) (p : (freeHom (quiver K) left right).obj n) :
    (generator K).app n ((homIso K).inv.app n p) = p :=
  congr($((homIso K).inv_hom_id).app n p)

end CategoryTheory.CoherentRealization.HomSuspensionForward
