/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory

/-!
# Transport through isomorphic Hom maps

For enriched functors `E : A ⟶ B` and `F : A ⟶ C`, an isomorphism `E.map a b` allows the Hom map of
`F` to be transported to the corresponding Hom object of `B`. Invertibility of the diagonal Hom map
gives identity preservation. Invertibility of the three Hom maps for a composable pair gives
composition preservation.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace CategoryTheory.SimplicialEnrichment.HomTransport
variable {A B C : Carrier.{u}} (E : A ⟶ B) (F : A ⟶ C)

/-- For enriched functors `E : A ⟶ B`, `F : A ⟶ C` and objects `a,b` with invertible `E.map a b`,
the Hom map `inv (E.map a b) ≫ F.map a b` between their image Hom objects. -/
def map (a b : A) [IsIso (E.map a b)] :
    (E.obj a ⟶[SSet.{u}] E.obj b) ⟶ (F.obj a ⟶[SSet.{u}] F.obj b) :=
  inv (E.map a b) ≫ F.map a b

/-- For objects `a,b` with invertible `E.map a b`, precomposing the transported Hom map by `E.map
a b` gives `F.map a b`. -/
theorem map_readback (a b : A) [IsIso (E.map a b)] : E.map a b ≫ map E F a b = F.map a b := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h => h ≫ F.map a b) (IsIso.hom_inv_id (E.map a b))).trans (Category.id_comp _))

/-- For an object `a` with invertible `E.map a a`, the transported Hom map carries the enriched
identity at `E.obj a` to that at `F.obj a`. -/
theorem map_id (a : A) [IsIso (E.map a a)] :
    eId SSet.{u} (E.obj a) ≫ map E F a a = eId SSet.{u} (F.obj a) := by
  exact (congrArg (fun h => h ≫ map E F a a) (E.map_id a).symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun h => eId SSet.{u} a ≫ h) (map_readback E F a a)).trans (F.map_id a)))

/-- For objects `a,b,c` with invertible `E.map a b`, `E.map b c` and `E.map a c`, the transported
Hom maps preserve enriched composition from the image objects under `E` to those under `F`. -/
theorem map_comp (a b c : A) [IsIso (E.map a b)] [IsIso (E.map b c)] [IsIso (E.map a c)] :
    eComp SSet.{u} (E.obj a) (E.obj b) (E.obj c) ≫ map E F a c =
      (map E F a b ⊗ₘ map E F b c) ≫ eComp SSet.{u} (F.obj a) (F.obj b) (F.obj c) := by
  apply (cancel_epi (E.map a b ⊗ₘ E.map b c)).mp
  have hL : (E.map a b ⊗ₘ E.map b c) ≫
      (eComp SSet.{u} (E.obj a) (E.obj b) (E.obj c) ≫ map E F a c) =
      eComp SSet.{u} a b c ≫ F.map a c :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun h => h ≫ map E F a c) (E.map_comp a b c).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (fun h => eComp SSet.{u} a b c ≫
          h) (map_readback E F a c))))
  have hT : (E.map a b ⊗ₘ E.map b c) ≫ (map E F a b ⊗ₘ map E F b c) =
      F.map a b ⊗ₘ F.map b c :=
    (tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg₂ (fun f g => f ⊗ₘ g) (map_readback E F a b) (map_readback E F b c))
  have hR : (E.map a b ⊗ₘ E.map b c) ≫
      ((map E F a b ⊗ₘ map E F b c) ≫ eComp SSet.{u} (F.obj a) (F.obj b) (F.obj c)) =
      eComp SSet.{u} a b c ≫ F.map a c :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun h => h ≫ eComp SSet.{u} (F.obj a) (F.obj b) (F.obj c)) hT).trans
        (F.map_comp a b c).symm)
  exact hL.trans hR.symm

end CategoryTheory.SimplicialEnrichment.HomTransport
