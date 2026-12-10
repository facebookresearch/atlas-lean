/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.LocalizedComposition
public import MathlibExt.Algebra.Homology.HomComplex.GradedTransport

/-!
# Actual inverse classes of K-projective quasi-isomorphisms

Postcomposition by an actual quasi-isomorphism is bijective on cohomology
from a K-projective complex. Apply its inverse to the actual identity
class to construct a degree-zero inverse class. Both inverse identities,
composition, homotopy independence and the negative-map formula follow
from this construction. No inverse or transport-comparison law is an input.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe v u

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K K' L L' M : CochainComplex C ℤ}

/-- Actual homotopies identify the native degree-zero cohomology classes. -/
theorem mk_ofHom_eq_of_homotopy {f g : K ⟶ L} (h : Homotopy f g) :
    mk (Cocycle.ofHom f) = mk (Cocycle.ofHom g) := by
  rw [mk_eq_mk_iff, mem_coboundaries_iff _ (-1) (by omega)]
  refine ⟨Cochain.ofHomotopy h, ?_⟩
  change δ (-1) 0 (Cochain.ofHomotopy h) = Cochain.ofHom f - Cochain.ofHom g
  exact δ_ofHomotopy h

/-- The actual negative map has the negative native cohomology class. -/
theorem mk_ofHom_neg (f : K ⟶ L) : mk (Cocycle.ofHom (-f)) = -mk (Cocycle.ofHom f) := by
  have h : Cocycle.ofHom (-f) = -Cocycle.ofHom f := by
    apply Cocycle.ext
    exact Cochain.ofHom_neg f
  rw [h, mk_neg]

private def negativeIdIso (K : CochainComplex C ℤ) : K ≅ K where
  hom := -(𝟙 K)
  inv := -(𝟙 K)
  hom_inv_id := by
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]
  inv_hom_id := by
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]

/-- Negating an actual quasi-isomorphism preserves quasi-isomorphism. -/
instance quasiIso_negMap (f : K ⟶ L) [QuasiIso f] : QuasiIso (-f) := by
  letI : IsIso (-(𝟙 K)) := (negativeIdIso K).isIso_hom
  have h : -f = (-(𝟙 K)) ≫ f := by
    simp only [Preadditive.neg_comp, Category.id_comp]
  rw [h]
  infer_instance

variable [K.IsKProjective] [L.IsKProjective]

/-- The degree-zero inverse is obtained from the actual postcomposition equivalence. -/
def inverseClassOfQuasiIso (f : K ⟶ L) [QuasiIso f] : CohomologyClass L K 0 :=
  (postcompEquivOfQuasiIso (K := L) f 0).symm (mk (Cocycle.ofHom (𝟙 L)))

/-- The constructed inverse is a right inverse of the actual map. -/
@[simp]
theorem inverseClass_postcomp (f : K ⟶ L) [QuasiIso f] :
    (inverseClassOfQuasiIso f).postcomp f = mk (Cocycle.ofHom (𝟙 L)) :=
  postcompEquivOfQuasiIso_symm_postcomp f 0 _

/-- The constructed inverse composes to the actual target identity. -/
theorem inverseClass_comp_hom (f : K ⟶ L) [QuasiIso f] :
    (inverseClassOfQuasiIso f).comp (mk (Cocycle.ofHom f)) rfl =
      mk (Cocycle.ofHom (𝟙 L)) := inverseClass_postcomp f

/-- Injective postcomposition proves the other inverse identity. -/
theorem hom_comp_inverseClass (f : K ⟶ L) [QuasiIso f] :
    (mk (Cocycle.ofHom f)).comp (inverseClassOfQuasiIso f) rfl =
      mk (Cocycle.ofHom (𝟙 K)) := by
  apply (postcomp_bijective_of_quasiIso (K := K) f 0).injective
  rw [comp_postcomp, inverseClass_postcomp]
  change (mk (Cocycle.ofHom f)).postcomp (𝟙 L) = (mk (Cocycle.ofHom f)).precomp (𝟙 K)
  rw [postcomp_id, precomp_id]

/-- Every actual right inverse class equals the constructed class. -/
theorem inverseClass_unique (f : K ⟶ L) [QuasiIso f] (x : CohomologyClass L K 0)
    (hx : x.postcomp f = mk (Cocycle.ofHom (𝟙 L))) : x = inverseClassOfQuasiIso f := by
  apply (postcomp_bijective_of_quasiIso (K := L) f 0).injective
  rw [hx, inverseClass_postcomp]

@[simp]
theorem inverseClass_id (K : CochainComplex C ℤ) [K.IsKProjective] :
    inverseClassOfQuasiIso (𝟙 K) = mk (Cocycle.ofHom (𝟙 K)) :=
  (inverseClass_unique (𝟙 K) _ (postcomp_id _)).symm

/-- Actual inverse maps of complex isomorphisms represent the constructed inverse class. -/
theorem inverseClass_iso (e : K ≅ L) :
    inverseClassOfQuasiIso e.hom = mk (Cocycle.ofHom e.inv) := by
  symm
  apply inverseClass_unique e.hom
  change (mk (Cocycle.ofHom e.inv)).comp (mk (Cocycle.ofHom e.hom)) rfl = _
  rw [ofHom_comp, e.inv_hom_id]

/-- The inverse of a composite is the reverse composite of the actual inverse classes. -/
theorem inverseClass_comp [M.IsKProjective] (f : K ⟶ L) (g : L ⟶ M)
    [QuasiIso f] [QuasiIso g] :
    inverseClassOfQuasiIso (f ≫ g) =
      (inverseClassOfQuasiIso g).comp (inverseClassOfQuasiIso f) rfl := by
  symm
  apply inverseClass_unique (f ≫ g)
  rw [← postcomp_postcomp, comp_postcomp, inverseClass_postcomp]
  change ((inverseClassOfQuasiIso g).postcomp (𝟙 L)).postcomp g = _
  rw [postcomp_id, inverseClass_postcomp]

/-- Homotopic quasi-isomorphisms have the same actual inverse class. -/
theorem inverseClass_homotopy {f g : K ⟶ L} [QuasiIso f] [QuasiIso g] (h : Homotopy f g) :
    inverseClassOfQuasiIso f = inverseClassOfQuasiIso g := by
  apply (postcomp_bijective_of_quasiIso (K := L) f 0).injective
  rw [inverseClass_postcomp]
  change _ = (inverseClassOfQuasiIso g).comp (mk (Cocycle.ofHom f)) rfl
  rw [mk_ofHom_eq_of_homotopy h]
  exact (inverseClass_comp_hom g).symm

/-- Negation introduces one negative inverse, independent of any characteristic. -/
theorem inverseClass_neg (f : K ⟶ L) [QuasiIso f] :
    inverseClassOfQuasiIso (-f) = -inverseClassOfQuasiIso f := by
  symm
  apply inverseClass_unique (-f)
  rw [postcomp, mk_ofHom_neg]
  change compAddMonoidHom (add_zero 0) (-inverseClassOfQuasiIso f)
    (-mk (Cocycle.ofHom f)) = _
  rw [map_neg, AddMonoidHom.neg_apply, map_neg, neg_neg]
  exact inverseClass_comp_hom f

/-- Actual commuting squares give a naturality law for the constructed inverse classes. -/
theorem inverseClass_square [K'.IsKProjective] [L'.IsKProjective]
    (f : K ⟶ K') (g : L ⟶ L') [QuasiIso f] [QuasiIso g]
    (a : K ⟶ L) (a' : K' ⟶ L') (h : f ≫ a' = a ≫ g) :
    (inverseClassOfQuasiIso f).comp (mk (Cocycle.ofHom a)) rfl =
      (mk (Cocycle.ofHom a')).comp (inverseClassOfQuasiIso g) rfl := by
  apply (postcomp_bijective_of_quasiIso (K := K') g 0).injective
  rw [comp_postcomp, comp_postcomp, inverseClass_postcomp]
  rw [postcomp, ofHom_comp, ← h, ← ofHom_comp]
  rw [← comp_assoc _ _ _ rfl rfl rfl, inverseClass_comp_hom]
  change (mk (Cocycle.ofHom a')).precomp (𝟙 K') =
    (mk (Cocycle.ofHom a')).postcomp (𝟙 L')
  rw [precomp_id, postcomp_id]

end CochainComplex.HomComplex.CohomologyClass
