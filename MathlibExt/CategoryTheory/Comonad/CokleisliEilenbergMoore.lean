/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Comonad.CokleisliBaseChange

/-!
# Co-Kleisli arrows as maps of cofree coalgebras

For a comonad `G` on an arbitrary category, a co-Kleisli arrow `G X ⟶ Y` determines a unique
coalgebra morphism from the cofree coalgebra on `X` to the cofree coalgebra on `Y`, namely its
transpose under Mathlib's adjunction `G.forget ⊣ G.cofree`. The resulting functor is full and
faithful. If the comultiplication is invertible, every coalgebra is isomorphic to a cofree one
and the functor is an equivalence.

A strong base change intertwines this embedding with coalgebra transport and co-Kleisli
transport along the inverse comparison. The comparison has carrier components `λ_X` and
`inv λ_X`, and it is natural in compatible carrier transformations.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Comonad

open Category

universe v u

variable {C : Type u} [Category.{v} C]

/-- Send `X` to the cofree coalgebra `(G.obj X.of, G.δ.app X.of)` and a co-Kleisli arrow
`f : X ⟶ Y` to the coalgebra morphism with carrier `G.δ.app X.of ≫ G.map f.of`. -/
def cokleisliToCofreeCoalgebra (G : Comonad C) : Cokleisli G ⥤ G.Coalgebra where
  obj X := G.cofree.obj X.of
  map {X Y} f :=
    { f := G.δ.app X.of ≫ G.map f.of
      h := by
        change G.δ.app X.of ≫ G.map (G.δ.app X.of ≫ G.map f.of) =
          (G.δ.app X.of ≫ G.map f.of) ≫ G.δ.app Y.of
        rw [G.map_comp, ← Category.assoc, G.coassoc, Category.assoc, Category.assoc]
        congr 1
        exact (G.δ.naturality f.of).symm }
  map_id X := by
    apply Coalgebra.Hom.ext
    exact G.right_counit X.of
  map_comp {X Y Z} f g := by
    apply Coalgebra.Hom.ext
    exact (Cokleisli.Adjunction.fromCokleisli G).map_comp f g

/-- The carrier of the cofree coalgebra on a co-Kleisli object `X` is `G.obj X.of`. -/
@[simp]
theorem cokleisliToCofreeCoalgebra_obj_A (G : Comonad C) (X : Cokleisli G) :
    ((cokleisliToCofreeCoalgebra G).obj X).A = G.obj X.of := rfl

/-- The carrier map induced by a co-Kleisli arrow `f : X ⟶ Y` is
`G.δ.app X.of ≫ G.map f.of`. -/
@[simp]
theorem cokleisliToCofreeCoalgebra_map_f (G : Comonad C) {X Y : Cokleisli G} (f : X ⟶ Y) :
    ((cokleisliToCofreeCoalgebra G).map f).f = G.δ.app X.of ≫ G.map f.of := rfl

/-- The induced coalgebra morphism is the transpose under the forgetful-cofree adjunction. -/
theorem cokleisliToCofreeCoalgebra_map_eq_homEquiv (G : Comonad C) {X Y : Cokleisli G}
    (f : X ⟶ Y) :
    (cokleisliToCofreeCoalgebra G).map f = G.adj.homEquiv (G.cofree.obj X.of) Y.of f.of := by
  rw [Comonad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Forgetting the coalgebra structure recovers the left adjoint of the co-Kleisli adjunction. -/
@[simp]
theorem cokleisliToCofreeCoalgebra_comp_forget (G : Comonad C) :
    cokleisliToCofreeCoalgebra G ⋙ G.forget = Cokleisli.Adjunction.fromCokleisli G := rfl

/-- `cokleisliToCofreeCoalgebra G` is faithful: a co-Kleisli arrow is determined by its induced
coalgebra morphism. -/
instance cokleisliToCofreeCoalgebra_faithful (G : Comonad C) :
    (cokleisliToCofreeCoalgebra G).Faithful where
  map_injective {X Y} f g h := by
    apply Cokleisli.hom_ext
    exact (G.adj.homEquiv (G.cofree.obj X.of) Y.of).injective
      ((cokleisliToCofreeCoalgebra_map_eq_homEquiv G f).symm.trans
        (h.trans (cokleisliToCofreeCoalgebra_map_eq_homEquiv G g)))

/-- `cokleisliToCofreeCoalgebra G` is full: every coalgebra morphism `g` between the cofree
coalgebras on `X.of` and `Y.of` is induced by the co-Kleisli arrow `g.f ≫ G.ε.app Y.of`. -/
instance cokleisliToCofreeCoalgebra_full (G : Comonad C) :
    (cokleisliToCofreeCoalgebra G).Full where
  map_surjective {X Y} f := by
    refine ⟨⟨(G.adj.homEquiv (G.cofree.obj X.of) Y.of).symm f⟩, ?_⟩
    exact (cokleisliToCofreeCoalgebra_map_eq_homEquiv G _).trans
      ((G.adj.homEquiv (G.cofree.obj X.of) Y.of).apply_symm_apply f)

section Idempotent

variable (G : Comonad C)

/-- For a comonad with invertible comultiplication, the counit is invertible on the carrier of
every coalgebra. -/
instance Coalgebra.counit_isIso [IsIso G.δ] (A : G.Coalgebra) : IsIso (G.ε.app A.A) := by
  rw [← G.isSplitEpi_iff_isIso_counit A.A]
  exact IsSplitEpi.mk' ⟨A.a, A.counit⟩

/-- The coaction of a coalgebra `A` whose counit component `G.ε.app A.A` is invertible is the
inverse of that component. -/
theorem Coalgebra.coaction_eq_inv_counit (A : G.Coalgebra) [IsIso (G.ε.app A.A)] :
    A.a = inv (G.ε.app A.A) :=
  (IsIso.eq_inv_of_inv_hom_id A.counit)

/-- For a comonad with invertible comultiplication, every coalgebra `A` is isomorphic to the
cofree coalgebra on its carrier, by the counit `G.ε.app A.A`. -/
instance cokleisliToCofreeCoalgebra_essSurj [IsIso G.δ] :
    (cokleisliToCofreeCoalgebra G).EssSurj where
  mem_essImage A := by
    let e : G.obj A.A ≅ A.A := asIso (G.ε.app A.A)
    refine ⟨Cokleisli.mk G A.A, ⟨Coalgebra.isoMk e ?_⟩⟩
    change G.δ.app A.A ≫ G.map (G.ε.app A.A) = G.ε.app A.A ≫ A.a
    rw [G.right_counit, Coalgebra.coaction_eq_inv_counit G A, IsIso.hom_inv_id]

/-- For a comonad with invertible comultiplication, the co-Kleisli category is equivalent to the
category of coalgebras through `cokleisliToCofreeCoalgebra G`. -/
def cokleisliEquivalenceCoalgebra [IsIso G.δ] : Cokleisli G ≌ G.Coalgebra :=
  have : (cokleisliToCofreeCoalgebra G).IsEquivalence := { }
  (cokleisliToCofreeCoalgebra G).asEquivalence

end Idempotent

namespace StrongCoEMBaseChange

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {G : Comonad C} {H : Comonad D} {F : C ⥤ D}

/-- For a strong base change with comparison `λ`, the isomorphism
`cokleisliToCofreeCoalgebra G ⋙ M.lift ≅ M.toCokleisliBaseChange.functor ⋙
cokleisliToCofreeCoalgebra H`, with carrier component `λ_(X.of)` at `X` and inverse carrier
component `inv λ_(X.of)`. -/
def cokleisliToCofreeCoalgebraIso (M : StrongCoEMBaseChange G H F) :
    cokleisliToCofreeCoalgebra G ⋙ M.lift ≅
      M.toCokleisliBaseChange.functor ⋙ cokleisliToCofreeCoalgebra H :=
  NatIso.ofComponents (fun X => M.cofreeIso.app X.of) (by
    intro X Y f
    apply Coalgebra.Hom.ext
    exact M.fromCokleisliIso.inv.naturality f)

/-- The forward comparison has carrier `λ_(X.of)` at `X`. -/
@[simp]
theorem cokleisliToCofreeCoalgebraIso_hom_f (M : StrongCoEMBaseChange G H F) (X : Cokleisli G) :
    (M.cokleisliToCofreeCoalgebraIso.hom.app X).f = M.comparison.app X.of := rfl

/-- The inverse comparison has carrier `inv λ_(X.of)` at `X`. -/
@[simp]
theorem cokleisliToCofreeCoalgebraIso_inv_f (M : StrongCoEMBaseChange G H F) (X : Cokleisli G) :
    (M.cokleisliToCofreeCoalgebraIso.inv.app X).f = M.comparisonIso.inv.app X.of := rfl

variable {F₁ F₂ : C ⥤ D}

/-- The comparison is natural in compatible carrier transformations: whiskering the induced
co-Kleisli transformation after the comparison of `M` equals whiskering the coalgebra lift
before the comparison of `N`. -/
theorem cokleisliToCofreeCoalgebraIso_naturality {M : StrongCoEMBaseChange G H F₁}
    {N : StrongCoEMBaseChange G H F₂}
    (α : CoEMBaseChange.TwoCell M.toCoEMBaseChange N.toCoEMBaseChange) :
    M.cokleisliToCofreeCoalgebraIso.hom ≫
        Functor.whiskerRight (toCokleisliTwoCell α).natTrans (cokleisliToCofreeCoalgebra H) =
      (cokleisliToCofreeCoalgebra G).whiskerLeft α.lift ≫
        N.cokleisliToCofreeCoalgebraIso.hom := by
  ext X
  change M.comparison.app X.of ≫ (H.δ.app (F₁.obj X.of) ≫
      H.map (H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of)) =
    α.carrier.app (G.obj X.of) ≫ N.comparison.app X.of
  rw [H.map_comp, Comonad.right_counit_assoc]
  exact α.compatibility_app X.of

end StrongCoEMBaseChange

end CategoryTheory.Comonad
