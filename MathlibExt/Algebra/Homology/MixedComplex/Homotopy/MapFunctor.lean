/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Homotopy
public import MathlibExt.Algebra.Homology.MixedComplex.Homotopy.Quotient
public import MathlibExt.Algebra.Homology.MixedComplex.MapFunctor
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor

/-!
# Additive and coefficient transport of mixed homotopies

An additive functor takes a mixed homotopy to a mixed homotopy: it preserves the
chain equation and the sum hB + Bh. Natural transformations commute with every
homotopy component, including components of nonzero degree.

Tensoring with an arbitrary coefficient module is one instance. The pure-tensor
formula retains the coefficient and applies the original homotopy to the complex
factor. The coefficient and complex universes are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe uC uD vC vD uR vM wK

namespace MixedComplex.Homotopy

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {M N : MixedComplex C} {f g k : M ⟶ N}

/-- The native mapped chain homotopy retains cancellation with the mapped B operators. -/
@[implicit_reducible]
def map (h : MixedComplex.Homotopy f g) (F : C ⥤ D) [F.Additive] :
    MixedComplex.Homotopy (F.mapMixedComplex.map f) (F.mapMixedComplex.map g) where
  underlying := F.mapHomotopy h.underlying
  anticomm n := by
    change F.map (h.underlying.hom n (n + 1)) ≫ F.map (N.B (n + 1)) +
      F.map (M.B n) ≫ F.map (h.underlying.hom (n + 1) (n + 2)) = 0
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, h.anticomm, F.map_zero]

/-- Every mapped homotopy component is the image of the actual original component. -/
@[simp]
theorem map_hom (h : MixedComplex.Homotopy f g) (F : C ⥤ D) [F.Additive]
    (i j : ℕ) :
    (h.map F).underlying.hom i j = F.map (h.underlying.hom i j) :=
  rfl

/-- Additive transport commutes with symmetry of mixed homotopies. -/
theorem map_symm (h : MixedComplex.Homotopy f g) (F : C ⥤ D) [F.Additive] :
    h.symm.map F = (h.map F).symm := by
  ext i j
  exact F.map_neg

/-- Additive transport commutes with composition of successive mixed homotopies. -/
theorem map_trans (h : MixedComplex.Homotopy f g) (h' : MixedComplex.Homotopy g k)
    (F : C ⥤ D) [F.Additive] :
    (h.trans h').map F = (h.map F).trans (h'.map F) := by
  ext i j
  exact F.map_add

/-- Naturality acts on the original homotopy components themselves, rather than
only on the induced degree-zero maps. -/
theorem map_naturality (h : MixedComplex.Homotopy f g)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) (i j : ℕ) :
    (α.mapMixedComplex.app M).underlying.f i ≫ (h.map G).underlying.hom i j =
      (h.map F).underlying.hom i j ≫ (α.mapMixedComplex.app N).underlying.f j :=
  (α.naturality (h.underlying.hom i j)).symm

end MixedComplex.Homotopy

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- An additive functor descends on mixed-homotopy classes through its actual
mapped B-compatible homotopies. -/
def Functor.mapMixedHomotopyCategory (F : C ⥤ D) [F.Additive] :
    MixedComplex.HomotopyCategory C ⥤ MixedComplex.HomotopyCategory D :=
  CategoryTheory.Quotient.lift (MixedComplex.homotopyRel C)
    (F.mapMixedComplex ⋙ MixedComplex.homotopyQuotient D)
    (by
      rintro M N f g ⟨h⟩
      exact CategoryTheory.Quotient.sound (MixedComplex.homotopyRel D) ⟨h.map F⟩)

/-- The descended functor retains the mixed map induced by the original
additive functor. -/
theorem Functor.mapMixedHomotopyCategory_map_quotient (F : C ⥤ D) [F.Additive]
    {M N : MixedComplex C} (f : M ⟶ N) :
    F.mapMixedHomotopyCategory.map ((MixedComplex.homotopyQuotient C).map f) =
      (MixedComplex.homotopyQuotient D).map (F.mapMixedComplex.map f) :=
  rfl

end CategoryTheory

namespace MixedComplex.HomotopyEquiv

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {M N : MixedComplex C}

/-- Additive functors preserve a mixed equivalence through its actual mapped
inverse homotopies; exactness of the functor is unnecessary. -/
def map (e : MixedComplex.HomotopyEquiv M N) (F : C ⥤ D) [F.Additive] :
    MixedComplex.HomotopyEquiv (F.mapMixedComplex.obj M) (F.mapMixedComplex.obj N) where
  hom := F.mapMixedComplex.map e.hom
  inv := F.mapMixedComplex.map e.inv
  homotopyHomInvId :=
    (MixedComplex.Homotopy.ofEq (F.mapMixedComplex.map_comp e.hom e.inv).symm).trans
      ((e.homotopyHomInvId.map F).trans
        (MixedComplex.Homotopy.ofEq (F.mapMixedComplex.map_id M)))
  homotopyInvHomId :=
    (MixedComplex.Homotopy.ofEq (F.mapMixedComplex.map_comp e.inv e.hom).symm).trans
      ((e.homotopyInvHomId.map F).trans
        (MixedComplex.Homotopy.ofEq (F.mapMixedComplex.map_id N)))

end MixedComplex.HomotopyEquiv

namespace MixedComplex.Homotopy

variable {R : Type uR} [CommRing R]
  {L L' : ModuleCat.{vM} R} {M N : MixedComplex (ModuleCat.{wK} R)}
  {f g : M ⟶ N}

/-- Tensoring a homotopy acts on its complex factor in every pair of degrees,
for an arbitrary coefficient module. -/
theorem tensor_hom_tmul (h : MixedComplex.Homotopy f g) (L : ModuleCat.{vM} R)
    (i j : ℕ) (m : L) (x : M.underlying.X i) :
    (((h.map ((ModuleCat.tensorBifunctorAt R).obj L)).underlying.hom i j).hom)
        (m ⊗ₜ[R] x) =
      m ⊗ₜ[R] (h.underlying.hom i j).hom x := by
  change TensorProduct.map LinearMap.id (h.underlying.hom i j).hom
    (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

/-- A coefficient transformation commutes with the transported homotopy. -/
theorem tensor_coefficient_naturality (h : MixedComplex.Homotopy f g)
    (a : L ⟶ L') (i j : ℕ) :
    ((((ModuleCat.tensorBifunctorAt R).map a).mapMixedComplex.app M).underlying.f i) ≫
        (h.map ((ModuleCat.tensorBifunctorAt R).obj L')).underlying.hom i j =
      (h.map ((ModuleCat.tensorBifunctorAt R).obj L)).underlying.hom i j ≫
        ((((ModuleCat.tensorBifunctorAt R).map a).mapMixedComplex.app N).underlying.f j) :=
  h.map_naturality ((ModuleCat.tensorBifunctorAt R).map a) i j

end MixedComplex.Homotopy
