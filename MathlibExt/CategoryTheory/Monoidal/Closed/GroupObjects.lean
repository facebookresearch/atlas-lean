/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.AdjunctionHomMul
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Groups of generalized elements of internal Homs

For an individually closed `A` in a Cartesian monoidal category, the native
right adjoint `ihom A` has its canonical monoidal structure and transports
internal groups by `Functor.mapGrp`. Currying identifies `A`-elements of a
group with global elements of its transported internal Hom group, as groups.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.MonoidalClosed

open Category MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj CategoryTheory.Obj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- For a closed `A` in a Cartesian monoidal category, the canonical monoidal
structure of its right adjoint `ihom A`. Its product and unit comparisons
are the inverses of the chosen finite-product comparison maps. -/
@[implicit_reducible]
def ihomMonoidal (A : C) [Closed A] : (ihom A).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

local instance (A : C) [Closed A] : (ihom A).Monoidal := ihomMonoidal A

/-- For closed `A`, the native group-object functor `Functor.mapGrp` for
`ihom A`. Its carrier is `[A, G.X]`, with multiplication obtained by the
finite-product comparison followed by `[A, μ[G.X]]`, and inverse `[A, ι[G.X]]`. -/
abbrev ihomGrp (A : C) [Closed A] : Grp C ⥤ Grp C := (ihom A).mapGrp

/-- For closed `A` and an internal group `G`, currying sends the product of
`A`-elements of `G` to the product of the resulting global elements of
`ihomGrp A G`. -/
theorem curry'_mul (A : C) [Closed A] (G : Grp C) (f g : A ⟶ G.X) :
    curry' (f * g) =
      (curry' f : 𝟙_ C ⟶ ((ihomGrp A).obj G).X) * curry' g := by
  let adj := ihom.adjunction A
  have h := adj.homEquiv_mul
    ((ρ_ A).hom ≫ f) ((ρ_ A).hom ≫ g)
  change curry ((ρ_ A).hom ≫ f * ((ρ_ A).hom ≫ g)) = _ at h
  rw [← comp_mul] at h
  exact h

/-- For closed `A` and an internal group `G`, the multiplicative equivalence
`(A ⟶ G.X) ≃* (𝟙_ C ⟶ [A, G.X])`. It is Mathlib's `curryHomEquiv'`, with
multiplication on the target supplied by the canonical native image group. -/
def curryHomMulEquiv (A : C) [Closed A] (G : Grp C) :
    (A ⟶ G.X) ≃* (𝟙_ C ⟶ ((ihomGrp A).obj G).X) where
  toEquiv := curryHomEquiv'
  map_mul' := curry'_mul A G

/-- For closed `A` and internal group `G`, currying its identity-valued
constant element gives the global identity of `ihomGrp A G`. -/
@[simp]
theorem curry'_one (A : C) [Closed A] (G : Grp C) :
    curry' (1 : A ⟶ G.X) = (1 : 𝟙_ C ⟶ ((ihomGrp A).obj G).X) :=
  (curryHomMulEquiv A G).map_one

/-- For closed `A` and internal group `G`, currying the inverse of an
`A`-element is inversion of its global internal-Hom element. -/
@[simp]
theorem curry'_inv (A : C) [Closed A] (G : Grp C) (f : A ⟶ G.X) :
    curry' f⁻¹ = (curry' f : 𝟙_ C ⟶ ((ihomGrp A).obj G).X)⁻¹ :=
  (curryHomMulEquiv A G).map_inv f

/-- For closed `A` and internal group `G`, currying the left difference
`g⁻¹ * f` gives the same left difference of the corresponding global
internal-Hom elements, in this order for noncommutative groups. -/
theorem curry'_inv_mul (A : C) [Closed A] (G : Grp C) (f g : A ⟶ G.X) :
    curry' (g⁻¹ * f) =
      (curry' g : 𝟙_ C ⟶ ((ihomGrp A).obj G).X)⁻¹ * curry' f := by
  rw [curry'_mul, curry'_inv]

end CategoryTheory.MonoidalClosed
