/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalPresentationHomotopyFibres

/-!
**Additive functor transport of principal presentation homotopies.**

For a ring $R$, a pair $(ka,bk)$ defines the boundary chain map between the
two-term presentations of $R/aR$ and $R/bR$. It is the homotopic-to-zero map
of the sole homotopy component $\lambda_k$ from degree zero to degree one.

Every additive functor carries this boundary to the homotopic-to-zero map
of the mapped component. The assertion requires neither exactness of the functor
nor regularity of either scalar. A relative boundary shift therefore preserves
all mapped homology classes whenever that homology exists.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution HomologicalComplex

namespace ModuleCat.RegularElement

universe u v uD vD

variable (R : Type u) [Ring R]

/-- **Boundary presentation map is the homotopic-to-zero component construction.**

For $a,b,k\in R$, the presentation chain map for $(ka,bk)$ equals the
homotopic-to-zero map of the family which is $\lambda_k$ in bidegree $(0,1)$
and zero elsewhere. Its two chain components are $\lambda_{bk}$ and $\lambda_{ka}$.

Source: derived here.
-/
theorem principalPresentation_boundary_eq_nullHomotopicMap (a b k : R) :
    presentationComplexMap (principalPresentationMorphism.{u, v} R a b (k * a) (b * k)
      (principalPresentation_null_condition R a b k)) =
      Homotopy.nullHomotopicMap (principalPresentationHomotopyComponent R a b k) := by
  apply HomologicalComplex.hom_ext
  intro n
  have hc := (principalPresentationNullHomotopy.{u, v} R a b k).comm n
  simpa only [HomologicalComplex.zero_f, add_zero] using hc

/-- **Mapped boundary uses the mapped homotopy component.**

For an additive functor $F$ from right $R$-modules to a preadditive category,
the image of the boundary presentation chain map $(ka,bk)$ is the
homotopic-to-zero map of the family $F(H_{i,j})$, where $H_{0,1}=\lambda_k$
and all other components vanish. No exactness or projectivity-preservation assumption is used.

Source: derived here.
-/
theorem principalPresentation_map_boundary_eq_nullHomotopicMap
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    (F : ModuleCat.{max u v} Rᵐᵒᵖ ⥤ D) [F.Additive] (a b k : R) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (presentationComplexMap (principalPresentationMorphism.{u, v} R a b (k * a) (b * k)
        (principalPresentation_null_condition R a b k))) =
      Homotopy.nullHomotopicMap
        (fun i j => F.map (principalPresentationHomotopyComponent.{u, v} R a b k i j)) := by
  rw [principalPresentation_boundary_eq_nullHomotopicMap]
  exact Homotopy.map_nullHomotopicMap F (principalPresentationHomotopyComponent R a b k)

/-- **Earned homotopy to zero after an additive functor.**

For an additive functor $F$ from right $R$-modules to a preadditive category,
the image of the boundary presentation map $(ka,bk)$ is homotopic to zero.
The homotopy is constructed from the mapped family with sole component $F(\lambda_k)$.

Source: derived here.
-/
def principalPresentationMappedNullHomotopy
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    (F : ModuleCat.{max u v} Rᵐᵒᵖ ⥤ D) [F.Additive] (a b k : R) :
    Homotopy
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (presentationComplexMap (principalPresentationMorphism.{u, v} R a b (k * a) (b * k)
          (principalPresentation_null_condition R a b k)))) 0 := by
  simpa only [Functor.map_zero] using
    F.mapHomotopy (principalPresentationNullHomotopy.{u, v} R a b k)

/-- **Explicit relative homotopy after an additive functor.**

For an additive functor $F$ from right $R$-modules to a preadditive category,
$sa=br$ and $k\in R$, the mapped presentation chain maps of $(r+ka,s+bk)$
and $(r,s)$ are homotopic. Their difference is the mapped boundary $(ka,bk)$.
The construction uses the mapped component $F(\lambda_k)$ and no exactness hypothesis.

Source: derived here.
-/
def principalPresentationMappedGaugeHomotopy
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    (F : ModuleCat.{max u v} Rᵐᵒᵖ ⥤ D) [F.Additive]
    (a b r s k : R) (h : s * a = b * r) :
    Homotopy
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (presentationComplexMap (principalPresentationMorphism.{u, v} R a b
          (r + k * a) (s + b * k)
          (principalPresentation_add_condition R a b r s (k * a) (b * k) h
            (principalPresentation_null_condition R a b k)))))
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (presentationComplexMap (principalPresentationMorphism R a b r s h))) :=
  F.mapHomotopy (principalPresentationGaugeHomotopy R a b r s k h)

/-- **Degree-zero component of the mapped gauge.**

For an additive functor $F$ from right $R$-modules to a preadditive category,
the relative homotopy for the shift $(ka,bk)$ has component $F(\lambda_k)$
from degree zero to degree one. This is the map on the original regular-module component.

Source: derived here.
-/
theorem principalPresentationMappedGaugeHomotopy_hom_zero_one
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    (F : ModuleCat.{max u v} Rᵐᵒᵖ ⥤ D) [F.Additive]
    (a b r s k : R) (h : s * a = b * r) :
    (principalPresentationMappedGaugeHomotopy R F a b r s k h).hom 0 1 =
      F.map (leftMultiplication.{u, v} R k) := by
  change F.map ((principalPresentationGaugeHomotopy.{u, v} R a b r s k h).hom 0 1) = _
  rw [principalPresentationGaugeHomotopy_hom_zero_one]

/-- **All-degree mapped homology is invariant under a boundary shift.**

For an additive functor $F$ from right $R$-modules to an abelian category,
$sa=br$, $k\in R$ and $n\in\mathbb N$, the mapped presentation chain maps
of $(r+ka,s+bk)$ and $(r,s)$ induce equal maps on homology in degree $n$.
The equality follows from the constructed relative homotopy; $F$ need not be exact.

Source: derived here.
-/
theorem principalPresentation_map_homology_gauge
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (F : ModuleCat.{max u v} Rᵐᵒᵖ ⥤ D) [F.Additive]
    (a b r s k : R) (h : s * a = b * r) (n : ℕ) :
    HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (presentationComplexMap (principalPresentationMorphism.{u, v} R a b
          (r + k * a) (s + b * k)
          (principalPresentation_add_condition R a b r s (k * a) (b * k) h
            (principalPresentation_null_condition R a b k))))) n =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (presentationComplexMap (principalPresentationMorphism R a b r s h))) n :=
  (principalPresentationMappedGaugeHomotopy R F a b r s k h).homologyMap_eq n

end ModuleCat.RegularElement
