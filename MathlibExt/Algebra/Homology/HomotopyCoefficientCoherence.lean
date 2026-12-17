/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Homotopy

/-!
# Actual homotopy coherence for coefficient natural transformations

Additive functors map native homotopies. An arbitrary natural transformation gives
maps of the actual complexes; its two composites of a mapped homotopy have
propositionally equal endpoints. Native equality homotopies align those endpoints
and retain the original naturality equation on every homotopy component.
No invertibility, homology vanishing or model comparison is assumed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace CategoryTheory.Functor

universe uI uC vC uD vD uE vE

variable {I : Type uI} (c : ComplexShape I)
    {C : Type uC} [Category.{vC} C] [Preadditive C]
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    {E : Type uE} [Category.{vE} E] [Preadditive E]
    {K L : HomologicalComplex C c} {f g : K ⟶ L}

/-- **Identity functors retain the entire actual homotopy.**

For native \(h:f\simeq g\), the mapped components and endpoints are the original
ones.

Source: derived here.
-/
theorem mapHomotopy_identity (h : Homotopy f g) :
    (𝟭 C).mapHomotopy h = h := by
  ext i j
  rfl

/-- **Composed additive functors retain the same mapped homotopy.**

For \(F:C\to D\), \(G:D\to E\), both actual homotopies have components
\(G(F(h_{ij}))\). All three category universes are independent.

Source: derived here.
-/
theorem mapHomotopy_composition (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (h : Homotopy f g) :
    (F ⋙ G).mapHomotopy h = G.mapHomotopy (F.mapHomotopy h) := by
  ext i j
  rfl

/-- **Additive functors preserve actual homotopy concatenation.**

The native transitivity operation adds components. For \(h:f\simeq g\) and
\(k:g\simeq e\), additivity gives \(F(h+k)=F(h)+F(k)\).

Source: derived here.
-/
theorem mapHomotopy_transitivity (F : C ⥤ D) [F.Additive]
    {e : K ⟶ L} (h : Homotopy f g) (k : Homotopy g e) :
    F.mapHomotopy (h.trans k) = (F.mapHomotopy h).trans (F.mapHomotopy k) := by
  ext i j
  change F.map (h.hom i j + k.hom i j) = F.map (h.hom i j) + F.map (k.hom i j)
  exact F.map_add _ _

/-- **Mapped equality homotopies retain their original zero components.**

For \(e:f=g\), native endpoint equality is mapped by the actual complex functor.

Source: derived here.
-/
theorem mapHomotopy_equality (F : C ⥤ D) [F.Additive] (e : f = g) :
    F.mapHomotopy (Homotopy.ofEq e) =
      Homotopy.ofEq (congrArg (F.mapHomologicalComplex c).map e) := by
  ext i j
  change F.map (0 : K.X i ⟶ L.X j) = 0
  exact F.map_zero

/-- **Arbitrary coefficient transformations preserve actual homotopy witnesses.**

Let additive \(F,G:C\to D\), \(\eta:F\to G\), and \(h:f\simeq g\) be given.
The homotopy \(F(h)\) followed by \(\eta_L\) equals \(\eta_K\) followed by
\(G(h)\), after native naturality equalities align the endpoints. Equality
homotopies contribute zero components, so the component equation is exactly
\(F(h_{ij})\eta_{L_j}=\eta_{K_i}G(h_{ij})\). No isomorphism condition on \(\eta\)
or zero-homology condition is required.

Source: derived here.
-/
theorem mapHomotopy_coefficient_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (η : F ⟶ G) (h : Homotopy f g) :
    (F.mapHomotopy h).compRight ((NatTrans.mapHomologicalComplex η c).app L) =
      ((Homotopy.ofEq ((NatTrans.mapHomologicalComplex η c).naturality f)).trans
        ((G.mapHomotopy h).compLeft ((NatTrans.mapHomologicalComplex η c).app K))).trans
          (Homotopy.ofEq ((NatTrans.mapHomologicalComplex η c).naturality g).symm) := by
  ext i j
  change F.map (h.hom i j) ≫ η.app (L.X j) =
    (0 + η.app (K.X i) ≫ G.map (h.hom i j)) + 0
  simp only [zero_add, add_zero]
  exact η.naturality (h.hom i j)

end CategoryTheory.Functor

