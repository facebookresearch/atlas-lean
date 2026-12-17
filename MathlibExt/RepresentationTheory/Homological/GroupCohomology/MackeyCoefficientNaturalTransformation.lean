/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierMackeyAllDegrees
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierMackeyNaturality

/-!
# **All-degree Mackey terms as natural transformations in coefficients**

Fix \(H,K\le G\), \([G:H]<\infty\), and \(t\in G\). The actual
Mackey term \(H^n(c_t,\rho(t^{-1}));\operatorname{cor}_{J_t}^K\)
is natural in \(A\in\operatorname{Rep}_k(G)\), in every degree.
It therefore gives a natural transformation between the original
coefficient cohomology functors for \(H\) and \(K\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- **The right-coset decisions used by the given corestrictions are classical.**
For \(L\le X\), the relation \(Lx=Ly\) is decidable in classical logic.

Source: derived here.
-/
noncomputable local instance classicalCoefficientRightRel {X : Type u} [Group X]
    (L : Subgroup X) : DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The conjugation/coefficient maps give an actual cohomology square.**
For \(\phi:A\to A'\),
\(H^n(\phi|_H);H^n(c_t,\psi_t^{A'})
=H^n(c_t,\psi_t^A);H^n(\phi|_{J_t})\).

Source: derived here.
-/
theorem schreierStabilizerCoefficient_cohomology_naturality
    {A A' : Rep.{u} k G} (φ : A ⟶ A') (K : Subgroup G) (t : G) (n : ℕ) :
    map (MonoidHom.id H) ((resFunctor H.subtype).map φ) n ≫
        map (Subgroup.schreierStabilizerConjHom H K t)
          (schreierStabilizerCoefficient A' K t) n =
      map (Subgroup.schreierStabilizerConjHom H K t)
        (schreierStabilizerCoefficient A K t) n ≫
          map (MonoidHom.id (Subgroup.schreierStabilizer H K t))
            ((resFunctor (Subgroup.schreierStabilizer H K t).subtype).map
              ((resFunctor K.subtype).map φ)) n := by
  rw [← map_comp, ← map_comp]
  change map (Subgroup.schreierStabilizerConjHom H K t)
      ((resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map
        ((resFunctor H.subtype).map φ) ≫ schreierStabilizerCoefficient A' K t) n =
    map (Subgroup.schreierStabilizerConjHom H K t)
      (schreierStabilizerCoefficient A K t ≫
        (resFunctor (Subgroup.schreierStabilizer H K t).subtype).map
          ((resFunctor K.subtype).map φ)) n
  rw [schreierStabilizerCoefficient_naturality]

/-- **The full actual Mackey term is coefficient-natural in every degree.**
The equality is \(H^n(\phi|_H);\mathcal M_t^{A'}
=\mathcal M_t^A;H^n(\phi|_K)\), for the original terms.

Source: derived here.
-/
theorem schreierMackeyTerm_coefficient_naturality
    {A A' : Rep.{u} k G} (φ : A ⟶ A') (K : Subgroup G) [H.FiniteIndex]
    (t : G) (n : ℕ) :
    map (MonoidHom.id H) ((resFunctor H.subtype).map φ) n ≫
        map (Subgroup.schreierStabilizerConjHom H K t)
          (schreierStabilizerCoefficient A' K t) n ≫
            cor (Subgroup.schreierStabilizer H K t) (res K.subtype A') n =
      map (Subgroup.schreierStabilizerConjHom H K t)
        (schreierStabilizerCoefficient A K t) n ≫
          cor (Subgroup.schreierStabilizer H K t) (res K.subtype A) n ≫
            map (MonoidHom.id K) ((resFunctor K.subtype).map φ) n := by
  rw [← Category.assoc, schreierStabilizerCoefficient_cohomology_naturality,
    Category.assoc, cor_naturality]

/-- **Each original Mackey term is a natural transformation of coefficient functors.**
For fixed \(t,n\), its component at \(A\) is
\(H^n(c_t,\rho(t^{-1}));\operatorname{cor}_{J_t}^K\).

Source: derived here.
-/
def schreierMackeyTermNatTrans (K : Subgroup G) [H.FiniteIndex] (t : G) (n : ℕ) :
    (resFunctor H.subtype : Rep.{u} k G ⥤ Rep k H) ⋙ functor k H n ⟶
      (resFunctor K.subtype : Rep.{u} k G ⥤ Rep k K) ⋙ functor k K n where
  app A := map (Subgroup.schreierStabilizerConjHom H K t)
    (schreierStabilizerCoefficient A K t) n ≫
      cor (Subgroup.schreierStabilizer H K t) (res K.subtype A) n
  naturality {A A'} φ := schreierMackeyTerm_coefficient_naturality φ K t n

/-- **The natural-transformation reader is the original term.** Its component
at \(A\) is exactly \(\mathcal M_t^A\), in every degree \(n\).

Source: derived here.
-/
@[simp]
theorem schreierMackeyTermNatTrans_app (K : Subgroup G) [H.FiniteIndex]
    (t : G) (n : ℕ) (A : Rep.{u} k G) :
    (schreierMackeyTermNatTrans (H := H) K t n).app A =
      map (Subgroup.schreierStabilizerConjHom H K t)
        (schreierStabilizerCoefficient A K t) n ≫
          cor (Subgroup.schreierStabilizer H K t) (res K.subtype A) n := rfl

end groupCohomology
