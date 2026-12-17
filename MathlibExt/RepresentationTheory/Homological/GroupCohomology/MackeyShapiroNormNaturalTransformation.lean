/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.MackeyCoefficientNaturalTransformation

/-!
# **The Mackey coefficient transformation is derived from the actual norm and Shapiro**

The given Shapiro isomorphisms form a natural isomorphism in coefficient
representations. The actual stabilizer counit terms form a natural
transformation before taking cohomology. The Mackey coefficient
transformation is their composite with subgroup restriction and
the original inverse Shapiro components, in every degree.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- **The finite-index counit decisions are classical.** For \(L\le X\),
the relation \(Lx=Ly\) is decidable in classical logic.

Source: derived here.
-/
noncomputable local instance classicalShapiroNormRightRel {X : Type u} [Group X]
    (L : Subgroup X) : DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The original Shapiro components form a natural isomorphism.** For
\(B\in\operatorname{Rep}_k(H)\), its component is the actual
\(H^n(G,\operatorname{Coind}_H^G B)\simeq H^n(H,B)\).

Source: derived here.
-/
def coinductionShapiroNatIso (H : Subgroup G) (n : ℕ) :
    (coindFunctor k H.subtype : Rep.{u} k H ⥤ Rep k G) ⋙ functor k G n ≅ functor k H n :=
  NatIso.ofComponents (fun B => coindIso B n) (fun {B B'} φ => coindIso_hom_naturality φ n)

/-- **The Shapiro natural-isomorphism reader is the original component.**
At \(B\), its homomorphism is \(\operatorname{Sh}_H^n(B)\).

Source: derived here.
-/
@[simp]
theorem coinductionShapiroNatIso_hom_app (H : Subgroup G) (n : ℕ) (B : Rep.{u} k H) :
    (coinductionShapiroNatIso (k := k) H n).hom.app B = (coindIso B n).hom := rfl

/-- **The original stabilizer norm is a coefficient natural transformation.**
Its component \(\mathcal N_t^A\) maps
\((\operatorname{Coind}_H^G A|_H)|_K\to A|_K\).

Source: derived here.
-/
def schreierStabilizerNormNatTrans (K : Subgroup G) [H.FiniteIndex] (t : G) :
    (resFunctor H.subtype : Rep.{u} k G ⥤ Rep k H) ⋙ coindFunctor k H.subtype ⋙
        resFunctor K.subtype ⟶ resFunctor K.subtype where
  app A := schreierStabilizerCounitTerm A K t
  naturality {A A'} φ := schreierStabilizerCounitTerm_naturality φ K t

/-- **The norm natural-transformation reader is the given finite counit term.**
At \(A\), it is exactly \(\mathcal N_t^A\).

Source: derived here.
-/
@[simp]
theorem schreierStabilizerNormNatTrans_app (K : Subgroup G) [H.FiniteIndex]
    (t : G) (A : Rep.{u} k G) :
    (schreierStabilizerNormNatTrans (H := H) K t).app A =
      schreierStabilizerCounitTerm A K t := rfl

/-- **Every Mackey coefficient component is the actual norm/Shapiro composite.**
The equality is
\(\mathcal M_t^A=\operatorname{Sh}_H^{-1};\operatorname{res}_K;H^n(\mathcal N_t^A)\).

Source: derived here.
-/
theorem schreierMackeyTermNatTrans_eq_shapiro_norm_app (K : Subgroup G)
    [H.FiniteIndex] (t : G) (n : ℕ) (A : Rep.{u} k G) :
    (schreierMackeyTermNatTrans (H := H) K t n).app A =
      (whiskerLeft (resFunctor H.subtype) (coinductionShapiroNatIso (k := k) H n).inv).app A ≫
        (whiskerLeft (resFunctor H.subtype ⋙ coindFunctor k H.subtype)
          (resNatTrans K.subtype n)).app A ≫
        (whiskerRight (schreierStabilizerNormNatTrans (H := H) K t) (functor k K n)).app A := by
  exact (schreierStabilizerCounitTerm_cohomology_all A K t n).symm

/-- **Coefficient diagram maps retain the original norm before homology.**
For \(\eta:D\to E\), the actual norm transformation gives the two equal
maps at every coefficient object \(D_i\to E_i\).

Source: derived here.
-/
theorem schreierStabilizerNormNatTrans_diagram {I : Type u} [Category I]
    {D E : I ⥤ Rep.{u} k G} (η : D ⟶ E) (K : Subgroup G) [H.FiniteIndex] (t : G) :
    whiskerRight η (resFunctor H.subtype ⋙ coindFunctor k H.subtype ⋙ resFunctor K.subtype) ≫
        whiskerLeft E (schreierStabilizerNormNatTrans (H := H) K t) =
      whiskerLeft D (schreierStabilizerNormNatTrans K t) ≫ whiskerRight η (resFunctor K.subtype) :=
  (whiskerLeft_comp_whiskerRight η (schreierStabilizerNormNatTrans K t)).symm

end groupCohomology
