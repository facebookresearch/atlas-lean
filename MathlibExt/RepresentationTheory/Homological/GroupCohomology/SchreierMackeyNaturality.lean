/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitStabilizerComparison

/-!
# **Coefficient and representative naturality of the Mackey terms**

The stabilizer counit term commutes with arbitrary coefficient morphisms.
Its value depends only on the original double-coset label, as proved from
the orbit reader. In degrees zero, one and two, the corresponding full
Mackey term is therefore independent of the representative as well.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- **Right-coset relations have classical decisions.** For a subgroup
\(L\le X\), the relation \(Lx=Ly\) is decidable in classical logic.

Source: derived here.
-/
noncomputable local instance classicalMackeyNaturalityRightRel {X : Type u} [Group X]
    (L : Subgroup X) : DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The stabilizer counit term is coefficient-natural.** For
\(\phi:A\to A'\),
\(\operatorname{Coind}_H^G(\phi|_H)|_K;\mathcal N_t^{A'}
=\mathcal N_t^A;\phi|_K\).

Source: derived here.
-/
theorem schreierStabilizerCounitTerm_naturality {A A' : Rep k G} (φ : A ⟶ A')
    (K : Subgroup G) [H.FiniteIndex] (t : G) :
    (resFunctor K.subtype).map (coindMap H.subtype ((resFunctor H.subtype).map φ)) ≫
        schreierStabilizerCounitTerm A' K t =
      schreierStabilizerCounitTerm A K t ≫ (resFunctor K.subtype).map φ := by
  let J := Subgroup.schreierStabilizer H K t
  have hτ := schreierCoinducedStabilizerMap_naturality ((resFunctor H.subtype).map φ) K t
  have hψ : coindMap J.subtype
      ((resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map
        ((resFunctor H.subtype).map φ)) ≫
        coindMap J.subtype (schreierStabilizerCoefficient A' K t) =
      coindMap J.subtype (schreierStabilizerCoefficient A K t) ≫
        coindMap J.subtype ((resFunctor J.subtype).map ((resFunctor K.subtype).map φ)) := by
    change (coindFunctor k J.subtype).map _ ≫ (coindFunctor k J.subtype).map _ =
      (coindFunctor k J.subtype).map _ ≫ (coindFunctor k J.subtype).map _
    rw [← Functor.map_comp, ← Functor.map_comp, schreierStabilizerCoefficient_naturality]
  have hε := (coindResAdjunction k J).counit.naturality ((resFunctor K.subtype).map φ)
  change (resFunctor K.subtype).map (coindMap H.subtype ((resFunctor H.subtype).map φ)) ≫
      schreierCoinducedStabilizerMap (res H.subtype A') K t ≫
      coindMap J.subtype (schreierStabilizerCoefficient A' K t) ≫
      (coindResAdjunction k J).counit.app (res K.subtype A') =
    schreierCoinducedStabilizerMap (res H.subtype A) K t ≫
      coindMap J.subtype (schreierStabilizerCoefficient A K t) ≫
      (coindResAdjunction k J).counit.app (res K.subtype A) ≫ (resFunctor K.subtype).map φ
  calc
    _ = schreierCoinducedStabilizerMap (res H.subtype A) K t ≫
        coindMap J.subtype ((resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map
          ((resFunctor H.subtype).map φ)) ≫
        coindMap J.subtype (schreierStabilizerCoefficient A' K t) ≫
        (coindResAdjunction k J).counit.app (res K.subtype A') := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫
        coindMap J.subtype (schreierStabilizerCoefficient A' K t) ≫
        (coindResAdjunction k J).counit.app (res K.subtype A')) hτ
    _ = schreierCoinducedStabilizerMap (res H.subtype A) K t ≫
        coindMap J.subtype (schreierStabilizerCoefficient A K t) ≫
        coindMap J.subtype ((resFunctor J.subtype).map ((resFunctor K.subtype).map φ)) ≫
        (coindResAdjunction k J).counit.app (res K.subtype A') := by
      simpa only [Category.assoc] using congrArg (fun f =>
        schreierCoinducedStabilizerMap (res H.subtype A) K t ≫ f ≫
        (coindResAdjunction k J).counit.app (res K.subtype A')) hψ
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun f =>
        schreierCoinducedStabilizerMap (res H.subtype A) K t ≫
        coindMap J.subtype (schreierStabilizerCoefficient A K t) ≫ f) hε

/-- **The counit term depends only on the original double coset.** If
\(HtK=HuK\), the given stabilizer transversals yield
\(\mathcal N_t=\mathcal N_u\) as \(K\)-representation morphisms.

Source: derived here.
-/
theorem schreierStabilizerCounitTerm_doubleCoset {A : Rep k G} (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (t u : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal)
    (U : (Subgroup.schreierStabilizer H K (u : G)).RightTransversal)
    (htu : DoubleCoset.mk H K (t : G) = DoubleCoset.mk H K (u : G)) :
    schreierStabilizerCounitTerm A K (t : G) = schreierStabilizerCounitTerm A K (u : G) := by
  have hω : (Quotient.mk'' t : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) =
      Quotient.mk'' u := (T.schreierDoubleCosetChart K).injective htu
  ext f
  rw [schreierStabilizerCounitTerm_apply A K T t S,
    schreierStabilizerCounitTerm_apply A K T u U]
  simp only [hω]

/-- **The full low-degree Mackey term is independent of its representative.**
For \(n\le2\) and \(HtK=HuK\),
\(H^n(c_t,\psi_t);\operatorname{cor}_{J_t}^K
=H^n(c_u,\psi_u);\operatorname{cor}_{J_u}^K\).

Source: derived here.
-/
theorem schreierMackeyTerm_doubleCoset (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (t u : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal)
    (U : (Subgroup.schreierStabilizer H K (u : G)).RightTransversal)
    (htu : DoubleCoset.mk H K (t : G) = DoubleCoset.mk H K (u : G))
    (n : ℕ) (hn : n ≤ 2) :
    map (Subgroup.schreierStabilizerConjHom H K (t : G))
        (schreierStabilizerCoefficient A K (t : G)) n ≫
      cor (Subgroup.schreierStabilizer H K (t : G)) (res K.subtype A) n =
    map (Subgroup.schreierStabilizerConjHom H K (u : G))
        (schreierStabilizerCoefficient A K (u : G)) n ≫
      cor (Subgroup.schreierStabilizer H K (u : G)) (res K.subtype A) n := by
  rw [← schreierStabilizerCounitTerm_cohomology_lowDegree A K (t : G) n hn,
    ← schreierStabilizerCounitTerm_cohomology_lowDegree A K (u : G) n hn,
    schreierStabilizerCounitTerm_doubleCoset K T t u S U htu]

end groupCohomology
