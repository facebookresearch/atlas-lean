/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedLowDegree
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferIndependence

/-!
# **Coefficient naturality of Schreier formulas and coinduced lifts**

For a \(G\)-equivariant \(k\)-linear map \(\phi:A\to A\prime\), the
norm and degree-one/two Schreier transfers commute with postcomposition by
\(\phi\). The actual coinduced cochains and cocycles have the same
naturality. These equations describe representatives of the existing
cohomological corestriction, not a second construction of that map.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}
  {A A' : Rep k G}

section FiniteIndex
variable [H.FiniteIndex]

/-- **Coefficient maps commute with the norm.** For a right transversal
\(T\) of \(H\le G\), \([G:H]<\infty\), and \(x\in A\),
\(\phi(N_T^A x)=N_T^{A\prime}(\phi x)\).

Source: derived here.
-/
theorem corestrictionZero_coefficient (φ : A ⟶ A')
    (T : H.RightTransversal) (x : A) :
    φ.hom (corestrictionZero A T x) = corestrictionZero A' T (φ.hom x) := by
  rw [corestrictionZero_apply, corestrictionZero_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => hom_comm_apply φ _ _

/-- **Coefficient maps commute with one-cochain transfer.** For
\(c:H\to A\) and \(g\in G\),
\(\phi(L_T^{1,A}(c)(g))=L_T^{1,A\prime}(\phi\circ c)(g)\).

Source: derived here.
-/
theorem corestrictionCochainOne_coefficient (φ : A ⟶ A')
    (T : H.RightTransversal) (f : H → A) (g : G) :
    φ.hom (corestrictionCochainOne A T f g) =
      corestrictionCochainOne A' T (fun h => φ.hom (f h)) g := by
  rw [corestrictionCochainOne_apply, corestrictionCochainOne_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => hom_comm_apply φ _ _

/-- **Coefficient maps commute with two-cochain transfer.** For
\(z:H\times H\to A\),
\(\phi(L_T^{2,A}(z))=L_T^{2,A\prime}(\phi\circ z)\) at every pair
\((g_1,g_2)\in G^2\).

Source: derived here.
-/
theorem corestrictionCochainTwo_coefficient (φ : A ⟶ A')
    (T : H.RightTransversal) (f : H × H → A) (g₁ g₂ : G) :
    φ.hom (corestrictionCochainTwo A T f (g₁, g₂)) =
      corestrictionCochainTwo A' T (fun h => φ.hom (f h)) (g₁, g₂) := by
  rw [corestrictionCochainTwo_apply, corestrictionCochainTwo_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => hom_comm_apply φ _ _

/-- **Coefficient maps commute with changing the transversal.** For two
right transversals \(T,U\) and a cochain \(c:H\to A\),
\(\phi(B_{T,U}^A(c))=B_{T,U}^{A\prime}(\phi\circ c)\).

Source: derived here.
-/
theorem corestrictionChangeZero_coefficient (φ : A ⟶ A')
    (T U : H.RightTransversal) (f : H → A) :
    φ.hom (corestrictionChangeZero A T U f) =
      corestrictionChangeZero A' T U (fun h => φ.hom (f h)) := by
  rw [corestrictionChangeZero_apply, corestrictionChangeZero_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => hom_comm_apply φ _ _

end FiniteIndex

/-- **The one-cochain lift is coefficient-natural.** In the native
coinduced representation, \(\operatorname{Coind}(\phi)(\widetilde c_A)
=\widetilde{\phi\circ c}_{A\prime}\). No finite-index hypothesis is
needed for this pointwise cochain identity.

Source: derived here.
-/
theorem schreierCoinducedCochainOne_coefficient (φ : A ⟶ A')
    (T : H.RightTransversal) (f : H → A) (g : G) :
    (coindMap H.subtype ((resFunctor H.subtype).map φ)).hom
        (schreierCoinducedCochainOne A T f g) =
      schreierCoinducedCochainOne A' T (fun h => φ.hom (f h)) g := by
  apply Subtype.ext
  funext x
  change φ.hom (A.ρ ((T.2.equiv x).1 : G)
      (f (T.schreierFactor (T.2.equiv x).2 g))) =
    A'.ρ ((T.2.equiv x).1 : G)
      (φ.hom (f (T.schreierFactor (T.2.equiv x).2 g)))
  exact hom_comm_apply φ _ _

/-- **The two-cochain lift is coefficient-natural.** For any right
transversal, \(\operatorname{Coind}(\phi)(\widetilde z_A)
=\widetilde{\phi\circ z}_{A\prime}\) as coinduced vectors at each
\((g_1,g_2)\in G^2\).

Source: derived here.
-/
theorem schreierCoinducedCochainTwo_coefficient (φ : A ⟶ A')
    (T : H.RightTransversal) (f : H × H → A) (g₁ g₂ : G) :
    (coindMap H.subtype ((resFunctor H.subtype).map φ)).hom
        (schreierCoinducedCochainTwo A T f (g₁, g₂)) =
      schreierCoinducedCochainTwo A' T (fun h => φ.hom (f h)) (g₁, g₂) := by
  apply Subtype.ext
  funext x
  change φ.hom (A.ρ ((T.2.equiv x).1 : G)
      (f (T.schreierFactor (T.2.equiv x).2 g₁,
        T.schreierFactor (T.schreierRep (T.2.equiv x).2 g₁) g₂))) =
    A'.ρ ((T.2.equiv x).1 : G)
      (φ.hom (f (T.schreierFactor (T.2.equiv x).2 g₁,
        T.schreierFactor (T.schreierRep (T.2.equiv x).2 g₁) g₂)))
  exact hom_comm_apply φ _ _

/-- **The lifted one-cocycle square commutes.** The native cocycle maps
induced by \(\phi\) and by \(\operatorname{Coind}(\phi)\) commute
with the actual Schreier lift from \(Z^1(H,A|_H)\).

Source: derived here.
-/
theorem schreierCoinducedCocycleOne_coefficient (φ : A ⟶ A')
    (T : H.RightTransversal) (f : cocycles₁ (res H.subtype A)) :
    mapCocycles₁ (MonoidHom.id G)
        (coindMap H.subtype ((resFunctor H.subtype).map φ))
        (schreierCoinducedCocycleOne A T f) =
      schreierCoinducedCocycleOne A' T
        (mapCocycles₁ (MonoidHom.id H) ((resFunctor H.subtype).map φ) f) := by
  apply cocycles₁_ext
  intro g
  simp only [coe_mapCocycles₁]
  change (coindMap H.subtype ((resFunctor H.subtype).map φ)).hom
      (schreierCoinducedCochainOne A T f g) =
    schreierCoinducedCochainOne A' T (fun h => φ.hom (f h)) g
  exact schreierCoinducedCochainOne_coefficient φ T f g

/-- **The lifted two-cocycle square commutes.** The native coefficient
maps commute with the Schreier lift
\(Z^2(H,A|_H)\to Z^2(G,\operatorname{Coind}_H^G(A|_H))\).

Source: derived here.
-/
theorem schreierCoinducedCocycleTwo_coefficient (φ : A ⟶ A')
    (T : H.RightTransversal) (f : cocycles₂ (res H.subtype A)) :
    mapCocycles₂ (MonoidHom.id G)
        (coindMap H.subtype ((resFunctor H.subtype).map φ))
        (schreierCoinducedCocycleTwo A T f) =
      schreierCoinducedCocycleTwo A' T
        (mapCocycles₂ (MonoidHom.id H) ((resFunctor H.subtype).map φ) f) := by
  apply cocycles₂_ext
  intro g₁ g₂
  simp only [coe_mapCocycles₂]
  change (coindMap H.subtype ((resFunctor H.subtype).map φ)).hom
      (schreierCoinducedCochainTwo A T f (g₁, g₂)) =
    schreierCoinducedCochainTwo A' T (fun h => φ.hom (f h)) (g₁, g₂)
  exact schreierCoinducedCochainTwo_coefficient φ T f g₁ g₂

end groupCohomology
