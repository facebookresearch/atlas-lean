/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CompletedFilteredPrismaticTensors

/-!
# Naturality of finite prismatic completion maps

At every integer weight the maps `finiteCompletionMap` give a morphism from the raw twist tower
in degree zero to the resolved tower of sheafified twists. Its transition square is the composite
of the naturality squares for the inverse sheafification counit and the resolution unit.

Source for the filtered prismatic setting: Bhatt–Morrow–Scholze, *Topological Hochschild homology
and integral p-adic Hodge theory*, arXiv:1802.03261v2, Theorem 1.12(3), footnote 3 and
§§5.1, 7.3–7.4; Bhatt–Scholze, *Prisms and Prismatic Cohomology*, arXiv:1905.08229v4, §§12–15.
-/

public noncomputable section
namespace MathlibExt.AlgebraicGeometry.CompletedFilteredPrismaticTensors

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry AbsolutePrismaticBasis PrismaticFilteredTwists
open SyntomicNearbyComparisons CompletedFilteredPrismaticTensors
open MathlibExt (FunctorialKInjective)

attribute [local instance] HasDerivedCategory.standard

/-- For a prime $p$, a quasisyntomic ring `A` with chosen initial prisms `D`, a zero reduction `Z`,
a twist tower `T` and a functorial K-injective resolution `R` of sheaves on its site: for every
weight $i$ and level $n$, the finite completion maps (from the level-$n$ twist sheaf of weight $i$
in degree zero to the K-injective resolution of its sheafification: the inverse of the
sheafification counit followed by the unit of `R`) commute with the transition maps from level
$n + 1$ to level $n$. -/
public theorem finiteCompletionMaps
    (p : ℕ) [Fact p.Prime] (A : QuasiSyntomicPrismSites.Ring p)
    (D : ∀ B : Basis p A, InitialLift p (ring p B))
    (Z : ZeroReduction p A D) (T : TwistTower p A D Z)
    (R : FunctorialKInjective (PrismaticNygaardCohomology.Sheaves p A)) :
    CompletionMaps p A D Z T R where
  commutes i n := by
    let C := HomologicalComplex.single (Sheaves p A) (.up ℤ) 0
    let S := presheafToSheaf (topology p A) (ModuleCat.{1} ℤ)
    let v := (asIso ((sheafificationAdjunction (topology p A) (ModuleCat.{1} ℤ)).counit)).inv
    let t := T.finiteSheafTransition n i
    let W := wordTower p A D Z T i
    have hv : t ≫ v.app (T.finiteSheaf n i) =
        v.app (T.finiteSheaf (n + 1) i) ≫ S.map t.hom := v.naturality t
    have hs : C.map t ≫ C.map (v.app (T.finiteSheaf n i)) =
        C.map (v.app (T.finiteSheaf (n + 1) i)) ≫ W.step n := by
      change C.map t ≫ C.map _ = C.map _ ≫ C.map (S.map t.hom)
      rw [← C.map_comp, ← C.map_comp]
      exact congrArg C.map hv
    have hu : W.step n ≫ R.unit.app (W.level n) =
        R.unit.app (W.level (n + 1)) ≫ R.functor.map (W.step n) :=
      R.unit.naturality (W.step n)
    change C.map t ≫ C.map (v.app (T.finiteSheaf n i)) ≫ R.unit.app (W.level n) =
      (C.map (v.app (T.finiteSheaf (n + 1) i)) ≫ R.unit.app (W.level (n + 1))) ≫
        R.functor.map (W.step n)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ R.unit.app (W.level n)) hs).trans
        ((Category.assoc _ _ _).trans ((congrArg (C.map (v.app (T.finiteSheaf (n + 1) i)) ≫ ·)
          hu).trans (Category.assoc _ _ _).symm)))

end MathlibExt.AlgebraicGeometry.CompletedFilteredPrismaticTensors
