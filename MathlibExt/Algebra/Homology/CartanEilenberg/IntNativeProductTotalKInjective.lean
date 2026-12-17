/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexDegreewiseLimits
public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimitCone
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntFinitePrefixKInjective

/-!
# K-injective product totals of integer Cartan-Eilenberg resolutions

Let \(C\) be abelian, \(A\) an integer cochain complex, and \(Q\) a Cartan-Eilenberg resolution of
\(A^{\mathrm{op}}\) in \(C^{\mathrm{op}}\). Assume the total of its bicomplex \(K\) exists. Write
\(T(K)=(K.\mathrm{total})^{\mathrm{unop}}\).

The finite-prefix quotients of \(T(K)\) are K-injective. Their successor maps split in each degree, and their
projections exhibit \(T(K)\) as their inverse limit. Consequently \(T(K)\) is K-injective. The complex \(A\) may be
unbounded; the existence condition concerns the total of this bicomplex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ Opposite

universe u v

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : CochainComplex C ℤ} (Q : CartanEilenbergResolutionInt A.op)
  [Q.bicomplex.HasTotal (.down ℤ)]

/--
For an integer Cartan-Eilenberg resolution \(Q\) of \(A^{\mathrm{op}}\) in an abelian opposite category, the
cochain complex \(T(Q.\mathrm{bicomplex})\) is K-injective whenever that total exists.
-/
theorem oppositeProductTotal_isKInjective : Q.bicomplex.oppositeTotalComplex.IsKInjective := by
  let π := ProductTotalPrefix.projection Q.bicomplex
  let hπ := ProductTotalPrefix.projection_π Q.bicomplex
  exact CochainComplex.isKInjective_of_degreewise_limitCone
    (ProductTotalPrefix.tower Q.bicomplex π hπ Q.vanishes)
    (ProductTotalPrefix.totalCone Q.bicomplex π hπ Q.vanishes)
    (ProductTotalPrefix.degreeConeIsLimit Q.bicomplex π hπ Q.vanishes)
    (fun p => Q.productPrefix_isKInjective π hπ p)
    (fun p n => ProductTotalPrefix.transitionSection
      Q.bicomplex π hπ Q.vanishes p (p + 1) n)
    (fun p n => by
      change ProductTotalPrefix.transitionSection Q.bicomplex π hπ Q.vanishes p (p + 1) n ≫
          (ProductTotalPrefix.transition Q.bicomplex π hπ Q.vanishes (Nat.le_succ p)).f n = 𝟙 _
      exact ProductTotalPrefix.transitionSection_transition Q.bicomplex π hπ Q.vanishes
        (Nat.le_succ p) n)

end CategoryTheory.CartanEilenbergResolutionInt
