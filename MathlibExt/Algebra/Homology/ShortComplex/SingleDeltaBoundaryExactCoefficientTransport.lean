/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaBoundaryChartNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaExactChartTransport

/-!
# Original all-integer boundary criteria after exact coefficient transport

For actual additive exact E:C→D and genuine original S, use the actual mapped
short exact sequence S.map E. Its native all-integer boundary has lifting,
image/kernel and charted naturality criteria in D. These statements package
only the original maps and native shift comparisons; they assume no map on
Ext for a nonexact coefficient and no expected boundary outcome.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  (E G : C ⥤ D) [E.Additive] [G.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  (P : DerivedCategory D) (n m : ℤ) (hnm : n + 1 = m)

/-- **Exact coefficients retain the actual original all-integer lifting obstruction.**
For genuine S and exact additive E, boundary of x:P→single(E S₃)[n]
vanishes iff x lifts through single(E S.g)[n] from the actual middle object
E S₂. Native exactness of S.map E supplies this criterion without an expected
mapped resolution, projective/injective condition or extra boundary premise.

Source: derived here.
-/
theorem singleDeltaBoundary_mapExact_eq_zero_iff_lift
    (x : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₃))⟦n⟧) :
    singleDeltaBoundary (hS.map_of_exact E) P n m hnm x = 0 ↔
      ∃ y : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₂))⟦n⟧,
        y ≫ ((singleFunctor D 0).map (E.map S.g))⟦n⟧' = x :=
  singleDeltaBoundary_eq_zero_iff_lift (hS.map_of_exact E) P n m hnm x

/-- **Exact coefficients retain the actual original all-integer image/kernel criterion.**
For y:P→single(E S₁)[m], the original mapped first-map composite is zero
iff y is the native boundary of some original third-object x in degree n.
Only the actual exact functor E and genuine S are used; no expected image or
canonical higher-degree comparison is assumed.

Source: derived here.
-/
theorem singleDeltaBoundary_mapExact_image_iff
    (y : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₁))⟦m⟧) :
    y ≫ ((singleFunctor D 0).map (E.map S.f))⟦m⟧' = 0 ↔
      ∃ x : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₃))⟦n⟧,
        singleDeltaBoundary (hS.map_of_exact E) P n m hnm x = y :=
  singleDeltaBoundary_image_iff (hS.map_of_exact E) P n m hnm y

/-- **Original source and coefficient maps give all-integer mapped boundary naturality.**
For φ:S→T and actual τ:E→G, use endpoint aᵢ=Eφᵢ;τTᵢ.
Native triangle naturality of the actual mapped SES gives
boundaryES(x);single(a₁)[m]=boundaryGT(x;single(a₃)[n]). The original
source, coefficient order and all integer-degree shifts are explicit.

Source: derived here.
-/
theorem singleDeltaBoundary_joint_mapExact_naturality (φ : S ⟶ T) (τ : E ⟶ G)
    (x : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₃))⟦n⟧) :
    singleDeltaBoundary (hS.map_of_exact E) P n m hnm x ≫
        ((singleFunctor D 0).map (E.map φ.τ₁ ≫ τ.app T.X₁))⟦m⟧' =
      singleDeltaBoundary (hT.map_of_exact G) P n m hnm
        (x ≫ ((singleFunctor D 0).map (E.map φ.τ₃ ≫ τ.app T.X₃))⟦n⟧') := by
  let θ : S.map E ⟶ T.map G := E.mapShortComplex.map φ ≫ T.mapNatTrans τ
  simpa only [θ, Functor.mapShortComplex, ShortComplex.mapNatTrans,
    ShortComplex.Hom.comp] using
      singleDeltaBoundary_naturality (hS.map_of_exact E) (hT.map_of_exact G)
        P n m hnm θ x

/-- **The exact coefficient-first original route gives the same all-integer boundary square.**
For actual φ and τ, naturality identifies Eφᵢ;τTᵢ with τSᵢ;Gφᵢ.
The same mapped original sequences then satisfy the coefficient-first formula,
without changing their native boundary or introducing an extra sign.

Source: derived here.
-/
theorem singleDeltaBoundary_joint_mapExact_coefficient_first (φ : S ⟶ T) (τ : E ⟶ G)
    (x : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₃))⟦n⟧) :
    singleDeltaBoundary (hS.map_of_exact E) P n m hnm x ≫
        ((singleFunctor D 0).map (τ.app S.X₁ ≫ G.map φ.τ₁))⟦m⟧' =
      singleDeltaBoundary (hT.map_of_exact G) P n m hnm
        (x ≫ ((singleFunctor D 0).map (τ.app S.X₃ ≫ G.map φ.τ₃))⟦n⟧') := by
  rw [← τ.naturality φ.τ₁, ← τ.naturality φ.τ₃]
  exact singleDeltaBoundary_joint_mapExact_naturality E G hS hT P n m hnm φ τ x

/-- **An actual exact coefficient natural isomorphism reflects zero original boundary.**
For e:E≅G and original x:P→single(E S₃)[n], its third-endpoint image
has zero native boundary in S.map G iff x has zero native boundary in S.map E.
The native source/coefficient square has cancellable shifted first component,
so reflection uses the actual e rather than an expected derived comparison.

Source: derived here.
-/
theorem singleDeltaBoundary_mapExact_iso_zero_iff (e : E ≅ G)
    (x : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₃))⟦n⟧) :
    singleDeltaBoundary (hS.map_of_exact G) P n m hnm
        (x ≫ ((singleFunctor D 0).map (e.hom.app S.X₃))⟦n⟧') = 0 ↔
      singleDeltaBoundary (hS.map_of_exact E) P n m hnm x = 0 := by
  have hn := singleDeltaBoundary_joint_mapExact_naturality E G hS hS P n m hnm
    (𝟙 S) e.hom x
  simp only [ShortComplex.Hom.id, E.map_id, Category.id_comp] at hn
  rw [← hn, ← cancel_mono (((singleFunctor D 0).map (e.hom.app S.X₁))⟦m⟧'), zero_comp]

end CategoryTheory.ShortComplex
