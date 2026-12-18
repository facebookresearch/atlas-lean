/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaBoundaryKernelQuotient

/-!
# Actual source-square transport of native boundary kernels and quotient classes

An actual map φ:S→T of genuine short exact sequences intertwines the native
all-integer boundaries. Its original third and first maps therefore preserve
the actual liftable subgroup and boundary image. The induced quotient map
retains the original class representatives, and identity/composition follow
from the native additive maps rather than a replacement source model.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S T U : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
  (P : DerivedCategory C) (n m : ℤ) (hnm : n + 1 = m)

/-- **An actual source square preserves the original liftable subgroup.**
For φ:S→T and z∈ker(boundaryS), the original endpoint class
z;single(φ₃)[n] lies in ker(boundaryT). The native source naturality square
reduces its boundary to boundaryS(z);single(φ₁)[m]=0, with unchanged indices.

Source: derived here.
-/
theorem singleDeltaBoundary_map_mem_liftable (φ : S ⟶ T)
    (z : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧)
    (hz : z ∈ singleDeltaLiftableSubgroup hS P n m hnm) :
    z ≫ ((singleFunctor C 0).map φ.τ₃)⟦n⟧' ∈
      singleDeltaLiftableSubgroup hT P n m hnm := by
  change singleDeltaBoundary hT P n m hnm
    (z ≫ ((singleFunctor C 0).map φ.τ₃)⟦n⟧') = 0
  rw [← singleDeltaBoundary_naturality hS hT P n m hnm φ z]
  change singleDeltaBoundary hS P n m hnm z = 0 at hz
  rw [hz, zero_comp]

/-- **An actual source square preserves the original boundary image.**
For φ:S→T and x in image(boundaryS), the first-endpoint class
x;single(φ₁)[m] lies in image(boundaryT). An original boundary preimage z
maps by φ₃, and native naturality gives the corresponding target preimage.
No image equality or invertibility of φ is assumed.

Source: derived here.
-/
theorem singleDeltaBoundary_map_mem_image (φ : S ⟶ T)
    (x : P ⟶ ((singleFunctor C 0).obj S.X₁)⟦m⟧)
    (hx : x ∈ singleDeltaBoundaryImage hS P n m hnm) :
    x ≫ ((singleFunctor C 0).map φ.τ₁)⟦m⟧' ∈
      singleDeltaBoundaryImage hT P n m hnm := by
  rcases hx with ⟨z, rfl⟩
  exact ⟨z ≫ ((singleFunctor C 0).map φ.τ₃)⟦n⟧',
    (singleDeltaBoundary_naturality hS hT P n m hnm φ z).symm⟩

/-- **The source-square third map is an actual additive map of original boundary domains.**
For φ:S→T, postcompose original degree-n classes with single(φ₃)[n].
Native additive Coyoneda supplies this map. Its underlying function is the
original endpoint composition and is suitable for the canonical quotient map.

Source: derived here.
-/
def singleDeltaBoundaryDomainMap (φ : S ⟶ T) :
    (P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) →+
      (P ⟶ ((singleFunctor C 0).obj T.X₃)⟦n⟧) :=
  (((preadditiveCoyoneda.obj (op P)).shift n).map
    ((singleFunctor C 0).map φ.τ₃)).hom

/-- **The original boundary-domain quotient has its actual source-square map.**
For φ:S→T, the third endpoint map preserves the actual liftable subgroup.
Native QuotientAddGroup.map therefore gives the induced additive map from
Hom(P,S₃[n])/ker(boundaryS) to Hom(P,T₃[n])/ker(boundaryT). Both
quotients retain the original class representatives and native zero-boundary relation.

Source: derived here.
-/
def singleDeltaBoundaryQuotientMap (φ : S ⟶ T) :
    ((P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) ⧸
      singleDeltaLiftableSubgroup hS P n m hnm) →+
        ((P ⟶ ((singleFunctor C 0).obj T.X₃)⟦n⟧) ⧸
          singleDeltaLiftableSubgroup hT P n m hnm) :=
  QuotientAddGroup.map (singleDeltaLiftableSubgroup hS P n m hnm)
    (singleDeltaLiftableSubgroup hT P n m hnm)
    (singleDeltaBoundaryDomainMap P n φ)
    (fun z hz => singleDeltaBoundary_map_mem_liftable hS hT P n m hnm φ z hz)

/-- **The source-square quotient map reads the original endpoint representative.**
For original z:P→single(S₃)[n], its quotient class maps to the class of
z;single(φ₃)[n]. This is the literal native quotient-map representative formula,
not an independently chosen representative or an opaque comparison isomorphism.

Source: derived here.
-/
theorem singleDeltaBoundaryQuotientMap_mk (φ : S ⟶ T)
    (z : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundaryQuotientMap hS hT P n m hnm φ
        (z : (P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) ⧸
          singleDeltaLiftableSubgroup hS P n m hnm) =
      (z ≫ ((singleFunctor C 0).map φ.τ₃)⟦n⟧' :
        (P ⟶ ((singleFunctor C 0).obj T.X₃)⟦n⟧) ⧸
          singleDeltaLiftableSubgroup hT P n m hnm) := rfl

/-- **The original endpoint quotient map respects actual source composition.**
For φ:S→T and ψ:T→U, mapping a class by φ then ψ equals mapping it by
φ;ψ. The native representative formula and functoriality of single and shift
prove the equality; all actual liftable-subgroup quotient relations are retained.

Source: derived here.
-/
theorem singleDeltaBoundaryQuotientMap_comp (φ : S ⟶ T) (ψ : T ⟶ U)
    (z : (P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) ⧸
      singleDeltaLiftableSubgroup hS P n m hnm) :
    singleDeltaBoundaryQuotientMap hT hU P n m hnm ψ
        (singleDeltaBoundaryQuotientMap hS hT P n m hnm φ z) =
      singleDeltaBoundaryQuotientMap hS hU P n m hnm (φ ≫ ψ) z := by
  induction z using QuotientAddGroup.induction_on
  simp only [singleDeltaBoundaryQuotientMap_mk, ShortComplex.Hom.comp,
    Functor.map_comp, Category.assoc]

/-- **The original endpoint quotient map respects the actual identity source square.**
For every quotient class z of the original S, its image under the identity
sequence morphism is z. Native identity maps in single and shift and the
literal representative formula give this equality without extra source models.

Source: derived here.
-/
theorem singleDeltaBoundaryQuotientMap_id
    (z : (P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) ⧸
      singleDeltaLiftableSubgroup hS P n m hnm) :
    singleDeltaBoundaryQuotientMap hS hS P n m hnm (𝟙 S) z = z := by
  induction z using QuotientAddGroup.induction_on
  simp only [singleDeltaBoundaryQuotientMap_mk, ShortComplex.Hom.id,
    Functor.map_id, Category.comp_id]

end CategoryTheory.ShortComplex
