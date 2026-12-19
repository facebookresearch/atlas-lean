/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TorsionHomNonexactEdge
public import MathlibExt.Algebra.Homology.MapHomologyLeftExactFunctorComposition
public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyEdgeEpimorphy

/-!
# Actual nonexact integral Hom-edge client

The original two-term multiplication-by-two complex has native first
homology ZMod 2. The native left-exact Homℤ(ZMod 2,−) functor sends its
two integer terms to zero. The actual forward edge therefore has zero
source and a nonzero target with an original identity coordinate one;
it is zero, not epimorphic, and not invertible. Identity, naturality
and selected-kernel refinements retain the same genuine edge.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.TorsionHomLeftExactEdgeTests

open ModuleCat.TorsionHomLeftExact IntegralTwoTerm TorsionHomNonexactEdge
local notation "MC" => ModuleCat.{0} ℤ
local notation "c" => ComplexShape.up ℕ
local notation "F" => ModuleCat.TorsionHomLeftExact.functor
local notation "K" => IntegralTwoTerm.complex

example : PreservesFiniteLimits F := inferInstance

example : IsZero (F.obj integers) := integers_value_isZero

example : identityElement ≠ 0 := identityElement_ne_zero

example : evaluateOne identityElement = (1 : ZMod 2) := rfl

example : multiplyTwo ≫ quotientTwo = 0 := multiplyTwo_quotientTwo

example : Epi quotientTwo := inferInstance

example : oneClass ≠ 0 ∧ homologyOneIso.hom oneClass = (1 : ZMod 2) :=
  ⟨oneClass_ne_zero, oneClass_coordinate⟩

example : IsZero (mappedComplex.homology 1) := mapped_homology_one_isZero

example : targetIdentity ≠ 0 ∧ targetIso.hom targetIdentity = (1 : ZMod 2) :=
  ⟨targetIdentity_ne_zero, targetIdentity_coordinate⟩

example : edge = 0 ∧ ¬ Epi edge ∧ ¬ IsIso edge := ⟨edge_zero, edge_not_epi, edge_not_isIso⟩

example : ¬ PreservesColimit (parallelPair (K.sc 1).toCycles 0) F := boundary_cokernel_not_preserved

example : leftExactHomologyEdge c (𝟭 MC) K 1 = 𝟙 (K.homology 1) := leftExactHomologyEdge_id c K 1

example : CategoryTheory.ShortComplex.KernelEdge.edge F (K.sc 1) =
    CategoryTheory.ShortComplex.leftExactHomologyEdge F (K.sc 1) :=
  CategoryTheory.ShortComplex.KernelEdge.edge_eq_leftExact F (K.sc 1)

example : (leftExactHomologyEdgeNatTrans c 1 F).app K = edge := rfl

example : homologyMap (((𝟙 F).mapHomologicalComplex c).app K) 1 ≫
    leftExactHomologyEdge c F K 1 = leftExactHomologyEdge c F K 1 ≫ (𝟙 F).app (K.homology 1) :=
  leftExactHomologyEdge_naturality c F K 1 F (𝟙 F)

example : Epi (CategoryTheory.ShortComplex.leftExactHomologyEdge F (K.sc 1)) ↔
    Epi (F.map (K.sc 1).homologyπ) := CategoryTheory.ShortComplex.leftExactHomologyEdge_epi_iff F (K.sc 1)

end HomologicalComplex.TorsionHomLeftExactEdgeTests
