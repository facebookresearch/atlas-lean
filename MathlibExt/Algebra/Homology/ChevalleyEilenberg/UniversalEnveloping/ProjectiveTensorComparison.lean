/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveResolution
public
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.CoefficientNaturality

/-!
# Right-coefficient Tor comparisons for projective Lie modules

Let R be commutative and L an R-Lie algebra with projective underlying
R-module. The actual enveloping CE resolution computes the derived functor
of N⊗[U_R(L)]− for every right enveloping module N. Cancellation identifies
this tensor complex with CE coefficients carrying [x,m]=−m·ι(x).

The resulting homology-to-Tor comparison commutes with right coefficient
maps. No freeness of L or flatness of N is required. The scalar, Lie and
coefficient carrier worlds remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra
universe u v w

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

/-- For a projective R-Lie module L and a right U_R(L)-module N, the actual
CE homology in degree n is isomorphic to Tor computed by the fixed-right
balanced tensor functor. Its coefficient action is [x,m]=−op(ι(x))•m.
The three carrier worlds are independent; no coefficient flatness is assumed. -/
def rightCoefficientHomologyIsoTor_ofProjective
    (N : ModuleCat.{w} Uᵐᵒᵖ) (n : ℕ) :
    (rightEnvelopingCoefficientComplex R L N).homology n ≅
      rightEnvelopingTor R L N n := by
  let := ModuleCat.BalancedTensor.additive R U N
  exact (HomologicalComplex.homologyFunctor
    (ModuleCat.{max u v w} R) (ComplexShape.down ℕ) n).mapIso
      (rightTensorCoefficientIso R L N).symm ≪≫
    envelopingHomologyIsoLeftDerivedOfProjective R L
      (ModuleCat.BalancedTensor.functor R U N) n

/-- For right U_R(L)-modules N,N′ in one chosen coefficient category and a
right-module map g:N→N′, the projective-Lie-module homology/Tor comparisons
commute with H_n(g) and the actual derived coefficient transformation.
The scalar and Lie worlds remain independent of the coefficient world. -/
theorem rightCoefficientHomologyIsoTor_ofProjective_naturality
    {N N' : ModuleCat.{w} Uᵐᵒᵖ} (g : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap
      (coefficientComplexMap R L (rightCoefficients R L N)
        (rightCoefficientsMap R L g)) n ≫
      (rightCoefficientHomologyIsoTor_ofProjective R L N' n).hom =
    (rightCoefficientHomologyIsoTor_ofProjective R L N n).hom ≫
      rightEnvelopingTorCoefficientMap R L g n := by
  let := ModuleCat.BalancedTensor.additive R U N
  let := ModuleCat.BalancedTensor.additive R U N'
  let e := rightTensorCoefficientIso R L N
  let e' := rightTensorCoefficientIso R L N'
  let a := rightTensorCoefficientComplexMap R L g
  let b := coefficientComplexMap R L (rightCoefficients R L N)
    (rightCoefficientsMap R L g)
  let P := envelopingProjectiveResolutionOfProjective R L
  let i : rightEnvelopingTor R L N n ≅
      (rightTensorEnvelopingComplex R L N).homology n :=
    (envelopingHomologyIsoLeftDerivedOfProjective R L
      (ModuleCat.BalancedTensor.functor R U N) n).symm
  let i' : rightEnvelopingTor R L N' n ≅
      (rightTensorEnvelopingComplex R L N').homology n :=
    (envelopingHomologyIsoLeftDerivedOfProjective R L
      (ModuleCat.BalancedTensor.functor R U N') n).symm
  have h : b ≫ e'.inv = e.inv ≫ a := by
    apply (cancel_epi e.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← rightTensorCoefficientIso_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hH : HomologicalComplex.homologyMap b n ≫
      HomologicalComplex.homologyMap e'.inv n =
      HomologicalComplex.homologyMap e.inv n ≫ HomologicalComplex.homologyMap a n := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f => HomologicalComplex.homologyMap f n) h
  have hD : rightEnvelopingTorCoefficientMap R L g n =
      i.hom ≫ HomologicalComplex.homologyMap a n ≫ i'.inv :=
    ProjectiveResolution.leftDerived_app_eq
      (rightTensorCoefficientTransformation R L g) P n
  rw [hD]
  change HomologicalComplex.homologyMap b n ≫
      (HomologicalComplex.homologyMap e'.inv n ≫ i'.inv) =
    (HomologicalComplex.homologyMap e.inv n ≫ i.inv) ≫
      (i.hom ≫ HomologicalComplex.homologyMap a n ≫ i'.inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using
    congrArg (fun z => z ≫ i'.inv) hH

end ChevalleyEilenberg
