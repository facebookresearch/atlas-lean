/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientHomologyReadout
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.Homology.Additive

/-!
# Native coefficient-arrow endomorphisms intertwine actual homology readouts

A native endomorphism of the coefficient arrow consists of two original natural
endomorphisms with a structural commuting square. The mapped complex square and
the original single-source coefficient diagram identify their two actions on the
actual homology readout. No exactness, fullness, mapped projectivity or extra scalar
linearity is needed. The result describes endomorphisms on the readout, without
asserting that every mapped class or coefficient endomorphism lifts to the source.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  (τ : Φ ⟶ Ψ) (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **A native coefficient-arrow endomorphism gives the actual readout intertwining.**
Fix abelian $C,D$ with independent object/Hom worlds, additive $\Phi,\Psi:C\to D$,
$\tau:\Phi\to\Psi$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$ and
$a\in\operatorname{End}(\operatorname{Arrow.mk}\tau)$.
Its native components $a_L:\Phi\to\Phi$ and $a_R:\Psi\to\Psi$ satisfy
$a_L;\tau=\tau;a_R$. For the actual coefficient readout $r_\tau(x)$,
$r_\tau(x);H^n((a_R)_K)=(a_L)_P;r_\tau(x)$.
The structural arrow square supplies the input; the readout equation is proved
from native mapped-complex and homology maps, without an expected output square.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd (a : End (Arrow.mk τ))
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n =
      a.asHom.left.app P ≫ coefficientHomologyReadout Φ Ψ τ P K n x := by
  let f := singleSourceHomologyComparison (Φ.obj P)
    ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
    (CohomologyClass.precompAddHom
      ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
      (CohomologyClass.mapFunctorAddHom Φ x))
  have ht : a.asHom.left ≫ τ = τ ≫ a.asHom.right := a.asHom.w
  have hk := congrArg (fun θ : Φ ⟶ Ψ =>
    (θ.mapHomologicalComplex (.up ℤ)).app K) ht
  simp only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] at hk
  have hh := congrArg (fun q : (Φ.mapHomologicalComplex (.up ℤ)).obj K ⟶
      (Ψ.mapHomologicalComplex (.up ℤ)).obj K =>
        HomologicalComplex.homologyMap q n) hk
  simp only [HomologicalComplex.homologyMap_comp] at hh
  have hp : f ≫ HomologicalComplex.homologyMap
      ((a.asHom.left.mapHomologicalComplex (.up ℤ)).app K) n = a.asHom.left.app P ≫ f :=
    singleSourceHomologyComparison_mapped_natTrans Φ Φ P K n a.asHom.left x
  change (f ≫ HomologicalComplex.homologyMap
      ((τ.mapHomologicalComplex (.up ℤ)).app K) n) ≫
      HomologicalComplex.homologyMap
        ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n =
    a.asHom.left.app P ≫ (f ≫ HomologicalComplex.homologyMap
      ((τ.mapHomologicalComplex (.up ℤ)).app K) n)
  calc
    _ = f ≫ (HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (.up ℤ)).app K) n ≫
      HomologicalComplex.homologyMap
        ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n) := by
      rw [Category.assoc]
    _ = f ≫ (HomologicalComplex.homologyMap
        ((a.asHom.left.mapHomologicalComplex (.up ℤ)).app K) n ≫
      HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (.up ℤ)).app K) n) := by rw [hh]
    _ = (f ≫ HomologicalComplex.homologyMap
        ((a.asHom.left.mapHomologicalComplex (.up ℤ)).app K) n) ≫
      HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (.up ℤ)).app K) n := by rw [Category.assoc]
    _ = (a.asHom.left.app P ≫ f) ≫ HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (.up ℤ)).app K) n := by rw [hp]
    _ = _ := by rw [Category.assoc]

end CochainComplex.HomComplex
