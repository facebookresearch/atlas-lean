/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorNaturality
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialQuotientKernels
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Actual native coupled postfunctor endomorphism readouts

Right whiskering, the native arrow-map functor and evaluation at the original
coefficient arrow give the actual functor from postfunctors to coefficient arrows.
Native `mapEnd` transports a specified postfunctor endomorphism through these
existing functors. Its degree-one polynomial readout is exactly the actual source
component acting on the original postcomposed readout. No new arrow or End
factory and no original source lift are constructed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (α : G ⟶ G) (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **The native coupled postfunctor endomorphism has the actual degree-one readout characteristic.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau:\Phi\to\Psi$, additive exact $G:D\to E$, arbitrary actual
$\alpha:G\to G$, original $P$, integer complex $K$, $n\in\mathbb Z$
and original $x$. Let $A_\alpha$ be native `mapEnd` of right whiskering,
native `mapArrowFunctor` and evaluation at $\operatorname{Arrow.mk}\tau$.
Then the finite degree-one polynomial readout for $A_\alpha$ equals
$\alpha_{\Phi P};r_{\tau G}(x)$.
The actual native component definitions and proved postfunctor transformation
square identify this map, including noninvertible $\alpha$, without a new factory.

Source: derived here. -/
lemma coefficientReadout_native_postFunctor_end_degree_one
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowPolynomialReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n
        (((((Functor.whiskeringRight C D E) ⋙
          Functor.mapArrowFunctor (C ⥤ D) (C ⥤ E)) ⋙
          (evaluation (Arrow (C ⥤ D)) (Arrow (C ⥤ E))).obj (Arrow.mk τ)).mapEnd G)
            (End.of α)) {1} (fun _ => 1) x =
      α.app (Φ.obj P) ≫
        coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x := by
  change coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫
      (∑ i ∈ ({1} : Finset ℕ), (1 : ℤ) • ((End.of (HomologicalComplex.homologyMap
        (((Functor.whiskerLeft Ψ α).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) = _
  rw [Finset.sum_singleton]
  simp only [pow_one, one_zsmul]
  exact coefficientHomologyReadout_postFunctor_natTrans Ψ G G α K n Φ τ P x

end CochainComplex.HomComplex
