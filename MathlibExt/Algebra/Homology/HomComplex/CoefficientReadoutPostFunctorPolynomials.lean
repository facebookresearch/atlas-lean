/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorComparison
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialMorphism

/-!
# Actual finite-polynomial readouts after an exact target functor

The native inverse homology comparison intertwines the mapped original target
operator and the direct postcomposed operator. Native `Functor.mapEnd` preserves
powers, and additivity preserves signed integer sums. These actual comparisons
therefore transport finite-polynomial coefficient readouts without a new End,
ring-action or comparison-isomorphism factory.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (Ψ : C ⥤ D) [Ψ.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (θ : Ψ ⟶ Ψ) (K : CochainComplex C ℤ) (n : ℤ)

local instance : G.PreservesHomology := exactCoefficientPreservesHomology G

/-- **The actual postfunctor homology comparison intertwines the original target operator.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Psi:C\to D$,
additive exact $G:D\to E$, actual natural endomorphism $\theta:\Psi\to\Psi$,
integer complex $K$ and $n\in\mathbb Z$. Let
$h=c_{G,\Psi K}^{-1};H^n(m_{\Psi,G})$ be the existing native comparisons.
Then $G(H^n(\theta_K));h=h;H^n((\theta G)_K)$.
The native inverse homology naturality proves this equation with the direct
mapped-complex composition endpoints, without exactness of $\Psi$.

Source: derived here. -/
lemma coefficientPostFunctor_operator_intertwining :
    G.map (HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n := by
  change G.map (HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n) ≫
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          (𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K))) n) =
    (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
      HomologicalComplex.homologyMap
        (𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K))) n) ≫
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex (.up ℤ)).map
        ((θ.mapHomologicalComplex (.up ℤ)).app K)) n
  simp only [HomologicalComplex.homologyMap_id, Category.comp_id]
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map
      ((θ.mapHomologicalComplex (.up ℤ)).app K)) G

private lemma mapped_operator_power (i : ℕ) :
    G.map (((End.of (HomologicalComplex.homologyMap
        ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) =
      (((G.mapEnd (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n))
        (End.of (HomologicalComplex.homologyMap
          ((θ.mapHomologicalComplex (.up ℤ)).app K) n))) ^ i).asHom :=
  congrArg End.asHom ((G.mapEnd (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n)).map_pow
    (End.of (HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) i)

private lemma postFunctor_operator_power_intertwining (i : ℕ) :
    G.map (((End.of (HomologicalComplex.homologyMap
        ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        ((End.of (HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom := by
  rw [mapped_operator_power]
  exact actual_end_power_intertwining _ _ _
    (coefficientPostFunctor_operator_intertwining Ψ G θ K n) i

/-- **The actual native postfunctor comparison transports every finite signed integer polynomial.**
For abelian $C,D,E$ with six independent worlds, additive $\Psi$, additive
exact $G$, actual $\theta:\Psi\to\Psi$, integer $K$, $n\in\mathbb Z$,
finite $A\subset\mathbb N$ and integer weights $c$, put $T=H^n(\theta_K)$,
$T_G=H^n((\theta G)_K)$ and $h=c_{G,\Psi K}^{-1};H^n(m_{\Psi,G})$.
Then $G(\sum_{i\in A}c_iT^i);h=h;\sum_{i\in A}c_iT_G^i$.
Native `mapEnd` powers and additive signed sums prove this actual intertwining,
with no extra linear-functor or polynomial-action premise.

Source: derived here. -/
lemma coefficientPostFunctor_polynomial_intertwining (A : Finset ℕ) (c : ℕ → ℤ) :
    G.map (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
        ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) := by
  rw [G.map_sum, sum_comp, comp_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [G.map_zsmul, zsmul_comp, comp_zsmul]
  exact congrArg (fun f => c i • f) (postFunctor_operator_power_intertwining Ψ G θ K n i)

variable (Φ : C ⥤ D) [Φ.Additive] (τ : Φ ⟶ Ψ)

/-- **The actual finite-polynomial coefficient readout is the mapped original polynomial readout.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau:\Phi\to\Psi$, additive exact $G$, actual target endomorphism
$\theta$, arbitrary original $P$, integer $K$, $n\in\mathbb Z$, finite
$A$, integer weights $c$ and original $x$. The direct postcomposed readout
followed by $p(H^n(\theta G))$ equals $G(r_\tau(x);p(H^n\theta));h$,
where $h$ is the existing native inverse homology/composition comparison.
The actual readout normalization and polynomial intertwiner prove the formula;
neither original coefficient exactness nor source projectivity is needed.

Source: derived here. -/
lemma coefficientHomologyReadout_postFunctor_polynomial (P : C) (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) =
      G.map (coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom)) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) := by
  let p := ∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
    ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom
  let pG := ∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
    (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom
  let h := ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
    HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n
  have hr : coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x =
      G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ h := by
    dsimp [h]
    rw [coefficientHomologyReadout_postFunctor, Category.assoc]
  have hp : G.map p ≫ h = h ≫ pG :=
    coefficientPostFunctor_polynomial_intertwining Ψ G θ K n A c
  change coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫ pG =
    G.map (coefficientHomologyReadout Φ Ψ τ P K n x ≫ p) ≫ h
  calc
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫ pG =
        (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ h) ≫ pG :=
      congrArg (fun f => f ≫ pG) hr
    _ = G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ (h ≫ pG) :=
      Category.assoc _ _ _
    _ = G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ (G.map p ≫ h) :=
      congrArg (fun f => G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ f) hp.symm
    _ = (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ G.map p) ≫ h :=
      (Category.assoc _ _ _).symm
    _ = G.map (coefficientHomologyReadout Φ Ψ τ P K n x ≫ p) ≫ h := by rw [G.map_comp]

end CochainComplex.HomComplex
