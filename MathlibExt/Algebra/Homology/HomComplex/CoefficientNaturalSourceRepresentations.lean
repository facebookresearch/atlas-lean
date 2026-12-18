/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndEigenReflection
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Original ring representations with actual natural coefficient lifts

An original scalar representation can be compared with a family of native
coefficient-arrow endomorphisms when their actual source components agree.
The readout kernel is stable under these original scalar maps without a new
module or Ext comparison factory. If the target is faithful and the coefficient
component is epic, original scalar naturality is reflected from the lifted
coefficient naturality. In particular, every lifted original scalar commutes
with every original source endomorphism. This makes the required component
compatibility substantive, rather than a fullness assumption.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uR uI

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)

private lemma original_hom_injective_of_epic_coefficient [Ψ.Faithful]
    (X Y : C) [Epi (τ.app X)] :
    Function.Injective (fun f : X ⟶ Y => Φ.map f) := by
  intro f g h
  apply Ψ.map_injective
  apply (cancel_epi (τ.app X)).1
  calc
    τ.app X ≫ Ψ.map f = Φ.map f ≫ τ.app Y := (τ.naturality f).symm
    _ = Φ.map g ≫ τ.app Y := by rw [h]
    _ = τ.app X ≫ Ψ.map g := τ.naturality g

/-- **An actual original lift of a coefficient component is central at the source.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, natural
$\tau:\Phi\to\Psi$, arbitrary $P$, native $a\in\operatorname{End}(\operatorname{Arrow.mk}\tau)$,
and original $e:P\to P$ with $(a_L)_P=\Phi(e)$. If $\Psi$ is faithful and
$\tau_P$ is epic, then $e;f=f;e$ for every original $f:P\to P$.
Native naturality of $a_L$ and endpoint reflection through $\tau$ prove the
equation. Neither fullness nor source or image projectivity is assumed.

Source: derived here. -/
lemma coefficientArrowEnd_original_source_central [Ψ.Faithful]
    (P : C) [Epi (τ.app P)] (a : End (Arrow.mk τ))
    (e : P ⟶ P) (he : a.asHom.left.app P = Φ.map e) (f : P ⟶ P) :
    e ≫ f = f ≫ e := by
  have hn := a.asHom.left.naturality f
  rw [he] at hn
  apply original_hom_injective_of_epic_coefficient Φ Ψ τ P P
  rw [Φ.map_comp, Φ.map_comp]
  exact hn.symm

section Representations

variable {R : Type uR} [Ring R] {ι : Type uI} (P : ι → C)
  (ρ : ∀ i, R →+* End (P i)) (a : R → End (Arrow.mk τ))
  (hρ : ∀ r i, (a r).asHom.left.app (P i) = Φ.map ((ρ i r).asHom))

include hρ

/-- **Actual lifted original scalar representations are natural between the source objects.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, natural $\tau$,
ring $R:\mathrm{Type}\,u_R$, source family $P_i$ in arbitrary index world $u_I$,
original representations $\rho_i:R\to\operatorname{End}(P_i)$ and native
coefficient lifts $a(r)$, assume $(a(r)_L)_{P_i}=\Phi(\rho_i(r))$.
If $\Psi$ is faithful and $\tau_{P_i}$ is epic, every $f:P_i\to P_j$ satisfies
$f;\rho_j(r)=\rho_i(r);f$. The ring need not be commutative; the naturality
is earned from the actual coefficient lifts and their endpoint comparison.

Source: derived here. -/
lemma coefficientNaturalRepresentation_source_naturality [Ψ.Faithful]
    [∀ i, Epi (τ.app (P i))] (r : R) (i j : ι) (f : P i ⟶ P j) :
    f ≫ (ρ j r).asHom = (ρ i r).asHom ≫ f := by
  have hn := (a r).asHom.left.naturality f
  rw [hρ r j, hρ r i] at hn
  apply original_hom_injective_of_epic_coefficient Φ Ψ τ (P i) (P j)
  rw [Φ.map_comp, Φ.map_comp]
  exact hn

/-- **Every actual lifted scalar is central in its original endomorphism ring.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, faithful $\Psi$,
natural $\tau$ with epic $\tau_{P_i}$, ring $R$, source family $P_i$, original
$\rho_i:R\to\operatorname{End}(P_i)$ and actual coefficient lifts $a(r)$
with $(a(r)_L)_{P_i}=\Phi(\rho_i(r))$. For every original $f:P_i\to P_i$,
$\rho_i(r);f=f;\rho_i(r)$. Thus a noncentral original matrix representation
cannot be supplied with such coefficient lifts merely by assuming faithfulness.

Source: derived here. -/
lemma coefficientNaturalRepresentation_source_central [Ψ.Faithful]
    [∀ i, Epi (τ.app (P i))] (r : R) (i : ι) (f : P i ⟶ P i) :
    (ρ i r).asHom ≫ f = f ≫ (ρ i r).asHom :=
  coefficientArrowEnd_original_source_central Φ Ψ τ (P i) (a r)
    (ρ i r).asHom (hρ r i) f

variable [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
  [∀ i, Projective (P i)]

/-- **Original scalar maps intertwine the actual homology readout with their coefficient lifts.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
natural $\tau$, arbitrary ring $R$, original projective sources $P_i$,
representations $\rho_i$ and actual coefficient lifts $a(r)$ with the specified
source-component equality, fix integer complex $K$, $n\in\mathbb Z$ and class $x$.
Then $r_{\tau,P_i,K,n}(\rho_i(r)^*x)
=r_{\tau,P_i,K,n}(x);H^n((a(r)_R)_K)$.
No fullness, image projectivity or extra linear-functor class is required.

Source: derived here. -/
lemma coefficientNaturalRepresentation_readout (r : R) (i : ι)
    (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n) :
    coefficientHomologyReadout Φ Ψ τ (P i) K n
        (CohomologyClass.precompAddHom
          ((CochainComplex.singleFunctor C 0).map (ρ i r).asHom) x) =
      coefficientHomologyReadout Φ Ψ τ (P i) K n x ≫
        HomologicalComplex.homologyMap
          (((a r).asHom.right.mapHomologicalComplex (.up ℤ)).app K) n :=
  (coefficientHomologyReadout_arrowEnd_original_source Φ Ψ τ (P i) K n
    (a r) (ρ i r).asHom (hρ r i) x).symm

/-- **The actual readout kernel is stable under every original lifted scalar.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
natural $\tau$, arbitrary ring $R$, projective sources $P_i$, original scalar
representations $\rho_i$ and actual natural coefficient lifts $a(r)$ satisfying
the source-component equations. For integer complex $K$, $n\in\mathbb Z$,
and original $x$ with $r_{\tau,P_i,K,n}(x)=0$, one also has
$r_{\tau,P_i,K,n}(\rho_i(r)^*x)=0$. Faithfulness and epic coefficient components
are unnecessary for this kernel-stability statement.

Source: derived here. -/
lemma coefficientNaturalRepresentation_kernel_stable (r : R) (i : ι)
    (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n)
    (hx : coefficientHomologyReadout Φ Ψ τ (P i) K n x = 0) :
    coefficientHomologyReadout Φ Ψ τ (P i) K n
      (CohomologyClass.precompAddHom
        ((CochainComplex.singleFunctor C 0).map (ρ i r).asHom) x) = 0 := by
  rw [coefficientNaturalRepresentation_readout Φ Ψ τ P ρ a hρ r i K n x,
    hx, zero_comp]

/-- **Original equal-readout fibers are stable under the actual lifted scalars.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
natural $\tau$, ring $R$, projective $P_i$, original $\rho_i$ and actual coefficient
lifts $a(r)$ with their component equations, fix integer complex $K$ and
$n\in\mathbb Z$. If original classes $x,y$ have equal readouts, then their
original scalar precompositions $\rho_i(r)^*x,\rho_i(r)^*y$ have equal readouts.
This acts on the actual fibers without a fullness or surjectivity claim.

Source: derived here. -/
lemma coefficientNaturalRepresentation_fiber_stable (r : R) (i : ι)
    (K : CochainComplex C ℤ) (n : ℤ)
    (x y : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n)
    (hxy : coefficientHomologyReadout Φ Ψ τ (P i) K n x =
      coefficientHomologyReadout Φ Ψ τ (P i) K n y) :
    coefficientHomologyReadout Φ Ψ τ (P i) K n
        (CohomologyClass.precompAddHom
          ((CochainComplex.singleFunctor C 0).map (ρ i r).asHom) x) =
      coefficientHomologyReadout Φ Ψ τ (P i) K n
        (CohomologyClass.precompAddHom
          ((CochainComplex.singleFunctor C 0).map (ρ i r).asHom) y) := by
  rw [coefficientNaturalRepresentation_readout Φ Ψ τ P ρ a hρ r i K n x,
    coefficientNaturalRepresentation_readout Φ Ψ τ P ρ a hρ r i K n y, hxy]

end Representations

end CochainComplex.HomComplex
