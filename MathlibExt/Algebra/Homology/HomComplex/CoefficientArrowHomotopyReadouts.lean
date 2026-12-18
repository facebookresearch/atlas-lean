/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialMorphism
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Actual coefficient-component homotopies retain mixed and polynomial readouts

Two native coefficient-arrow morphisms can have actually homotopic target maps
on an original mapped complex. Their native homology maps then agree, and the
difference of their original source components annihilates the compared readout.
Actual endomorphism intertwiners retain this statement for finite integer polynomials.
No natural homotopy, exact coefficient, original component lift or mapped-projective
source is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ Φ' Ψ' : C ⥤ D) [Φ.Additive] [Ψ.Additive] [Φ'.Additive] [Ψ'.Additive]
  (τ : Φ ⟶ Ψ) (κ : Φ' ⟶ Ψ')

/-- **Actual homotopy of target coefficient components retains the two left readouts.**
Fix abelian $C,D$ with independent worlds, four additive functors, native
coefficient arrows $\tau,\kappa$, actual morphisms $s,t:\tau\to\kappa$,
arbitrary original $P$, integer complex $K$, $n\in\mathbb Z$ and class $x$.
If the actual mapped-complex maps $(s_R)_K,(t_R)_K$ are natively homotopic,
then $s_L(P);r_\kappa(x)=t_L(P);r_\kappa(x)$.
The mixed native arrow equations and actual homology equality prove the statement;
no equality of the natural transformations themselves is required.

Source: derived here. -/
lemma coefficientHomologyReadout_arrow_right_homotopy
    (s t : Arrow.mk τ ⟶ Arrow.mk κ) (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (h : Homotopy ((s.right.mapHomologicalComplex (.up ℤ)).app K)
      ((t.right.mapHomologicalComplex (.up ℤ)).app K))
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    s.left.app P ≫ coefficientHomologyReadout Φ' Ψ' κ P K n x =
      t.left.app P ≫ coefficientHomologyReadout Φ' Ψ' κ P K n x := by
  rw [← coefficientHomologyReadout_arrow_morphism Φ Ψ Φ' Ψ' τ κ s P K n x,
    ← coefficientHomologyReadout_arrow_morphism Φ Ψ Φ' Ψ' τ κ t P K n x,
    h.homologyMap_eq n]

/-- **The source-component difference annihilates the actual compared readout.**
For abelian $C,D$ with independent worlds, four additive functors, native
$s,t:\tau\to\kappa$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$,
actual homotopy $(s_R)_K\simeq(t_R)_K$ and original class $x$,
$(s_L(P)-t_L(P));r_\kappa(x)=0$. This is the actual component-difference kernel,
without exactness, fullness or a lifted original source endomorphism.

Source: derived here. -/
lemma coefficientHomologyReadout_arrow_homotopy_difference_zero
    (s t : Arrow.mk τ ⟶ Arrow.mk κ) (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (h : Homotopy ((s.right.mapHomologicalComplex (.up ℤ)).app K)
      ((t.right.mapHomologicalComplex (.up ℤ)).app K))
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    (s.left.app P - t.left.app P) ≫ coefficientHomologyReadout Φ' Ψ' κ P K n x = 0 := by
  rw [sub_comp, coefficientHomologyReadout_arrow_right_homotopy
    Φ Ψ Φ' Ψ' τ κ s t P K n h x, sub_self]

/-- **Actual homotopic target components retain the finite-polynomial left readouts.**
Fix abelian $C,D$ with independent worlds, four additive functors, native
$s,t:\tau\to\kappa$ and actual endomorphisms $a,b$ with both $a;s=s;b$ and
$a;t=t;b$. For arbitrary $P$, integer complex $K$, $n\in\mathbb Z$, actual
homotopy $(s_R)_K\simeq(t_R)_K$, finite $A\subset\mathbb N$, integer weights
$c$ and original class $x$, the two source components have equal composites
with $r_\kappa(x);\sum_{i\in A}c_iH^n(b_R(K))^i$.
Native polynomial arrow transport and actual homology equality earn this result.

Source: derived here. -/
lemma coefficientHomologyReadout_arrow_polynomial_homotopy
    (s t : Arrow.mk τ ⟶ Arrow.mk κ) (a : End (Arrow.mk τ)) (b : End (Arrow.mk κ))
    (hs : a.asHom ≫ s = s ≫ b.asHom) (ht : a.asHom ≫ t = t ≫ b.asHom)
    (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (h : Homotopy ((s.right.mapHomologicalComplex (.up ℤ)).app K)
      ((t.right.mapHomologicalComplex (.up ℤ)).app K))
    (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    s.left.app P ≫ coefficientHomologyReadout Φ' Ψ' κ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((b.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) =
      t.left.app P ≫ coefficientHomologyReadout Φ' Ψ' κ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((b.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) := by
  rw [← coefficientHomologyReadout_arrow_polynomial_morphism
      Φ Ψ Φ' Ψ' τ κ s a b hs P K n A c x,
    ← coefficientHomologyReadout_arrow_polynomial_morphism
      Φ Ψ Φ' Ψ' τ κ t a b ht P K n A c x,
    h.homologyMap_eq n]

end CochainComplex.HomComplex
