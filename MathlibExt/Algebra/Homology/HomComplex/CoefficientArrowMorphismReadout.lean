/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientHomologyReadout
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Algebra.Homology.Additive

/-!
# Actual morphisms between coefficient arrows retain the original homology readout

The native morphism between two coefficient arrows is an actual natural square.
Mapping that square to complexes and homology gives the mixed readout comparison,
including noninvertible coefficient morphisms. Original source and complex maps
retain the same square through the existing source-natural readout. There is no
assumption that the coefficient maps or their mapped sources are projective,
invertible or full.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ Φ' Ψ' : C ⥤ D) [Φ.Additive] [Ψ.Additive] [Φ'.Additive] [Ψ'.Additive]
  (τ : Φ ⟶ Ψ) (κ : Φ' ⟶ Ψ')

/-- **A native coefficient-arrow morphism gives the actual mixed readout square.**
Fix abelian $C,D$ with independent object/Hom worlds, additive
$\Phi,\Psi,\Phi',\Psi':C\to D$, $\tau:\Phi\to\Psi$, $\kappa:\Phi'\to\Psi'$
and native $s:\operatorname{Arrow.mk}\tau\to\operatorname{Arrow.mk}\kappa$.
Its components $\alpha:\Phi\to\Phi'$ and $\beta:\Psi\to\Psi'$ satisfy
$\alpha;\kappa=\tau;\beta$. For arbitrary $P$, integer complex $K$,
$n\in\mathbb Z$ and original class $x$,
$r_\tau(x);H^n(\beta_K)=\alpha_P;r_\kappa(x)$.
The input is the actual natural coefficient square, not the desired output equation.

Source: derived here. -/
lemma coefficientHomologyReadout_arrow_morphism
    (s : Arrow.mk τ ⟶ Arrow.mk κ) (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n =
      s.left.app P ≫ coefficientHomologyReadout Φ' Ψ' κ P K n x := by
  let f := singleSourceHomologyComparison (Φ.obj P)
    ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
    (CohomologyClass.precompAddHom
      ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
      (CohomologyClass.mapFunctorAddHom Φ x))
  let f' := singleSourceHomologyComparison (Φ'.obj P)
    ((Φ'.mapHomologicalComplex (.up ℤ)).obj K) n
    (CohomologyClass.precompAddHom
      ((HomologicalComplex.singleMapHomologicalComplex Φ' (.up ℤ) 0).inv.app P)
      (CohomologyClass.mapFunctorAddHom Φ' x))
  have hs : s.left ≫ κ = τ ≫ s.right := s.w
  have hk := congrArg (fun θ : Φ ⟶ Ψ' =>
    (θ.mapHomologicalComplex (.up ℤ)).app K) hs
  simp only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] at hk
  have hh := congrArg (fun q : (Φ.mapHomologicalComplex (.up ℤ)).obj K ⟶
      (Ψ'.mapHomologicalComplex (.up ℤ)).obj K =>
        HomologicalComplex.homologyMap q n) hk
  simp only [HomologicalComplex.homologyMap_comp] at hh
  have hp : f ≫ HomologicalComplex.homologyMap
      ((s.left.mapHomologicalComplex (.up ℤ)).app K) n = s.left.app P ≫ f' :=
    singleSourceHomologyComparison_mapped_natTrans Φ Φ' P K n s.left x
  change (f ≫ HomologicalComplex.homologyMap
      ((τ.mapHomologicalComplex (.up ℤ)).app K) n) ≫
      HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n =
    s.left.app P ≫ (f' ≫ HomologicalComplex.homologyMap
      ((κ.mapHomologicalComplex (.up ℤ)).app K) n)
  calc
    _ = f ≫ (HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (.up ℤ)).app K) n ≫
      HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n) := by
      rw [Category.assoc]
    _ = f ≫ (HomologicalComplex.homologyMap
        ((s.left.mapHomologicalComplex (.up ℤ)).app K) n ≫
      HomologicalComplex.homologyMap ((κ.mapHomologicalComplex (.up ℤ)).app K) n) := by
      rw [hh]
    _ = (f ≫ HomologicalComplex.homologyMap
        ((s.left.mapHomologicalComplex (.up ℤ)).app K) n) ≫
      HomologicalComplex.homologyMap ((κ.mapHomologicalComplex (.up ℤ)).app K) n := by
      rw [Category.assoc]
    _ = (s.left.app P ≫ f') ≫ HomologicalComplex.homologyMap
        ((κ.mapHomologicalComplex (.up ℤ)).app K) n := by rw [hp]
    _ = _ := by rw [Category.assoc]

/-- **An original complex map retains the mixed coefficient-arrow rectangle.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi,\Phi',\Psi'$, native
coefficient arrows $\tau,\kappa$ and actual square $s$ with components $\alpha,\beta$,
assume only $\Psi'$ preserves finite limits and colimits. Fix original projective
$P$, integer complexes $K,L$, $q:K\to L$, $n\in\mathbb Z$ and original class $x$.
Then $r_{\tau,K}(x);H^n(\beta_K);H^n(\Psi'q)
=\alpha_P;r_{\kappa,L}(q_*x)$. The original map and native coefficient square
determine the equation without exactness of the initial target $\Psi$.

Source: derived here. -/
lemma coefficientHomologyReadout_arrow_complex_rectangle
    [PreservesFiniteLimits Ψ'] [PreservesFiniteColimits Ψ']
    (s : Arrow.mk τ ⟶ Arrow.mk κ) (P : C) [Projective P]
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap ((Ψ'.mapHomologicalComplex (.up ℤ)).map q) n =
      s.left.app P ≫ coefficientHomologyReadout Φ' Ψ' κ P L n
        (CohomologyClass.postcompAddHom q x) := by
  rw [← Category.assoc, coefficientHomologyReadout_arrow_morphism,
    Category.assoc, coefficientHomologyReadout_complex_naturality]

variable (Φ'' Ψ'' : C ⥤ D) [Φ''.Additive] [Ψ''.Additive] (μ : Φ'' ⟶ Ψ'')

/-- **Two actual coefficient-arrow morphisms retain their composition order.**
Fix abelian $C,D$ with independent worlds, six additive functors
$\Phi,\Psi,\Phi',\Psi',\Phi'',\Psi''$, coefficient arrows $\tau,\kappa,\lambda$
and native $s:\tau\to\kappa$, $t:\kappa\to\lambda$. For arbitrary $P$, integer
complex $K$, $n\in\mathbb Z$ and original $x$,
$r_\tau(x);H^n(s_R(K));H^n(t_R(K))
=(s_L(P);t_L(P));r_\lambda(x)$. The native categorical order is retained,
including noninvertible coefficient squares.

Source: derived here. -/
lemma coefficientHomologyReadout_arrow_composition
    (s : Arrow.mk τ ⟶ Arrow.mk κ) (t : Arrow.mk κ ⟶ Arrow.mk μ)
    (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap ((t.right.mapHomologicalComplex (.up ℤ)).app K) n =
      (s.left.app P ≫ t.left.app P) ≫ coefficientHomologyReadout Φ'' Ψ'' μ P K n x := by
  rw [← Category.assoc, coefficientHomologyReadout_arrow_morphism,
    Category.assoc, coefficientHomologyReadout_arrow_morphism, ← Category.assoc]

end CochainComplex.HomComplex
