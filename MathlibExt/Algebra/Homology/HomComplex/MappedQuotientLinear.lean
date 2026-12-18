/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.MappedCohomologyQuotient
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The mapped cohomology quotient for an honestly linear coefficient functor

The common quotient API requires only additivity. When the source and target
categories and the coefficient functor are actually linear over a ring, the same
earned map is linear on cohomology classes. This section supplies the intrinsic
linear hypothesis only for the linear upgrade, without changing the additive API.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uR uC vC uD vD

variable {R : Type uR} [Ring R]
  {C : Type uC} [Category.{vC} C] [Preadditive C] [CategoryTheory.Linear R C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [CategoryTheory.Linear R D]
  (Φ : C ⥤ D) [Φ.Additive] [Φ.Linear R]
  {K L : CochainComplex C ℤ} {n : ℤ}

namespace Cocycle

/-- **An honestly linear coefficient functor retains scalar multiplication of cocycles.**
Fix a ring $R:\mathrm{Type}\,u_R$, $R$-linear preadditive categories $C,D$ with
independent object and Hom worlds, and additive $R$-linear $\Phi:C\to D$.
For integer complexes $K,L$, $n\in\mathbb Z$, $r\in R$ and native cocycle $z$,
the original component map satisfies $\Phi_*(rz)=r\Phi_*z$.

Source: derived here. -/
lemma mapFunctor_smul (r : R) (z : Cocycle K L n) :
    mapFunctor Φ (r • z) = r • mapFunctor Φ z := by
  apply Subtype.ext
  ext p q hpq
  change Φ.map (r • (z : Cochain K L n).v p q hpq) =
    r • Φ.map ((z : Cochain K L n).v p q hpq)
  exact Φ.map_smul r _

end Cocycle

namespace CohomologyClass

/-- **The earned additive quotient map retains the ring scalar under its actual linear hypothesis.**
Fix a ring $R$, $R$-linear preadditive $C,D$ with independent worlds and additive
$R$-linear $\Phi:C\to D$. For integer complexes $K,L$, $n\in\mathbb Z$,
$r\in R$ and $x\in H^n\operatorname{Hom}(K,L)$,
$H^n_\Phi(rx)=rH^n_\Phi(x)$ in the original native cohomology quotient.

Source: derived here. -/
lemma mapFunctorAddHom_smul (r : R) (x : CohomologyClass K L n) :
    mapFunctorAddHom Φ (r • x) = r • mapFunctorAddHom Φ x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [← mk_smul, mapFunctorAddHom_mk, Cocycle.mapFunctor_smul, mk_smul,
    mapFunctorAddHom_mk]

/-- **The original earned quotient map has a linear upgrade for an actually linear functor.**
Fix a ring $R$, $R$-linear preadditive $C,D$ with independent object/Hom worlds,
additive $R$-linear $\Phi:C\to D$, integer complexes $K,L$ and $n\in\mathbb Z$.
The same primitive-descended map defines
$H^n_\Phi:H^n\operatorname{Hom}(K,L)\to_R
H^n\operatorname{Hom}(\Phi K,\Phi L)$; its underlying additive map is unchanged.

Source: derived here. -/
def mapFunctorLinearMap :
    CohomologyClass K L n →ₗ[R]
      CohomologyClass ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun := mapFunctorAddHom Φ
  map_add' := (mapFunctorAddHom Φ).map_add
  map_smul' := mapFunctorAddHom_smul Φ

end CohomologyClass

end CochainComplex.HomComplex
