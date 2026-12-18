/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndReadout
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Original eigenspaces and boundary primitives detected by coefficient endomorphisms

If the source component of an actual coefficient-arrow endomorphism comes from
a specified original endomorphism, the existing source-natural readout identifies
its homology action with original quotient precomposition. An exact faithful target
and epic coefficient source component then reflect the original integer eigenvalue
equation and the actual incoming-boundary primitive. The original component equation
is explicit; fullness is never used to manufacture such a lift.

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
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
  (τ : Φ ⟶ Ψ) (P : C) [Projective P] (K : CochainComplex C ℤ) (n : ℤ)

/-- **An actual original source component identifies the coefficient end action.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
natural $\tau:\Phi\to\Psi$, projective $P$, integer complex $K$, $n\in\mathbb Z$,
native $a\in\operatorname{End}(\operatorname{Arrow.mk}\tau)$ and a specified
$e:P\to P$ satisfying $(a_L)_P=\Phi(e)$. For every original class $x$,
$r_\tau(x);H^n((a_R)_K)=r_\tau(e^*x)$.
The actual component equality and original source naturality prove the equation;
no fullness or projectivity of a mapped source is assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_original_source
    (a : End (Arrow.mk τ)) (e : P ⟶ P) (he : a.asHom.left.app P = Φ.map e)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n =
      coefficientHomologyReadout Φ Ψ τ P K n
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map e) x) := by
  rw [coefficientHomologyReadout_arrowEnd, he]
  exact (coefficientHomologyReadout_source_naturality Φ Ψ τ P P e K n x).symm

/-- **An actual coefficient homology eigenvalue is reflected to the original class.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$ with epic $\tau_P$, projective $P$, integer complex $K$,
$n,r\in\mathbb Z$, native arrow endomorphism $a$ and original $e:P\to P$
with $(a_L)_P=\Phi(e)$, one has
$r_\tau(x);H^n((a_R)_K)=r\,r_\tau(x)\iff e^*x=r x$.
Injectivity of the earned readout reflects the equation on the original quotient.
The component lift is given explicitly, not inferred from fullness.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_eigenvalue_iff [Ψ.Faithful] [Epi (τ.app P)]
    (a : End (Arrow.mk τ)) (e : P ⟶ P) (he : a.asHom.left.app P = Φ.map e) (r : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n =
        r • coefficientHomologyReadout Φ Ψ τ P K n x ↔
      CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map e) x = r • x := by
  rw [coefficientHomologyReadout_arrowEnd_original_source Φ Ψ τ P K n a e he x]
  constructor
  · intro h
    apply coefficientHomologyReadout_injective Φ Ψ τ P K n
    simpa only [map_zsmul] using h
  · intro h
    rw [h, map_zsmul]

/-- **Zero of the coefficient end action recovers the original incoming primitive.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$ with epic $\tau_P$, projective $P$, integer complex $K$,
$n\in\mathbb Z$, native arrow endomorphism $a$ and original $e:P\to P$
with $(a_L)_P=\Phi(e)$. For an actual original cycle $f:P\to K^n$,
$r_\tau([f]);H^n((a_R)_K)=0$ if and only if some original
$b:P\to K^{n-1}$ satisfies $b;d_K^{n-1,n}=e;f$.
The actual native single-source cocycle and boundary criterion supply the primitive.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_boundary_iff [Ψ.Faithful] [Epi (τ.app P)]
    (a : End (Arrow.mk τ)) (e : P ⟶ P) (he : a.asHom.left.app P = Φ.map e)
    (f : P ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    coefficientHomologyReadout Φ Ψ τ P K n
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n = 0 ↔
      ∃ b : P ⟶ K.X (n - 1), b ≫ K.d (n - 1) n = e ≫ f := by
  rw [coefficientHomologyReadout_arrowEnd_original_source Φ Ψ τ P K n a e he,
    coefficientHomologyReadout_reflects_zero Φ Ψ τ P K n,
    CohomologyClass.precompAddHom_mk, ← Cocycle.fromSingleMk_precomp,
    CohomologyClass.mk_eq_zero_iff,
    Cocycle.fromSingleMk_mem_coboundaries_iff (e ≫ f) (zero_add n)
      (n + 1) rfl (by rw [Category.assoc, hf, comp_zero]) (n - 1) (by omega)]

end CochainComplex.HomComplex
