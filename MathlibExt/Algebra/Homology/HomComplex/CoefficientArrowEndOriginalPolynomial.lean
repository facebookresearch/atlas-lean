/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndPolynomialReadout
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndEigenReflection

/-!
# Original finite-polynomial source actions identified by coefficient readouts

The native functor map on endomorphism monoids preserves the powers of an actual
original source endomorphism. Additivity retains finite integer polynomial weights.
Combined with the coefficient-arrow polynomial equation and the original source
readout, this identifies the native target polynomial action with original quotient
precomposition. Exact faithful targets and epic coefficient components reflect its
eigenvalue equation and actual incoming boundary primitives.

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

/-- **The finite native target polynomial is the actual original polynomial source action.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
natural $\tau$, projective $P$, integer complex $K$, $n\in\mathbb Z$, native
arrow endomorphism $a$, and original $e:P\to P$ with $(a_L)_P=\Phi(e)$.
For finite $A\subset\mathbb N$, $c:\mathbb N\to\mathbb Z$ and original class $x$,
let $E=\sum_{i\in A}c_i e^i$ and $T=H^n((a_R)_K)$. Then
$r_\tau(x);\sum_{i\in A}c_iT^i=r_\tau(E^*x)$.
The existing native functor map on endomorphisms supplies power preservation;
no new ring-map or comparison-isomorphism factory is introduced.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_original_integer_polynomial
    (a : End (Arrow.mk τ)) (e : P ⟶ P) (he : a.asHom.left.app P = Φ.map e)
    (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) =
      coefficientHomologyReadout Φ Ψ τ P K n
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map
          (∑ i ∈ A, c i • ((End.of e) ^ i).asHom)) x) := by
  have hm : Φ.map (∑ i ∈ A, c i • ((End.of e) ^ i).asHom) =
      ∑ i ∈ A, c i • ((End.of (Φ.map e)) ^ i).asHom := by
    rw [Functor.map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Functor.map_zsmul]
    have hp := congrArg End.asHom ((Φ.mapEnd P).map_pow (End.of e) i)
    exact hp
  rw [coefficientHomologyReadout_arrowEnd_integer_polynomial, he, ← hm]
  exact (coefficientHomologyReadout_source_naturality Φ Ψ τ P P
    (∑ i ∈ A, c i • ((End.of e) ^ i).asHom) K n x).symm

/-- **The actual finite-polynomial target eigenvalue reflects the original quotient equation.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$ with epic $\tau_P$, projective $P$, integer complex $K$,
$n,r\in\mathbb Z$, native $a$, original $e$ with its actual component equality,
finite $A$ and integer weights $c$, put $E=\sum_{i\in A}c_i e^i$ and
$T=H^n((a_R)_K)$. Then
$r_\tau(x);\sum_{i\in A}c_iT^i=r\,r_\tau(x)\iff E^*x=r x$.
The earned injective original readout reflects the eigenvalue equation.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_polynomial_eigenvalue_iff
    [Ψ.Faithful] [Epi (τ.app P)] (a : End (Arrow.mk τ)) (e : P ⟶ P)
    (he : a.asHom.left.app P = Φ.map e) (A : Finset ℕ) (c : ℕ → ℤ) (r : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) =
        r • coefficientHomologyReadout Φ Ψ τ P K n x ↔
      CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map
        (∑ i ∈ A, c i • ((End.of e) ^ i).asHom)) x = r • x := by
  rw [coefficientHomologyReadout_arrowEnd_original_integer_polynomial
    Φ Ψ τ P K n a e he A c x]
  constructor
  · intro h
    apply coefficientHomologyReadout_injective Φ Ψ τ P K n
    simpa only [map_zsmul] using h
  · intro h
    rw [h, map_zsmul]

/-- **The finite target polynomial kernel recovers the actual original incoming primitive.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$ with epic $\tau_P$, projective $P$, integer complex $K$,
$n\in\mathbb Z$, native $a$, original $e$ with $(a_L)_P=\Phi(e)$, finite $A$
and integer weights $c$. For a cycle $f:P\to K^n$, set
$E=\sum_{i\in A}c_i e^i$ and $T=H^n((a_R)_K)$. Then
$r_\tau([f]);\sum_{i\in A}c_iT^i=0$ if and only if an original
$b:P\to K^{n-1}$ has $b;d^{n-1,n}=E;f$.
The native single-source boundary criterion earns the actual primitive.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_polynomial_boundary_iff
    [Ψ.Faithful] [Epi (τ.app P)] (a : End (Arrow.mk τ)) (e : P ⟶ P)
    (he : a.asHom.left.app P = Φ.map e) (A : Finset ℕ) (c : ℕ → ℤ)
    (f : P ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    coefficientHomologyReadout Φ Ψ τ P K n
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) = 0 ↔
      ∃ b : P ⟶ K.X (n - 1), b ≫ K.d (n - 1) n =
        (∑ i ∈ A, c i • ((End.of e) ^ i).asHom) ≫ f := by
  rw [coefficientHomologyReadout_arrowEnd_original_integer_polynomial
      Φ Ψ τ P K n a e he A c,
    coefficientHomologyReadout_reflects_zero Φ Ψ τ P K n,
    CohomologyClass.precompAddHom_mk, ← Cocycle.fromSingleMk_precomp,
    CohomologyClass.mk_eq_zero_iff,
    Cocycle.fromSingleMk_mem_coboundaries_iff
      ((∑ i ∈ A, c i • ((End.of e) ^ i).asHom) ≫ f) (zero_add n)
      (n + 1) rfl (by rw [Category.assoc, hf, comp_zero]) (n - 1) (by omega)]

end CochainComplex.HomComplex
