/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientHomologyReadout
public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveHomologyMapDetection
public import MathlibExt.Algebra.Homology.ShortComplex.ProjectiveFamilyCycleLift

/-!
# Projective-generator homology tests after arbitrary coefficient readouts

An exact faithful target and epic coefficient components on an original separating
projective family make the actual coefficient readouts injective on original classes.
Ordinary homology equality, monicity and invertibility can therefore be tested after
these readouts. Epicity requires coverage of their original image, not surjectivity
onto an unrelated mapped cohomology group. Cycle tests also characterize exactness
of the original complex without a projectivity hypothesis on mapped generators.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] [Ψ.Faithful]
  (τ : Φ ⟶ Ψ) {ι : Type uI} (P : ι → C) [∀ i, Projective (P i)]
  [∀ i, Epi (τ.app (P i))] (hP : ObjectProperty.IsSeparating (.ofObj P))
  {K L : CochainComplex C ℤ} (n : ℤ)

include hP

/-- **Ordinary homology maps agree exactly when the coefficient readouts agree.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, $\tau:\Phi\to\Psi$, an original separating projective family
$P_i$ indexed in arbitrary world $u_I$, and epic $\tau_{P_i}$.
For integer complexes $K,L$, $n\in\mathbb Z$ and $a,b:K\to L$,
$H^n(a)=H^n(b)$ if and only if $r_{\tau,P_i,L,n}(a_*x)=r_{\tau,P_i,L,n}(b_*x)$
for every original $x\in H^n\operatorname{Hom}(P_i[0],K)$ and every $i$.

Source: derived here. -/
lemma homologyMap_eq_iff_coefficient_readouts_eq (a b : K ⟶ L) :
    HomologicalComplex.homologyMap a n = HomologicalComplex.homologyMap b n ↔
      ∀ i (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n),
        coefficientHomologyReadout Φ Ψ τ (P i) L n (CohomologyClass.postcompAddHom a x) =
          coefficientHomologyReadout Φ Ψ τ (P i) L n
            (CohomologyClass.postcompAddHom b x) := by
  rw [homologyMap_eq_iff_projective_quotients_eq a b P hP]
  constructor
  · intro h i x
    rw [h i x]
  · intro h i x
    exact coefficientHomologyReadout_injective Φ Ψ τ (P i) L n (h i x)

/-- **Zero of an original homology map is detected by the actual coefficient images.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$, original separating projectives $P_i$ and epic
$\tau_{P_i}$, fix integer complexes $K,L$, $n\in\mathbb Z$ and $a:K\to L$.
Then $H^n(a)=0$ if and only if $r_{\tau,P_i,L,n}(a_*x)=0$ for all original
classes $x$ and all $i$. Neither exactness of $\Phi$ nor mapped projectivity is assumed.

Source: derived here. -/
lemma homologyMap_eq_zero_iff_coefficient_readouts_zero (a : K ⟶ L) :
    HomologicalComplex.homologyMap a n = 0 ↔
      ∀ i (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n),
        coefficientHomologyReadout Φ Ψ τ (P i) L n
          (CohomologyClass.postcompAddHom a x) = 0 := by
  rw [homologyMap_eq_zero_iff_projective_quotients_zero a P hP]
  constructor
  · intro h i x
    rw [h i x, map_zero]
  · intro h i x
    exact (coefficientHomologyReadout_reflects_zero Φ Ψ τ (P i) L n
      (CohomologyClass.postcompAddHom a x)).1 (h i x)

/-- **Monicity is equivalent to injectivity of the actual readout composites.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$, original separating projectives $P_i$ and epic
$\tau_{P_i}$. For integer complexes $K,L$, $n\in\mathbb Z$ and $a:K\to L$,
$H^n(a)$ is monic if and only if each actual additive composite
$r_{\tau,P_i,L,n}\circ a_*$ is injective on the original quotient.
The criterion does not test a larger mapped-source cohomology group.

Source: derived here. -/
lemma homologyMap_mono_iff_coefficient_readouts_injective (a : K ⟶ L) :
    Mono (HomologicalComplex.homologyMap a n) ↔ ∀ i, Function.Injective
      ((coefficientHomologyReadout Φ Ψ τ (P i) L n).comp
        (CohomologyClass.postcompAddHom a)) := by
  rw [homologyMap_mono_iff_projective_quotients_injective a P hP]
  constructor
  · intro h i x y hxy
    apply h i
    exact coefficientHomologyReadout_injective Φ Ψ τ (P i) L n hxy
  · intro h i x y hxy
    apply h i
    change coefficientHomologyReadout Φ Ψ τ (P i) L n
        (CohomologyClass.postcompAddHom a x) =
      coefficientHomologyReadout Φ Ψ τ (P i) L n (CohomologyClass.postcompAddHom a y)
    rw [hxy]

/-- **Epicity asks for coverage of the original coefficient image.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$, original separating projectives $P_i$ and epic
$\tau_{P_i}$, fix integer complexes $K,L$, $n\in\mathbb Z$ and $a:K\to L$.
Then $H^n(a)$ is epic if and only if for every original
$y\in H^n\operatorname{Hom}(P_i[0],L)$ some original $x$ satisfies
$r_{\tau,P_i,L,n}(a_*x)=r_{\tau,P_i,L,n}(y)$. This is coverage of the actual
original image; no fullness or surjectivity onto all mapped classes is required.

Source: derived here. -/
lemma homologyMap_epi_iff_coefficient_image_covered (a : K ⟶ L) :
    Epi (HomologicalComplex.homologyMap a n) ↔
      ∀ i (y : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) L n),
        ∃ x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n,
          coefficientHomologyReadout Φ Ψ τ (P i) L n (CohomologyClass.postcompAddHom a x) =
            coefficientHomologyReadout Φ Ψ τ (P i) L n y := by
  rw [homologyMap_epi_iff_projective_quotients_surjective a P hP]
  constructor
  · intro h i y
    obtain ⟨x, rfl⟩ := h i y
    exact ⟨x, rfl⟩
  · intro h i y
    obtain ⟨x, hx⟩ := h i y
    exact ⟨x, coefficientHomologyReadout_injective Φ Ψ τ (P i) L n hx⟩

/-- **Native homology invertibility has two actual coefficient tests.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$, original separating projectives $P_i$ and epic
$\tau_{P_i}$. For integer complexes $K,L$, $n\in\mathbb Z$ and $a:K\to L$,
$H^n(a)$ is invertible if and only if each original readout composite is injective
and covers the readout image of every original target class. These tests earn
invertibility of the native original homology map, without a new comparison factory.

Source: derived here. -/
lemma homologyMap_isIso_iff_coefficient_readout_tests (a : K ⟶ L) :
    IsIso (HomologicalComplex.homologyMap a n) ↔ ∀ i,
      Function.Injective ((coefficientHomologyReadout Φ Ψ τ (P i) L n).comp
        (CohomologyClass.postcompAddHom a)) ∧
      ∀ y : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) L n,
        ∃ x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n,
          coefficientHomologyReadout Φ Ψ τ (P i) L n (CohomologyClass.postcompAddHom a x) =
            coefficientHomologyReadout Φ Ψ τ (P i) L n y := by
  rw [homologyMap_isIso_iff_projective_quotients_bijective a P hP]
  constructor
  · intro h i
    constructor
    · intro x y hxy
      exact (h i).1 (coefficientHomologyReadout_injective Φ Ψ τ (P i) L n hxy)
    · intro y
      obtain ⟨x, rfl⟩ := (h i).2 y
      exact ⟨x, rfl⟩
  · intro h i
    constructor
    · intro x y hxy
      apply (h i).1
      change coefficientHomologyReadout Φ Ψ τ (P i) L n
          (CohomologyClass.postcompAddHom a x) =
        coefficientHomologyReadout Φ Ψ τ (P i) L n (CohomologyClass.postcompAddHom a y)
      rw [hxy]
    · intro y
      obtain ⟨x, hx⟩ := (h i).2 y
      exact ⟨x, coefficientHomologyReadout_injective Φ Ψ τ (P i) L n hx⟩

/-- **All-integer coefficient tests characterize the original quasi-isomorphism.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$, original separating projectives $P_i$ and epic
$\tau_{P_i}$, fix unbounded integer complexes $K,L$ and $a:K\to L$.
The native $a$ is a quasi-isomorphism if and only if the injectivity and
original-image coverage tests hold for every $n\in\mathbb Z$ and every $i$.
There is no boundedness, mapped projectivity or exactness assumption on $\Phi$.

Source: derived here. -/
lemma quasiIso_iff_coefficient_readout_tests (a : K ⟶ L) :
    HomologicalComplex.QuasiIso a ↔ ∀ n : ℤ, ∀ i,
      Function.Injective ((coefficientHomologyReadout Φ Ψ τ (P i) L n).comp
        (CohomologyClass.postcompAddHom a)) ∧
      ∀ y : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) L n,
        ∃ x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n,
          coefficientHomologyReadout Φ Ψ τ (P i) L n (CohomologyClass.postcompAddHom a x) =
            coefficientHomologyReadout Φ Ψ τ (P i) L n y := by
  rw [HomologicalComplex.quasiIso_iff]
  constructor
  · intro h n
    exact (homologyMap_isIso_iff_coefficient_readout_tests Φ Ψ τ P hP n a).1
      ((HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap a n).1 (h n))
  · intro h n
    exact (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap a n).2
      ((homologyMap_isIso_iff_coefficient_readout_tests Φ Ψ τ P hP n a).2 (h n))

/-- **Actual coefficient readouts of original cycles characterize original exactness.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$, original separating projectives $P_i$ and epic
$\tau_{P_i}$, an integer complex $K$ and $n\in\mathbb Z$.
The original $K$ is exact at $n$ if and only if every actual cycle
$f:P_i\to K^n$ has $r_{\tau,P_i,K,n}([f])=0$. The native incoming-primitive
criterion earns exactness of the original complex; a mapped differential is not
assumed to vanish.

Source: derived here. -/
lemma exactAt_iff_coefficient_cycle_readouts_zero :
    K.ExactAt n ↔ ∀ i (f : P i ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0),
      coefficientHomologyReadout Φ Ψ τ (P i) K n
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) = 0 := by
  have hp : (ComplexShape.up ℤ).prev n = n - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by change (n - 1) + 1 = n; omega)
  have hn : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  rw [K.exactAt_iff' (n - 1) n (n + 1) hp hn,
    ShortComplex.exact_iff_projective_family_cycle_lifts P hP]
  constructor
  · intro h i f hf
    obtain ⟨b, hb⟩ := h i f hf
    apply (coefficientHomologyReadout_reflects_zero Φ Ψ τ (P i) K n _).2
    apply (CohomologyClass.mk_eq_zero_iff _).2
    exact (Cocycle.fromSingleMk_mem_coboundaries_iff f
      (zero_add n) (n + 1) rfl hf (n - 1) (by omega)).2 ⟨b, hb⟩
  · intro h i f hf
    have hz := (coefficientHomologyReadout_reflects_zero Φ Ψ τ (P i) K n _).1
      (h i f hf)
    exact (Cocycle.fromSingleMk_mem_coboundaries_iff f
      (zero_add n) (n + 1) rfl hf (n - 1) (by omega)).1
      ((CohomologyClass.mk_eq_zero_iff _).1 hz)

end CochainComplex.HomComplex
