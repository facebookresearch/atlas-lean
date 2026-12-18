/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.MappedQuotientNaturality

/-!
# Actual incoming primitives under a full faithful additive functor

Fullness lifts each component of a mapped cochain, and faithfulness reflects its
original differential equation. Thus an actual boundary primitive in the target
has a primitive in the source whose mapped cochain is the given one. This earns
boundary reflection and injectivity of the native degreewise quotient map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ : C ⥤ D) [Φ.Additive] [Φ.Full] [Φ.Faithful]
  {K L : CochainComplex C ℤ} {n m : ℤ}

namespace Cocycle

/-- **An actual target boundary primitive lifts with the same mapped cochain.**
Fix preadditive $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with Hom worlds
$v_C,v_D$, full faithful additive $\Phi:C\to D$, integer complexes $K,L$ and
$m,n\in\mathbb Z$. For $z\in Z^n\operatorname{Hom}(K,L)$ and an actual
$\beta\in\operatorname{Hom}^m(\Phi K,\Phi L)$ with $\delta\beta=\Phi_*z$,
there is $b\in\operatorname{Hom}^m(K,L)$ with $\delta b=z$ and $\Phi_*b=\beta$.
Fullness lifts components; native differential naturality and faithfulness prove
the original primitive equation.

Source: derived here. -/
lemma mapFunctor_boundary_primitive_lift (z : Cocycle K L n)
    (β : Cochain ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) m)
    (hβ : δ m n β = (mapFunctor Φ z : Cochain _ _ n)) :
    ∃ b : Cochain K L m, δ m n b = (z : Cochain K L n) ∧ b.map Φ = β := by
  let b : Cochain K L m := Cochain.mk (fun p q hpq => Φ.preimage (β.v p q hpq))
  have hb : b.map Φ = β := by
    ext p q hpq
    simp only [b, Cochain.map_v, Cochain.mk_v, Functor.map_preimage]
  have hδ : δ m n b = (z : Cochain K L n) := by
    have hmapped : (δ m n b).map Φ = (z : Cochain K L n).map Φ := by
      rw [← δ_map, hb]
      exact hβ
    ext p q hpq
    apply Φ.map_injective
    simpa only [Cochain.map_v] using (Cochain.congr_v hmapped p q hpq)
  exact ⟨b, hδ, hb⟩

/-- **A full faithful additive functor reflects original coboundaries.**
For preadditive $C,D$ with independent Hom worlds, full faithful additive
$\Phi:C\to D$, integer complexes $K,L$, $n\in\mathbb Z$ and native cocycle $z$,
$\Phi_*z\in B^n\operatorname{Hom}(\Phi K,\Phi L)$ if and only if
$z\in B^n\operatorname{Hom}(K,L)$. A given target primitive is lifted componentwise
and its original differential equation is reflected by faithfulness.

Source: derived here. -/
lemma mapFunctor_mem_coboundaries_iff (z : Cocycle K L n) :
    mapFunctor Φ z ∈ coboundaries ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n ↔ z ∈ coboundaries K L n := by
  constructor
  · intro h
    rw [mem_coboundaries_iff _ (n - 1) (by simp)] at h
    obtain ⟨β, hβ⟩ := h
    obtain ⟨b, hb, _⟩ := mapFunctor_boundary_primitive_lift Φ z β hβ
    rw [mem_coboundaries_iff _ (n - 1) (by simp)]
    exact ⟨b, hb⟩
  · exact mapFunctor_mem_coboundaries Φ z

end Cocycle

namespace CohomologyClass

/-- **The native quotient map of a full faithful additive functor is injective.**
Fix preadditive $C,D$ with independent Hom worlds, full faithful additive
$\Phi:C\to D$, integer complexes $K,L$ and $n\in\mathbb Z$. Actual boundary
primitive lifting proves that the earned map
$H^n_\Phi:H^n\operatorname{Hom}(K,L)\to^+H^n\operatorname{Hom}(\Phi K,\Phi L)$
is injective; no quasi-isomorphism or cohomology comparison is assumed.

Source: derived here. -/
lemma mapFunctorAddHom_injective : Function.Injective
    (mapFunctorAddHom Φ : CohomologyClass K L n → CohomologyClass _ _ n) := by
  intro x y h
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨w, rfl⟩ := y.mk_surjective
  apply (mk_eq_mk_iff z w).2
  apply (Cocycle.mapFunctor_mem_coboundaries_iff Φ (z - w)).1
  apply (mk_eq_zero_iff _).1
  rw [← mapFunctorAddHom_mk, mk_sub, map_sub, h, sub_self]

/-- **The native quotient map reflects zero under full faithful additive transport.**
For preadditive $C,D$, full faithful additive $\Phi:C\to D$, integer complexes
$K,L$, $n\in\mathbb Z$ and $x\in H^n\operatorname{Hom}(K,L)$,
$H^n_\Phi(x)=0$ if and only if $x=0$, by the earned boundary-reflection theorem.

Source: derived here. -/
lemma mapFunctorAddHom_eq_zero_iff (x : CohomologyClass K L n) :
    mapFunctorAddHom Φ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply mapFunctorAddHom_injective Φ
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

/-- **A nonzero original class remains nonzero under full faithful additive transport.**
Fix preadditive $C,D$, full faithful additive $\Phi:C\to D$, integer complexes
$K,L$ and $n\in\mathbb Z$. For an actual native class $x\ne0$,
$H^n_\Phi(x)\ne0$ follows from the lifted original boundary primitive criterion.

Source: derived here. -/
lemma mapFunctorAddHom_ne_zero (x : CohomologyClass K L n) (hx : x ≠ 0) :
    mapFunctorAddHom Φ x ≠ 0 := by
  intro h
  exact hx ((mapFunctorAddHom_eq_zero_iff Φ x).1 h)

end CohomologyClass

end CochainComplex.HomComplex
