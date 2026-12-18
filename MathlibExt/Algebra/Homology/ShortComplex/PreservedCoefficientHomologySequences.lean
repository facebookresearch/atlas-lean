/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservedCoefficientHomologyKernelImage
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Actual coefficient exact sequences under local native homology preservation

The three native homology charts transport the actual coefficient component
sequence on the selected original homology object to the sequence of coefficient
homology maps. The original zero-composite relation gives the mapped relation;
the native short-complex isomorphism then transports exactness and short
exactness. No mapped-sequence outcome or globally exact functor is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ShortComplex C} (h : S.LeftHomologyData)
  (Φ Ψ Ω : C ⥤ D) [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms]
  [Ω.PreservesZeroMorphisms] [h.IsPreservedBy Φ] [h.IsPreservedBy Ψ] [h.IsPreservedBy Ω]
  (τ : Φ ⟶ Ψ) (υ : Ψ ⟶ Ω)

private lemma preservedCoefficientHomology_comp_zero (w : τ ≫ υ = 0) :
    homologyMap (S.mapNatTrans τ) ≫ homologyMap (S.mapNatTrans υ) = 0 := by
  have wo : τ.app h.H ≫ υ.app h.H = 0 := by
    have hw := congrArg (fun θ : Φ ⟶ Ω => θ.app h.H) w
    simpa only [NatTrans.comp_app, NatTrans.zero_app] using hw
  have hc : (homologyMap (S.mapNatTrans τ) ≫ homologyMap (S.mapNatTrans υ)) ≫
      (h.map Ω).homologyIso.hom = 0 := by
    calc
      (homologyMap (S.mapNatTrans τ) ≫ homologyMap (S.mapNatTrans υ)) ≫
          (h.map Ω).homologyIso.hom = homologyMap (S.mapNatTrans τ) ≫
          (homologyMap (S.mapNatTrans υ) ≫ (h.map Ω).homologyIso.hom) := Category.assoc _ _ _
      _ = homologyMap (S.mapNatTrans τ) ≫ ((h.map Ψ).homologyIso.hom ≫ υ.app h.H) :=
        congrArg (fun f => homologyMap (S.mapNatTrans τ) ≫ f)
          (preservedCoefficientHomology_comm h Ψ Ω υ)
      _ = (homologyMap (S.mapNatTrans τ) ≫ (h.map Ψ).homologyIso.hom) ≫ υ.app h.H :=
        (Category.assoc _ _ _).symm
      _ = ((h.map Φ).homologyIso.hom ≫ τ.app h.H) ≫ υ.app h.H :=
        congrArg (fun f => f ≫ υ.app h.H) (preservedCoefficientHomology_comm h Φ Ψ τ)
      _ = (h.map Φ).homologyIso.hom ≫ (τ.app h.H ≫ υ.app h.H) := Category.assoc _ _ _
      _ = 0 := by rw [wo, comp_zero]
  apply (cancel_mono (h.map Ω).homologyIso.hom).1
  simpa only [zero_comp] using hc

/-- **The actual original coefficient component sequence gives the native homology zero-composite relation.**
Fix abelian $C,D$ with four independent worlds, original $S$, native left data
$h$, three zero-preserving coefficient functors $\Phi,\Psi,\Omega$ preserving
the actual outgoing kernel and boundary cokernel of $h$, and actual
$\tau:\Phi\to\Psi$, $\upsilon:\Psi\to\Omega$ with $\tau;\upsilon=0$.
Then $H(S\tau);H(S\upsilon)=0$. The three earned native charts and the
actual original component relation prove the equality, without a mapped relation premise.

Source: derived here. -/
lemma preservedCoefficientHomology_sequence_relation (w : τ ≫ υ = 0) :
    homologyMap (S.mapNatTrans τ) ≫ homologyMap (S.mapNatTrans υ) = 0 :=
  preservedCoefficientHomology_comp_zero h Φ Ψ Ω τ υ w

/-- **Exactness of the actual coefficient homology sequence is the original component exactness.**
For abelian $C,D$ with independent worlds, original $S$, native left data $h$,
three locally preserving zero-preserving coefficients, actual $\tau,\upsilon$
with zero composite, the sequence
$H(S\Phi)\xrightarrow{H(S\tau)}H(S\Psi)\xrightarrow{H(S\upsilon)}H(S\Omega)$
is exact if and only if
$\Phi(h.H)\xrightarrow{\tau_{h.H}}\Psi(h.H)\xrightarrow{\upsilon_{h.H}}\Omega(h.H)$
is exact. The native three-chart short-complex isomorphism transports exactness;
no global coefficient exactness, projectivity or mapped exactness outcome is assumed.

Source: derived here. -/
lemma preservedCoefficientHomology_sequence_exact_iff (w : τ ≫ υ = 0) :
    (ShortComplex.mk (homologyMap (S.mapNatTrans τ)) (homologyMap (S.mapNatTrans υ))
      (by exact preservedCoefficientHomology_comp_zero h Φ Ψ Ω τ υ w)).Exact ↔
      (ShortComplex.mk (τ.app h.H) (υ.app h.H) (by
        have hw := congrArg (fun θ : Φ ⟶ Ω => θ.app h.H) w
        simpa only [NatTrans.comp_app, NatTrans.zero_app] using hw)).Exact := by
  let A := ShortComplex.mk (homologyMap (S.mapNatTrans τ)) (homologyMap (S.mapNatTrans υ))
    (preservedCoefficientHomology_comp_zero h Φ Ψ Ω τ υ w)
  let B := ShortComplex.mk (τ.app h.H) (υ.app h.H) (by
    have hw := congrArg (fun θ : Φ ⟶ Ω => θ.app h.H) w
    simpa only [NatTrans.comp_app, NatTrans.zero_app] using hw)
  let e : A ≅ B := ShortComplex.isoMk (h.map Φ).homologyIso (h.map Ψ).homologyIso
    (h.map Ω).homologyIso (preservedCoefficientHomology_comm h Φ Ψ τ).symm
    (preservedCoefficientHomology_comm h Ψ Ω υ).symm
  exact exact_iff_of_iso e

/-- **Short exactness of the actual coefficient homology sequence is the original component short exactness.**
Fix abelian $C,D$ with independent worlds, original $S$, native left data $h$,
three locally preserving zero-preserving coefficient functors, actual
$\tau,\upsilon$ with zero composite. The native sequence of coefficient
homology maps is short exact if and only if its actual original component
sequence on $h.H$ is short exact. The same earned three-chart native isomorphism
transports exactness, monicity and epicity, without a desired mapped-sequence premise.

Source: derived here. -/
lemma preservedCoefficientHomology_sequence_shortExact_iff (w : τ ≫ υ = 0) :
    (ShortComplex.mk (homologyMap (S.mapNatTrans τ)) (homologyMap (S.mapNatTrans υ))
      (by exact preservedCoefficientHomology_comp_zero h Φ Ψ Ω τ υ w)).ShortExact ↔
      (ShortComplex.mk (τ.app h.H) (υ.app h.H) (by
        have hw := congrArg (fun θ : Φ ⟶ Ω => θ.app h.H) w
        simpa only [NatTrans.comp_app, NatTrans.zero_app] using hw)).ShortExact := by
  let A := ShortComplex.mk (homologyMap (S.mapNatTrans τ)) (homologyMap (S.mapNatTrans υ))
    (preservedCoefficientHomology_comp_zero h Φ Ψ Ω τ υ w)
  let B := ShortComplex.mk (τ.app h.H) (υ.app h.H) (by
    have hw := congrArg (fun θ : Φ ⟶ Ω => θ.app h.H) w
    simpa only [NatTrans.comp_app, NatTrans.zero_app] using hw)
  let e : A ≅ B := ShortComplex.isoMk (h.map Φ).homologyIso (h.map Ψ).homologyIso
    (h.map Ω).homologyIso (preservedCoefficientHomology_comm h Φ Ψ τ).symm
    (preservedCoefficientHomology_comm h Ψ Ω υ).symm
  exact shortExact_iff_of_iso e

end CategoryTheory.ShortComplex
