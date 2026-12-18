/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorComparison
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Actual kernel and image factors after an exact faithful target functor

The native postfunctor comparison preserves zero for an exact additive target
functor. Faithfulness reflects that zero and identifies the actual original
readout kernels. Native quotient descent then gives the specified factor onto
the actual postcomposed image, with injectivity earned by the same original
kernel criterion. Fullness and mapped-source projectivity are not required.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

local instance : G.PreservesHomology := exactCoefficientPreservesHomology G

private lemma postFunctor_readout_zero_of_zero
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n)
    (hx : coefficientHomologyReadout Φ Ψ τ P K n x = 0) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x = 0 := by
  rw [coefficientHomologyReadout_postFunctor, hx, G.map_zero, zero_comp, zero_comp]

/-- **An exact faithful postfunctor reflects the actual original coefficient readout zero.**
Fix abelian $C,D,E$ with six independent object and Hom worlds, additive
$\Phi,\Psi:C\to D$, native $\tau:\Phi\to\Psi$, and additive exact faithful
$G:D\to E$. For arbitrary original $P$, integer complex $K$,
$n\in\mathbb Z$ and original class $x$,
$r_{\Phi;G,\Psi;G,\tau G}(x)=0\iff r_\tau(x)=0$.
The actual native postfunctor comparison has invertible homology comparison maps;
faithfulness then reflects $G(r_\tau(x))=0$. No fullness, original/mapped-source
projectivity or exactness of the original coefficients is assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_postFunctor_zero_iff [G.Faithful]
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x = 0 ↔
      coefficientHomologyReadout Φ Ψ τ P K n x = 0 := by
  constructor
  · intro h
    rw [coefficientHomologyReadout_postFunctor] at h
    letI : IsIso (HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) := by
      infer_instance
    have hg : G.map (coefficientHomologyReadout Φ Ψ τ P K n x) = 0 := by
      apply (cancel_mono ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv).1
      apply (cancel_mono (HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n)).1
      simpa only [zero_comp] using h
    apply G.map_injective
    simpa only [G.map_zero] using hg
  · exact postFunctor_readout_zero_of_zero Φ Ψ τ G P K n x

/-- **An exact faithful postfunctor identifies the actual original readout kernels.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact faithful $G$, arbitrary original $P$, integer
complex $K$ and $n\in\mathbb Z$, the native kernels of the original and
direct postcomposed coefficient readouts agree as subgroups of the same original
cohomology class group. The preceding actual zero criterion proves equality;
the larger target Hom groups are not identified.

Source: derived here. -/
lemma coefficientHomologyReadout_postFunctor_kernel [G.Faithful] :
    (coefficientHomologyReadout Φ Ψ τ P K n).ker =
      (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n).ker := by
  ext x
  exact (coefficientHomologyReadout_postFunctor_zero_iff Φ Ψ τ G P K n x).symm

/-- **The actual postcomposed image is a native factor of the original readout kernel quotient.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G$, arbitrary original $P$, integer complex $K$
and $n\in\mathbb Z$. The native quotient by $\ker r_\tau$ maps additively
to the actual range of $r_{\Phi;G,\Psi;G,\tau G}$ by the same original class
$[x]\mapsto r_{\Phi;G,\Psi;G,\tau G}^{\mathrm{range}}(x)$.
The actual zero-preservation formula earns descent, without faithfulness or fullness.

Source: derived here. -/
def coefficientReadout_postFunctor_range_factor :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientHomologyReadout Φ Ψ τ P K n).ker →+
        (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n).range :=
  QuotientAddGroup.lift (coefficientHomologyReadout Φ Ψ τ P K n).ker
    (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n).rangeRestrict (by
      intro x hx
      apply Subtype.ext
      exact postFunctor_readout_zero_of_zero Φ Ψ τ G P K n x hx)

/-- **The native postfunctor factor retains the actual mapped readout and comparison maps.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G$, arbitrary $P$, integer $K$,
$n\in\mathbb Z$ and original $x$, the value of the native image factor at
$[x]$ is $G(r_\tau(x));c_{G,\Psi K}^{-1};H^n(m_{\Psi,G})$.
Here $c$ and $m$ are the existing native homology and mapped-complex composition
comparisons. The original quotient generator retains the actual map.

Source: derived here. -/
lemma coefficientReadout_postFunctor_range_factor_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P K n (QuotientAddGroup.mk x)).val =
      (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
          ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv) ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n :=
  coefficientHomologyReadout_postFunctor Φ Ψ τ G P K n x

/-- **Every actual postcomposed image has its original quotient preimage.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G$, arbitrary $P$, integer $K$ and
$n\in\mathbb Z$. The native postfunctor image factor is surjective onto its
specified actual range: each original range witness gives the same quotient class.
No surjectivity onto the larger target Hom group is asserted.

Source: derived here. -/
lemma coefficientReadout_postFunctor_range_factor_surjective :
    Function.Surjective (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P K n) := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  apply Subtype.ext
  exact hx

/-- **Faithfulness makes the actual postfunctor image factor injective.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact faithful $G$, arbitrary $P$, integer $K$ and
$n\in\mathbb Z$, the specified native postfunctor image factor is injective.
Equality of compared images kills the postcomposed readout of the original
difference; faithfulness reflects its original readout zero, giving equality in
the original kernel quotient without fullness.

Source: derived here. -/
lemma coefficientReadout_postFunctor_range_factor_injective [G.Faithful] :
    Function.Injective (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P K n) := by
  intro z z' h
  refine Quotient.inductionOn₂ z z' (fun x y h => ?_) h
  have hh : coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x =
      coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n y :=
    congrArg (fun w => w.val) h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change coefficientHomologyReadout Φ Ψ τ P K n (x - y) = 0
  apply (coefficientHomologyReadout_postFunctor_zero_iff Φ Ψ τ G P K n (x - y)).1
  simp only [map_sub, hh, sub_self]

end CochainComplex.HomComplex
