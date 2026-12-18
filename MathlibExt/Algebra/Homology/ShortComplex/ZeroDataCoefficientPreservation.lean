/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservedCoefficientHomologyKernelImage
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Native zero homology data preserved without global exactness

The existing native left homology data of two zero maps has the middle object as
its kernel and homology, with identity inclusion and projection. Any
zero-preserving functor preserves the actual zero kernel and zero boundary
cokernel. These native properties make the local coefficient kernel/image tests
available without a globally exact or flat coefficient.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- **Every zero-preserving coefficient preserves the actual native zero homology data.**
Fix abelian $C,D$ with four independent worlds, original short complex $S$
with actual $S.f=S.g=0$, and zero-preserving $F:C\to D$.
The existing native $h=\operatorname{LeftHomologyData.ofZeros}(S)$ is preserved
by $F$: its outgoing kernel is the zero-map kernel, and $h.f'=0$ gives the
zero boundary cokernel. Native zero kernel/cokernel preservation proves both
required properties; no flatness, additivity or global exactness is assumed.

Source: derived here. -/
lemma zeroData_isPreservedBy (hf : S.f = 0) (hg : S.g = 0) :
    (LeftHomologyData.ofZeros S hf hg).IsPreservedBy F := by
  constructor
  · exact preservesKernel_zero' F S.g hg
  · rw [LeftHomologyData.ofZeros_f']
    infer_instance

/-- **Every zero-preserving coefficient preserves the left homology of the actual zero short complex.**
For abelian $C,D$ with independent worlds, original $S$ with $S.f=S.g=0$
and zero-preserving $F:C\to D$, the native property
$F.\operatorname{PreservesLeftHomologyOf}(S)$ holds. The preceding actual
zero data preservation and the existing native `mk'` transfer this property to
all choices of left homology data, without a comparison-isomorphism premise.

Source: derived here. -/
lemma preservesLeftHomologyOf_zeros (hf : S.f = 0) (hg : S.g = 0) :
    F.PreservesLeftHomologyOf S := by
  letI : (LeftHomologyData.ofZeros S hf hg).IsPreservedBy F := zeroData_isPreservedBy S F hf hg
  exact Functor.PreservesLeftHomologyOf.mk' (F := F) (LeftHomologyData.ofZeros S hf hg)

variable (Φ Ψ : C ⥤ D) [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms]
  (τ : Φ ⟶ Ψ)

/-- **The native zero-data coefficient homology map detects the actual middle-cell component.**
Fix abelian $C,D$ with independent worlds, original $S$ with $S.f=S.g=0$,
zero-preserving $\Phi,\Psi$ and actual $\tau:\Phi\to\Psi$.
Then $H(S\tau)=0\iff\tau_{S_2}=0$. The native zero data has $H=S_2$;
the two actual zero-preservation properties earn the charts in the local
coefficient criterion, with no global exactness or source-projectivity condition.

Source: derived here. -/
lemma zeroDataCoefficientHomology_zero_iff (hf : S.f = 0) (hg : S.g = 0) :
    homologyMap (S.mapNatTrans τ) = 0 ↔ τ.app S.X₂ = 0 := by
  letI : (LeftHomologyData.ofZeros S hf hg).IsPreservedBy Φ := zeroData_isPreservedBy S Φ hf hg
  letI : (LeftHomologyData.ofZeros S hf hg).IsPreservedBy Ψ := zeroData_isPreservedBy S Ψ hf hg
  exact preservedCoefficientHomology_zero_iff (LeftHomologyData.ofZeros S hf hg) Φ Ψ τ

/-- **The native zero-data coefficient homology map detects middle-cell monicity and epicity.**
For abelian $C,D$ with independent worlds, original $S$ with $S.f=S.g=0$,
zero-preserving $\Phi,\Psi$ and actual $\tau$, one has
$\operatorname{Mono}H(S\tau)\iff\operatorname{Mono}\tau_{S_2}$ and
$\operatorname{Epi}H(S\tau)\iff\operatorname{Epi}\tau_{S_2}$.
Native zero data preservation and the earned local charts prove both criteria;
the coefficient functors need not be globally exact or additive.

Source: derived here. -/
lemma zeroDataCoefficientHomology_mono_epi_iff (hf : S.f = 0) (hg : S.g = 0) :
    (Mono (homologyMap (S.mapNatTrans τ)) ↔ Mono (τ.app S.X₂)) ∧
      (Epi (homologyMap (S.mapNatTrans τ)) ↔ Epi (τ.app S.X₂)) := by
  letI : (LeftHomologyData.ofZeros S hf hg).IsPreservedBy Φ := zeroData_isPreservedBy S Φ hf hg
  letI : (LeftHomologyData.ofZeros S hf hg).IsPreservedBy Ψ := zeroData_isPreservedBy S Ψ hf hg
  exact ⟨preservedCoefficientHomology_mono_iff (LeftHomologyData.ofZeros S hf hg) Φ Ψ τ,
    preservedCoefficientHomology_epi_iff (LeftHomologyData.ofZeros S hf hg) Φ Ψ τ⟩

end CategoryTheory.ShortComplex
