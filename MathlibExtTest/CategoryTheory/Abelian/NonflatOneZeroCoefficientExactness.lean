/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.OneZeroCoefficientExactness
public import MathlibExtTest.CategoryTheory.Abelian.RetainedNonflatSmartWindow

/-!
# A public-source one-zero exactness defect of the original nonflat coefficient

In ModuleCat.{0} ℤ reuse U=ℤ, original fourEmbedding(x)=4x and
F₄=(-)⊗[ℤ](ZMod 4)² from their actual named public owners. The native short
complex U --0→ U --×4→ U is exact because ×4 is monic. Its actual F₄ image
has both arrows zero and is nonexact because the original tensor arrow is
not monic.

The one-zero primitive criterion identifies this failure with failure to
preserve the actual ×4 kernel diagram, and with noninvertibility of the
native kernel comparison. This component depends only on native Mathlib and
already-published source owners; no unpublished window-refinement factory is copied.

Source: original tensor_fourEmbedding_not_mono and native one-zero exactness criteria.
-/

public section

namespace CategoryTheory.NonflatOneZeroCoefficientExactness

open CategoryTheory CategoryTheory.Limits
open NonsplitIntegralHomTensorBoundary

local notation "F₄" => NonsplitCorrectSideTruncationComparisons.tensorCoefficient

/-- **The original incoming-zero four-multiplication short complex is the actual native object.**

In ModuleCat.{0} ℤ, with U=ℤ and g(x)=4x, define
\[
 S:\quad U\xrightarrow{0}U\xrightarrow{g}U.
\]
The zero-composite field is the native zero-composition equation.

Source: native ShortComplex.mk and original fourEmbedding. -/
noncomputable def incomingZeroFour : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (0 : U ⟶ U) fourEmbedding (by simp)

/-- **The actual original incoming-zero short complex is exact.**

For U=ℤ and original fourEmbedding(x)=4x,
\[
 S.\mathrm{Exact}.
\]
The original second arrow is monic; no coefficient preservation is assumed.

Source: native exact_iff_mono and original Mono fourEmbedding. -/
lemma incomingZeroFour_exact : incomingZeroFour.Exact :=
  (incomingZeroFour.exact_iff_mono rfl).mpr inferInstance

/-- **The actual original nonflat coefficient makes the incoming-zero short complex nonexact.**

For the same original S and F₄=(-)⊗[ℤ](ZMod 4)²,
\[
 \neg(S.\mathrm{map}\,F_4).\mathrm{Exact}.
\]
The actual tensor of ×4 is the original proved nonmonic arrow.

Source: native exact_iff_mono and original tensor_fourEmbedding_not_mono. -/
lemma tensor_incomingZeroFour_not_exact : ¬ (incomingZeroFour.map F₄).Exact := by
  intro h
  have hf : (incomingZeroFour.map F₄).f = 0 := by
    change F₄.map (0 : U ⟶ U) = 0
    exact F₄.map_zero _ _
  exact tensor_fourEmbedding_not_mono (((incomingZeroFour.map F₄).exact_iff_mono hf).mp h)

/-- **The actual ×4 kernel diagram is not preserved by the original nonflat coefficient.**

For original F₄ and fourEmbedding : ℤ ⟶ ℤ,
\[
 \neg\mathrm{PreservesLimit}(\mathrm{parallelPair}(g,0),F_4).
\]
The failed diagram is the exact incoming-zero short complex's actual kernel diagram.

Source: one-zero primitive exactness criterion and the actual tensor nonexactness. -/
lemma tensor_four_kernel_not_preserved :
    ¬ PreservesLimit (parallelPair fourEmbedding 0) F₄ := by
  intro h
  exact tensor_incomingZeroFour_not_exact
    ((ShortComplex.map_exact_iff_preservesKernel_of_f_zero incomingZeroFour F₄
      incomingZeroFour_exact rfl).mpr h)

/-- **The actual native kernel comparison of ×4 is not an isomorphism.**

For the same original nonflat F₄ and original fourEmbedding,
\[
 \neg\mathrm{IsIso}(\operatorname{kernelComparison}(g,F_4)).
\]
The comparison measures the actual incoming-zero exactness defect.

Source: one-zero kernelComparison criterion and actual tensor nonexactness. -/
lemma tensor_four_kernelComparison_not_isIso :
    ¬ IsIso (kernelComparison fourEmbedding F₄) := by
  intro h
  exact tensor_incomingZeroFour_not_exact
    ((ShortComplex.map_exact_iff_kernelComparison_isIso_of_f_zero incomingZeroFour F₄
      incomingZeroFour_exact rfl).mpr h)

/-- **The same actual nonflat coefficient exhibits the original one-zero exactness and kernel
defects.**

For the actual original S,g,F₄,
\[
 \neg\mathrm{PreservesFiniteLimits}(F_4),\quad S.\mathrm{Exact},\quad
 \neg(S\mathrm{map}F_4).\mathrm{Exact},\quad
 \neg\mathrm{PreservesLimit}(\mathrm{parallelPair}(g,0),F_4).
\]
All three objects and the monic original ×4 arrow are reused unchanged from their public owners.

Source: original nonflatness and the three actual one-zero defect controls. -/
lemma genuine_nonflat_one_zero_defect :
    ¬ PreservesFiniteLimits F₄ ∧ incomingZeroFour.Exact ∧
      ¬ (incomingZeroFour.map F₄).Exact ∧
      ¬ PreservesLimit (parallelPair fourEmbedding 0) F₄ :=
  ⟨RetainedNonflatSmartWindow.tensor_still_not_preservesFiniteLimits,
    incomingZeroFour_exact, tensor_incomingZeroFour_not_exact, tensor_four_kernel_not_preserved⟩

end CategoryTheory.NonflatOneZeroCoefficientExactness

