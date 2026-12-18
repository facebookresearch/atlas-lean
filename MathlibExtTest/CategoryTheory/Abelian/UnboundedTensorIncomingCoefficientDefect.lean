/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomologyNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.OneZeroCoefficientExactness
public import MathlibExtTest.CategoryTheory.Abelian.NonflatCoincidentSmartCutObstruction
public import MathlibExtTest.CategoryTheory.Abelian.RetainedNonflatSmartWindow

/-!
# The actual incoming coefficient defect of the original unbounded four complex

In ModuleCat.{0} ℤ reuse the actual original integralFourComplex K₄, with
ℤ in every integer degree, ×4 at 0→1 and zero other differentials. Its
degree-zero native ShortComplex is exact and has incoming arrow zero.
For original F₄=(-)⊗[ℤ](ZMod 4)² the actually mapped degree-zero homology
is nonzero. The constructed incoming coefficient defect is therefore nonzero.

The failure is the actual ×4 kernel diagram, measured by the cokernel of
kernelComparison((K₄.sc 0).g,F₄). The original noninvertible projection
coefficient τp acts on this native defect through its proved homology model.
No boundedness, source outcome, exactness of F₄ or image-projectivity is assumed.

Source: original unbounded tensor controls and actual incoming coefficient-defect homology.
-/

public section

namespace CategoryTheory.UnboundedTensorIncomingCoefficientDefect

open CategoryTheory CategoryTheory.Limits
open CochainComplex HomologicalComplex ComplexShape
open NonsplitIntegralHomTensorBoundary

local notation "K₄" => NonflatCoincidentSmartCutObstruction.integralFourComplex
local notation "F₄" => NonsplitCorrectSideTruncationComparisons.tensorCoefficient
local notation "τp" => NonflatSmartInterchangeCoefficientCube.tensorProjectionCoefficient

/-- **The original integral four complex has nonzero terms at every integer index.**

For actual K₄ with K₄^i=ℤ for all i : ℤ,
\[
 \neg\mathrm{IsZero}(K_4^i)\qquad(i\in\mathbb Z).
\]
Its original term sequence is unbounded in both directions.

Source: defining data of integralFourComplex and the native integral identity. -/
lemma original_four_term_not_isZero (i : ℤ) : ¬ IsZero (K₄.X i) := by
  change ¬ IsZero U
  intro h
  have hi : (𝟙 U) = (0 : U ⟶ U) := h.eq_of_src _ _
  have h1 : (1 : ℤ) = 0 := by
    simpa using congrArg (fun f : U ⟶ U => f.hom (1 : ℤ)) hi
  exact one_ne_zero h1

/-- **The actual degree-zero incoming differential of the original four complex is zero.**

For K₄.sc 0 the native incoming arrow is d^{−1,0}, so
\[
 (K_4.sc\,0).f=0.
\]
This uses the original two-degree placement of ×4, without changing any term.

Source: integralFourComplex defining data and native CochainComplex.of_d. -/
lemma original_four_incoming_zero : (K₄.sc 0).f = 0 := by
  change K₄.d (-1) 0 = 0
  rw [NonflatCoincidentSmartCutObstruction.integralFourComplex, CochainComplex.of_d,
    if_neg (by decide : (-1 : ℤ) ≠ 0)]

/-- **The actual degree-zero native short complex of the original four complex is exact.**

For the same original K₄,
\[
 (K_4.sc\,0).\mathrm{Exact}.
\]
Its native H^0K₄ is zero, from the original monic ×4 differential.

Source: native exact_iff_isZero_homology and integralFourComplex_homology_zero. -/
lemma original_four_degree_zero_exact : (K₄.sc 0).Exact :=
  (K₄.sc 0).exact_iff_isZero_homology.mpr
    NonflatCoincidentSmartCutObstruction.integralFourComplex_homology_zero

/-- **The actual tensor degree-zero short complex of the unbounded original is nonexact.**

For actual K₄ and original nonflat F₄,
\[
 \neg((K_4.sc\,0).\mathrm{map}\,F_4).\mathrm{Exact}.
\]
The native homology is the original nonzero H^0(F₄K₄), not a supplied defect object.

Source: native exact_iff_isZero_homology and nonflatMappedFour_homology_not_isZero. -/
lemma tensor_four_degree_zero_not_exact : ¬ ((K₄.sc 0).map F₄).Exact := by
  intro h
  exact NonflatCoincidentSmartCutObstruction.nonflatMappedFour_homology_not_isZero
    (((K₄.sc 0).map F₄).exact_iff_isZero_homology.mp h)

/-- **The actual incoming comparison defect is nonzero for the unbounded nonflat tensor client.**

For the same original K₄,F₄,
\[
 \neg\mathrm{IsZero}(D_L(K_4.sc\,0,F_4)).
\]
The constructed native defect homology model identifies the actual mapped homology.

Source: incoming coefficient-defect homology and the actual tensor nonexactness. -/
lemma incoming_four_defect_not_isZero :
    ¬ IsZero (ShortComplex.incomingCoefficientDefect (K₄.sc 0) F₄) := by
  intro h
  exact tensor_four_degree_zero_not_exact
    ((ShortComplex.map_exact_iff_incomingCoefficientDefect_isZero (K₄.sc 0) F₄
      original_four_degree_zero_exact original_four_incoming_zero).mpr h)

/-- **The actual native outgoing-arrow kernel diagram is the unbounded tensor exactness defect.**

For actual K₄,F₄ and the original degree-zero short complex,
\[
 \neg\mathrm{PreservesLimit}(\mathrm{parallelPair}((K_4.sc\,0).g,0),F_4).
\]
This is the original primitive ×4 kernel, without a global exactness premise.

Source: one-zero exactness primitive criterion and actual tensor nonexactness. -/
lemma incoming_four_kernel_not_preserved :
    ¬ PreservesLimit (parallelPair (K₄.sc 0).g 0) F₄ := by
  intro h
  exact tensor_four_degree_zero_not_exact
    ((ShortComplex.map_exact_iff_preservesKernel_of_f_zero (K₄.sc 0) F₄
      original_four_degree_zero_exact original_four_incoming_zero).mpr h)

/-- **The actual projection coefficient on the tensor client is genuinely noninvertible.**

For original τp(x,y)=(x,0) on F₄,
\[
 \neg\mathrm{IsIso}(\tau_P).
\]
Its original component on the integral single's homology is noninvertible.

Source: original projection_on_original_homology_not_isIso. -/
lemma original_projection_not_isIso : ¬ IsIso τp := by
  intro h
  letI : IsIso τp := h
  exact RetainedNonflatSmartWindow.projection_on_original_homology_not_isIso inferInstance

/-- **The original noninvertible projection preserves the actual incoming-defect homology square.**

For actual S=K₄.sc 0,F₄ and original τp, with i the constructed incoming homology model,
\[
 D_L(\tau_P)\,i.\mathrm{inv}=i.\mathrm{inv}\,H(S.\mathrm{mapNatTrans}\tau_P).
\]
The defect object is nonzero and the coefficient is the original noninvertible one.

Source: incomingCoefficientDefectHomologyIso_coefficient_naturality. -/
lemma original_projection_defect_square :
    ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) τp ≫
        (ShortComplex.incomingCoefficientDefectHomologyIso (K₄.sc 0) F₄
          original_four_degree_zero_exact original_four_incoming_zero).inv =
      (ShortComplex.incomingCoefficientDefectHomologyIso (K₄.sc 0) F₄
        original_four_degree_zero_exact original_four_incoming_zero).inv ≫
        ShortComplex.homologyMap ((K₄.sc 0).mapNatTrans τp) :=
  ShortComplex.incomingCoefficientDefectHomologyIso_coefficient_naturality
    (K₄.sc 0) τp original_four_degree_zero_exact original_four_incoming_zero

/-- **The same original unbounded nonflat complex has a genuine nonzero incoming defect.**

For actual K₄,F₄,
\[
 \neg\mathrm{PreservesFiniteLimits}(F_4),\quad
 \neg\mathrm{IsZero}(D_L(K_4.sc\,0,F_4)),\quad
 \forall i\in\mathbb Z,\ \neg\mathrm{IsZero}(K_4^i).
\]
The original differential, terms and coefficient maps are unchanged from their public owners.

Source: original nonflatness and the actual unbounded incoming-defect controls. -/
lemma genuine_unbounded_nonflat_incoming_defect :
    ¬ PreservesFiniteLimits F₄ ∧
      ¬ IsZero (ShortComplex.incomingCoefficientDefect (K₄.sc 0) F₄) ∧
      ∀ i : ℤ, ¬ IsZero (K₄.X i) :=
  ⟨RetainedNonflatSmartWindow.tensor_still_not_preservesFiniteLimits,
    incoming_four_defect_not_isZero, original_four_term_not_isZero⟩

end CategoryTheory.UnboundedTensorIncomingCoefficientDefect

