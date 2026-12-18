/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientCompositionWeakPreservation
public import MathlibExtTest.CategoryTheory.Abelian.UnboundedTensorIncomingCoefficientDefect
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

/-!
# A genuine unbounded nonflat two-coefficient incoming defect sequence

In ModuleCat.{0} ℤ reuse original integralFourComplex K₄ and
F₄=(-)⊗[ℤ](ZMod 4)². The actual degree-zero native ShortComplex S=K₄.sc 0
is exact with incoming arrow zero, and its F₄ defect is nonzero. The second
coefficient G is the native additive forgetful functor to AddCommGrpCat.{0}.

The actual F₄ source arrow is zero, so its kernel diagram is preserved by G.
The direct F₄⋙G defect is G of the original nonzero defect; faithfulness of
the actual forgetful functor keeps it nonzero. The native six-term sequence
is exact, its last object is zero and its middle cokernel maps give the
original two-coefficient defect. No projectivity or expected defect isomorphism is supplied.

Source: actual unbounded tensor defect and native coefficient-comparison composition sequence.
-/

public section

namespace CategoryTheory.UnboundedTensorForgetCoefficientSequence

open CategoryTheory CategoryTheory.Limits
open CochainComplex HomologicalComplex ComplexShape
open NonsplitIntegralHomTensorBoundary

local notation "K₄" => NonflatCoincidentSmartCutObstruction.integralFourComplex
local notation "F₄" => NonsplitCorrectSideTruncationComparisons.tensorCoefficient

/-- **The second coefficient is the actual native additive forgetful functor.**

For integral modules define
\[
 G:\mathrm{ModuleCat}_{\mathbb Z}\longrightarrow\mathrm{AddCommGrpCat}
\]
by native forget₂. Its objects and maps are the original underlying additive groups.

Source: native ModuleCat forget₂ and AddCommGrpCat. -/
def additiveForgetCoefficient : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _

/-- **The original nonflat coefficient makes the actual source second arrow zero.**

For S=K₄.sc 0 and original F₄,
\[
 F_4(S.g)=0.
\]
The arrow is the original tensor of ×4, without changing any K₄ term.

Source: integralFourComplex defining data and original tensor_fourEmbedding_zero. -/
lemma tensor_source_arrow_zero : F₄.map (K₄.sc 0).g = 0 := by
  change F₄.map (K₄.d 0 1) = 0
  rw [NonflatCoincidentSmartCutObstruction.integralFourComplex, CochainComplex.of_d, if_pos rfl]
  exact tensor_fourEmbedding_zero

/-- **The actual second coefficient preserves this concrete mapped-kernel diagram.**

For original S,F₄ and native G,
\[
 G\text{ preserves }\ker(F_4(S.g)).
\]
This is the preserved kernel of the actual zero tensor arrow, not a global premise.

Source: tensor_source_arrow_zero and native preservesKernel_zero'. -/
lemma forget_preserves_actual_tensor_kernel :
    PreservesLimit (parallelPair (F₄.map (K₄.sc 0).g) 0) additiveForgetCoefficient :=
  preservesKernel_zero' additiveForgetCoefficient _ tensor_source_arrow_zero

/-- **The actual direct tensor/forgetful defect is the additive image of the original tensor
defect.**

For original S=K₄.sc 0, nonflat F₄ and native G, the actual preserved diagram gives
\[
 D_L(S,F_4\star G)\cong G(D_L(S,F_4)).
\]
The first coefficient defect is the original nonzero one and no expected model is supplied.

Source: incomingCoefficientDefectIsoCoefficient and actual one-zero source data. -/
noncomputable def actual_tensor_forget_defect_iso :
    ShortComplex.incomingCoefficientDefect (K₄.sc 0) (F₄ ⋙ additiveForgetCoefficient) ≅
      additiveForgetCoefficient.obj (ShortComplex.incomingCoefficientDefect (K₄.sc 0) F₄) := by
  letI := forget_preserves_actual_tensor_kernel
  exact ShortComplex.incomingCoefficientDefectIsoCoefficient (K₄.sc 0) F₄ additiveForgetCoefficient
    UnboundedTensorIncomingCoefficientDefect.original_four_degree_zero_exact
    UnboundedTensorIncomingCoefficientDefect.original_four_incoming_zero

/-- **The actual direct tensor/forgetful incoming defect is nonzero.**

For original S,F₄,G as above,
\[
 \neg\mathrm{IsZero}(D_L(S,F_4\star G)).
\]
The faithful native forgetful functor reflects the identity of the original nonzero tensor defect.

Source: actual_tensor_forget_defect_iso and original incoming_four_defect_not_isZero. -/
lemma actual_tensor_forget_defect_not_isZero :
    ¬ IsZero (ShortComplex.incomingCoefficientDefect (K₄.sc 0)
      (F₄ ⋙ additiveForgetCoefficient)) := by
  intro h
  have hg := IsZero.of_iso h actual_tensor_forget_defect_iso.symm
  apply UnboundedTensorIncomingCoefficientDefect.incoming_four_defect_not_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply additiveForgetCoefficient.map_injective
  rw [additiveForgetCoefficient.map_id, additiveForgetCoefficient.map_zero]
  exact hg.eq_of_src _ _

/-- **The actual six-term tensor/forgetful comparison sequence is native exact.**

For the same original unbounded S,F₄,G,
\[
 \mathrm{Exact}(K_{F_4,G}).
\]
The source is the original pair of incoming comparisons, with native connecting sign unchanged.

Source: incomingCoefficientCompositionSequence_exact. -/
lemma actual_tensor_forget_sequence_exact :
    (ShortComplex.incomingCoefficientCompositionSequence
      (K₄.sc 0) F₄ additiveForgetCoefficient).Exact :=
  ShortComplex.incomingCoefficientCompositionSequence_exact (K₄.sc 0) F₄ additiveForgetCoefficient

/-- **The actual last tensor/forgetful sequence object is zero.**

For original S,F₄,G and the native sequence,
\[
 \mathrm{IsZero}(K_5).
\]
The second comparison is an isomorphism because G preserves the actual zero tensor kernel.

Source: preserved actual kernel comparison and native isZero_cokernel_of_epi. -/
lemma actual_tensor_forget_sequence_last_isZero :
    IsZero ((ShortComplex.incomingCoefficientCompositionSequence
      (K₄.sc 0) F₄ additiveForgetCoefficient).obj 5) := by
  letI := forget_preserves_actual_tensor_kernel
  change IsZero (cokernel (kernelComparison (F₄.map (K₄.sc 0).g) additiveForgetCoefficient))
  exact isZero_cokernel_of_epi _

/-- **The actual native middle sequence object is the nonzero direct tensor/forgetful defect.**

For the same original unbounded coefficient data,
\[
 \neg\mathrm{IsZero}(K_4).
\]
The native cokernel of the actual comparison composite is identified by the
proved composition equation.

Source: incomingCoefficientCompositionMiddleIso and actual_tensor_forget_defect_not_isZero. -/
lemma actual_tensor_forget_sequence_middle_not_isZero :
    ¬ IsZero ((ShortComplex.incomingCoefficientCompositionSequence
      (K₄.sc 0) F₄ additiveForgetCoefficient).obj 4) := by
  intro h
  exact actual_tensor_forget_defect_not_isZero
    (IsZero.of_iso h (ShortComplex.incomingCoefficientCompositionMiddleIso
      (K₄.sc 0) F₄ additiveForgetCoefficient).symm)

/-- **The actual last comparison map has zero target and is not a monomorphism.**

For original S,F₄,G and native map K4→K5,
\[
 \neg\mathrm{Mono}(K_{4\to5}).
\]
Its source is the actual nonzero direct defect and its target is the actual
zero second-stage defect.

Source: actual native middle nonvanishing, last vanishing and monomorphism cancellation. -/
lemma actual_tensor_forget_last_map_not_mono :
    ¬ Mono ((ShortComplex.incomingCoefficientCompositionSequence
      (K₄.sc 0) F₄ additiveForgetCoefficient).map' 4 5) := by
  intro h
  letI := h
  apply actual_tensor_forget_sequence_middle_not_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono ((ShortComplex.incomingCoefficientCompositionSequence
    (K₄.sc 0) F₄ additiveForgetCoefficient).map' 4 5)).1
  rw [Category.id_comp, CategoryTheory.Limits.zero_comp]
  exact actual_tensor_forget_sequence_last_isZero.eq_of_tgt _ _

/-- **The same original unbounded nonflat coefficient yields the actual nonzero exact comparison
sequence.**

For K₄,F₄,G,
\[
 \neg\mathrm{PreservesFiniteLimits}(F_4),\quad \mathrm{Exact}(K_{F_4,G}),\quad
 \neg\mathrm{IsZero}(K_4),\quad\mathrm{IsZero}(K_5).
\]
The original terms, tensor arrow and forgetful coefficient are retained unchanged.

Source: original nonflatness and the actual tensor/forgetful sequence controls above. -/
lemma genuine_unbounded_nonflat_composition_sequence :
    ¬ PreservesFiniteLimits F₄ ∧
      (ShortComplex.incomingCoefficientCompositionSequence
        (K₄.sc 0) F₄ additiveForgetCoefficient).Exact ∧
      ¬ IsZero ((ShortComplex.incomingCoefficientCompositionSequence
        (K₄.sc 0) F₄ additiveForgetCoefficient).obj 4) ∧
      IsZero ((ShortComplex.incomingCoefficientCompositionSequence
        (K₄.sc 0) F₄ additiveForgetCoefficient).obj 5) :=
  ⟨RetainedNonflatSmartWindow.tensor_still_not_preservesFiniteLimits,
    actual_tensor_forget_sequence_exact, actual_tensor_forget_sequence_middle_not_isZero,
    actual_tensor_forget_sequence_last_isZero⟩

end CategoryTheory.UnboundedTensorForgetCoefficientSequence

