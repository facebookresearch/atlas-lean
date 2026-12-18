/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectOneSidedTransfer
public import MathlibExtTest.CategoryTheory.Abelian.UnboundedTensorIncomingCoefficientDefect

/-!
# The zero coefficient on the original unbounded nonflat incoming defect

In ModuleCat.{0} ℤ, retain the original all-integer four complex K₄ and
F₄=(-)⊗[ℤ](ZMod4)². Put S=K₄.sc0 and use the actual zero natural
endomorphism of F₄. Its incoming-defect map is zero, whereas the actual
incoming-defect object is nonzero. Consequently this map is neither monic
nor epic. The middle zero component cannot satisfy the monic hypothesis
used to reflect incoming-zero mapped exactness.

All integer terms of K₄ remain nonzero. The mapped degree-zero short
complex is genuinely nonexact because tensor kills its multiplication-by-four
arrow. No bounded replacement or preservation of that kernel is supplied.

Source: the original published unbounded tensor defect and native kernel-map tests.
-/

public section

namespace CategoryTheory.UnboundedTensorZeroDefectMap

open CategoryTheory CategoryTheory.Limits
open UnboundedTensorIncomingCoefficientDefect

local notation "K₄" => NonflatCoincidentSmartCutObstruction.integralFourComplex
local notation "F₄" => NonsplitCorrectSideTruncationComparisons.tensorCoefficient

/-- **The actual zero coefficient acts by zero on the original incoming defect.**

For S=K₄.sc0, the original F₄ and the zero transformation 0:F₄⟶F₄,
\[
 D_L(S,0)=0.
\]
The equality is obtained from the native kernel map of the zero coefficient square.

Source: incomingCoefficientDefectMap_native_tests and kernel.lift_ι. -/
lemma zero_original_incoming_defect_map :
    ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄) = 0 := by
  apply (ShortComplex.incomingCoefficientDefectMap_native_tests (K₄.sc 0)
    (0 : F₄ ⟶ F₄) original_four_degree_zero_exact original_four_incoming_zero).1.mpr
  apply (cancel_mono (kernel.ι (F₄.map (K₄.sc 0).g))).1
  rw [kernel.lift_ι]
  simp

/-- **The zero defect map on the genuine nonflat object is not monic.**

For the same original S,F₄ and actual zero coefficient map,
\[
 \neg\operatorname{Mono}(D_L(S,0)).
\]
Monic cancellation would make the identity of the proved nonzero defect vanish.

Source: zero_original_incoming_defect_map and incoming_four_defect_not_isZero. -/
lemma zero_original_incoming_defect_not_mono :
    ¬ Mono (ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄)) := by
  intro h
  letI : Mono (ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄)) := h
  apply incoming_four_defect_not_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono
    (ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄))).1
  simp only [Category.id_comp, CategoryTheory.Limits.zero_comp,
    zero_original_incoming_defect_map]

/-- **The same actual zero defect map is not epic.**

For the original unbounded tensor defect,
\[
 \neg\operatorname{Epi}(D_L(S,0)).
\]
Epic cancellation would force the same nonzero defect object to be zero.

Source: zero_original_incoming_defect_map and the original nonzero incoming defect. -/
lemma zero_original_incoming_defect_not_epi :
    ¬ Epi (ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄)) := by
  intro h
  letI : Epi (ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄)) := h
  apply incoming_four_defect_not_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi
    (ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄))).1
  simp only [Category.comp_id, CategoryTheory.Limits.comp_zero,
    zero_original_incoming_defect_map]

/-- **The middle zero component fails the actual monic-component hypothesis.**

For S=K₄.sc0 and the actual zero coefficient,
\[
 \neg\operatorname{Mono}(0_{F_4(S.X_2)}).
\]
The claimed monic component would contradict the earned non-monic defect map.

Source: incomingCoefficientDefectMap_mono_of_component and the actual nonflat control. -/
lemma zero_original_middle_component_not_mono :
    ¬ Mono ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₂) := by
  intro h
  letI : Mono ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₂) := h
  exact zero_original_incoming_defect_not_mono
    (ShortComplex.incomingCoefficientDefectMap_mono_of_component (K₄.sc 0)
      (0 : F₄ ⟶ F₄) original_four_degree_zero_exact original_four_incoming_zero)

/-- **The all-integer nonflat control and failed zero-map tests hold together.**

For the unchanged original K₄,F₄ and S=K₄.sc0,
\[
 (\forall i\in\mathbb Z,\ K_4.X_i\ne0),\quad
 \neg(S\mathrm{map}F_4).\mathrm{Exact},\quad
 D_L(S,F_4)\ne0,\quad D_L(S,0)=0,
\]
and this actual zero defect map is neither monic nor epic.

Source: the original published unbounded defect and the preceding native-map controls. -/
lemma genuine_all_integer_nonflat_zero_map_control :
    (∀ i : ℤ, ¬ IsZero (K₄.X i)) ∧
      ¬ ((K₄.sc 0).map F₄).Exact ∧
      ¬ IsZero (ShortComplex.incomingCoefficientDefect (K₄.sc 0) F₄) ∧
      ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄) = 0 ∧
      ¬ Mono (ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄)) ∧
      ¬ Epi (ShortComplex.incomingCoefficientDefectMap (K₄.sc 0) (0 : F₄ ⟶ F₄)) :=
  ⟨original_four_term_not_isZero, tensor_four_degree_zero_not_exact,
    incoming_four_defect_not_isZero, zero_original_incoming_defect_map,
    zero_original_incoming_defect_not_mono, zero_original_incoming_defect_not_epi⟩

end CategoryTheory.UnboundedTensorZeroDefectMap
