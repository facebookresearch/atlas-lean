/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.IncomingRelativeCoefficientCokernelRow
public import MathlibExt.Algebra.Homology.ShortComplex.OutgoingRelativeCoefficientKernelRow
public import MathlibExt.Algebra.Homology.ShortComplex.RelativeCoefficientConnectingNormalization
public import MathlibExtTest.CategoryTheory.Abelian.UnboundedTensorZeroDefectMap
public import MathlibExtTest.CategoryTheory.Abelian.HomResidueOutgoingCoefficientDefect

/-!
# Nonzero relative coefficient rows with only one controlled transformation

Retain the original unbounded integral four complex K₄ and F₄=(-)⊗[ℤ](ZMod4)².
At S=K₄.sc0, the coefficient triangle 0:F₄⟶F₄ followed by 1_{F₄}
has a short-exact relative cokernel row with nonzero first object. Only
the final middle component is controlled; the first zero component is
not monic. Every integer term of the original K₄ stays nonzero.

For the original residue quotient outgoing source S₈ and H₄=Hom(V₄,-),
the coefficient triangle 1_{H₄} followed by 0:H₄⟶H₄ has a short-exact
relative kernel row with nonzero last object. Only the first middle
component is controlled; the final zero component is not epic.

Both rows use the actual native composition sequence and the earned
composite-object chart. No exactness of F₄ or H₄ is substituted.

Source: the original published tensor/Hom defects and actual relative coefficient rows.
-/

public section

namespace CategoryTheory.NonzeroRelativeCoefficientRows

open CategoryTheory CategoryTheory.Limits
open UnboundedTensorIncomingCoefficientDefect UnboundedTensorZeroDefectMap
open HomResidueOutgoingCoefficientDefect

local notation "K₄" => NonflatCoincidentSmartCutObstruction.integralFourComplex
local notation "F₄" => NonsplitCorrectSideTruncationComparisons.tensorCoefficient

private lemma originalFourZeroKernelMap_eq_zero :
    kernel.map (F₄.map (K₄.sc 0).g) (F₄.map (K₄.sc 0).g)
      ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₂)
      ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₃)
      ((0 : F₄ ⟶ F₄).naturality (K₄.sc 0).g) = 0 := by
  apply (cancel_mono (kernel.ι (F₄.map (K₄.sc 0).g))).1
  rw [kernel.lift_ι]
  simp

private lemma residueZeroCokernelMap_eq_zero :
    cokernel.map (homCoefficient.map outgoingResidueComplex.f)
      (homCoefficient.map outgoingResidueComplex.f)
      ((0 : homCoefficient ⟶ homCoefficient).app outgoingResidueComplex.X₁)
      ((0 : homCoefficient ⟶ homCoefficient).app outgoingResidueComplex.X₂)
      ((0 : homCoefficient ⟶ homCoefficient).naturality outgoingResidueComplex.f) = 0 := by
  apply (cancel_epi (cokernel.π (homCoefficient.map outgoingResidueComplex.f))).1
  rw [cokernel.π_desc]
  simp

/-- **The original nonflat zero-then-identity coefficient triangle has a short-exact relative row.**

For actual S=K₄.sc0,F₄ and transformations 0 then 1_{F₄},
\[
 \mathrm{incomingRelativeCoefficientCokernelRow}(S,0,1).\mathrm{ShortExact}.
\]
Only the final identity component enters the monic-component condition.

Source: incomingRelativeCoefficientCokernelRow_shortExact. -/
lemma originalFour_zero_identity_relative_row_shortExact :
    (ShortComplex.incomingRelativeCoefficientCokernelRow (K₄.sc 0)
      (0 : F₄ ⟶ F₄) (𝟙 F₄)).ShortExact :=
  ShortComplex.incomingRelativeCoefficientCokernelRow_shortExact (K₄.sc 0)
    (0 : F₄ ⟶ F₄) (𝟙 F₄)

/-- **The first object of this genuine nonflat relative row is nonzero.**

For the same original S,F₄ and the zero-then-identity triangle,
\[
 \neg\operatorname{IsZero}
   (\mathrm{incomingRelativeCoefficientCokernelRow}(S,0,1).X_1).
\]
It is canonically the actual kernel of F₄(S.g), already modeled by the nonzero incoming defect.

Source: originalFourZeroKernelMap_eq_zero and the original incoming-defect target chart. -/
lemma originalFour_zero_identity_relative_row_first_not_isZero :
    ¬ IsZero (ShortComplex.incomingRelativeCoefficientCokernelRow (K₄.sc 0)
      (0 : F₄ ⟶ F₄) (𝟙 F₄)).X₁ := by
  let k := kernel.map (F₄.map (K₄.sc 0).g) (F₄.map (K₄.sc 0).g)
    ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₂)
    ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₃)
    ((0 : F₄ ⟶ F₄).naturality (K₄.sc 0).g)
  change ¬ IsZero (cokernel k)
  intro hz
  have e : cokernel k ≅ kernel (F₄.map (K₄.sc 0).g) :=
    cokernelIsoOfEq originalFourZeroKernelMap_eq_zero ≪≫ cokernelZeroIsoTarget _ _
  have hk := IsZero.of_iso hz e.symm
  exact incoming_four_defect_not_isZero (IsZero.of_iso hk
    (ShortComplex.incomingCoefficientDefectTargetIso (K₄.sc 0) F₄
      original_four_degree_zero_exact original_four_incoming_zero))

/-- **The first uncontrolled zero coefficient is not monic at the original middle object.**

For S=K₄.sc0 and F₄,
\[
 \neg\operatorname{Mono}(0_{F_4(S.X_2)}).
\]
The relative row remains short exact because only the final component is required.

Source: the actual unbounded tensor zero-defect-map control. -/
lemma originalFour_first_zero_component_not_mono :
    ¬ Mono ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₂) :=
  zero_original_middle_component_not_mono

/-- **The original residue identity-then-zero coefficient triangle has a short-exact relative row.**

For actual S₈=outgoingResidueComplex,H₄ and transformations 1_{H₄} then zero,
\[
 \mathrm{outgoingRelativeCoefficientKernelRow}(S_8,1,0).\mathrm{ShortExact}.
\]
Only the first identity component enters the epic-component condition.

Source: outgoingRelativeCoefficientKernelRow_shortExact. -/
lemma residue_identity_zero_relative_row_shortExact :
    (ShortComplex.outgoingRelativeCoefficientKernelRow outgoingResidueComplex
      (𝟙 homCoefficient) (0 : homCoefficient ⟶ homCoefficient)).ShortExact :=
  ShortComplex.outgoingRelativeCoefficientKernelRow_shortExact outgoingResidueComplex
    (𝟙 homCoefficient) (0 : homCoefficient ⟶ homCoefficient)

/-- **The last object of this original Hom relative row is nonzero.**

For the same S₈,H₄ and identity-then-zero triangle,
\[
 \neg\operatorname{IsZero}
   (\mathrm{outgoingRelativeCoefficientKernelRow}(S_8,1,0).X_3).
\]
It is canonically coker(H₄(q)), modeled by the original nonzero outgoing Hom defect.

Source: residueZeroCokernelMap_eq_zero and the actual outgoing-defect source chart. -/
lemma residue_identity_zero_relative_row_last_not_isZero :
    ¬ IsZero (ShortComplex.outgoingRelativeCoefficientKernelRow outgoingResidueComplex
      (𝟙 homCoefficient) (0 : homCoefficient ⟶ homCoefficient)).X₃ := by
  let q := cokernel.map (homCoefficient.map outgoingResidueComplex.f)
    (homCoefficient.map outgoingResidueComplex.f)
    ((0 : homCoefficient ⟶ homCoefficient).app outgoingResidueComplex.X₁)
    ((0 : homCoefficient ⟶ homCoefficient).app outgoingResidueComplex.X₂)
    ((0 : homCoefficient ⟶ homCoefficient).naturality outgoingResidueComplex.f)
  change ¬ IsZero (kernel q)
  intro hz
  have e : kernel q ≅ cokernel (homCoefficient.map outgoingResidueComplex.f) :=
    kernelIsoOfEq residueZeroCokernelMap_eq_zero ≪≫ kernelZeroIsoSource _ _
  have hq := IsZero.of_iso hz e.symm
  exact outgoing_hom_defect_not_isZero (IsZero.of_iso hq
    (ShortComplex.outgoingCoefficientDefectSourceIso outgoingResidueComplex homCoefficient
      outgoingResidueComplex_exact rfl))

/-- **The final uncontrolled zero Hom component is not epic.**

For the original H₄ and V₄,
\[
 \neg\operatorname{Epi}(0_{H_4(V_4)}).
\]
Surjectivity onto 1_{V₄} would make that identity zero and contradict its original nonliftability.

Source: native epimorphism-surjectivity and residue_identity_no_lift. -/
lemma residue_final_zero_component_not_epi :
    ¬ Epi ((0 : homCoefficient ⟶ homCoefficient).app outgoingResidueComplex.X₂) := by
  intro he
  obtain ⟨f, hf⟩ := (AddCommGrpCat.epi_iff_surjective _).mp he (𝟙 residueFour)
  change (0 : residueFour ⟶ residueFour) = 𝟙 residueFour at hf
  exact residue_identity_no_lift ⟨0, by simpa only [CategoryTheory.Limits.zero_comp] using hf⟩

/-- **The original zero-zero tensor coefficient triangle has a genuinely nonzero
native connecting map.**

For S=K₄.sc0,F₄ and k₀ the native kernel map of the actual zero coefficient,
\[
 \delta(k_0,k_0)\ne0.
\]
The earned k₀=0 makes the kernel inclusion and cokernel projection invertible;
vanishing would force the original nonzero incoming-defect model to be zero.

Source: native negative δ_fac and the actual unbounded tensor kernel-defect chart. -/
lemma originalFour_zero_zero_relative_connecting_ne_zero :
    let k := kernel.map (F₄.map (K₄.sc 0).g) (F₄.map (K₄.sc 0).g)
      ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₂)
      ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₃)
      ((0 : F₄ ⟶ F₄).naturality (K₄.sc 0).g)
    kernelCokernelCompSequence.δ k k ≠ 0 := by
  let k := kernel.map (F₄.map (K₄.sc 0).g) (F₄.map (K₄.sc 0).g)
    ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₂)
    ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₃)
    ((0 : F₄ ⟶ F₄).naturality (K₄.sc 0).g)
  have hk : k = 0 := originalFourZeroKernelMap_eq_zero
  letI : IsIso (kernel.ι k) := kernel.ι_of_zero hk
  letI : IsIso (cokernel.π k) := cokernel.π_of_zero hk
  intro hd
  have hn : -(kernel.ι k ≫ cokernel.π k) = 0 := by
    simpa only [Preadditive.neg_comp] using (kernelCokernelCompSequence.δ_fac k k).symm.trans hd
  have hc : kernel.ι k ≫ cokernel.π k = 0 := neg_eq_zero.mp hn
  have hz : IsZero (kernel k) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono (kernel.ι k ≫ cokernel.π k)).1
    simp only [Category.id_comp, CategoryTheory.Limits.zero_comp, hc]
  have hK := IsZero.of_iso hz (asIso (kernel.ι k)).symm
  exact incoming_four_defect_not_isZero (IsZero.of_iso hK
    (ShortComplex.incomingCoefficientDefectTargetIso (K₄.sc 0) F₄
      original_four_degree_zero_exact original_four_incoming_zero))

/-- **The original zero-zero tensor connecting map has the exact native
negative-identity normalization.**

For the same actual k₀=0, let e=asIso(kernel.ι k₀) and u=asIso(cokernel.π k₀).
The original all-integer tensor model obeys
\[
 e.\mathrm{inv}\,\delta(k_0,k_0)\,u.\mathrm{inv}=-1_{\ker(F_4(S.g))}.
\]
Both charts are earned from the actual zero coefficient map, retaining the native sign.

Source: nativeZeroEndomorphismConnecting_normalized and originalFourZeroKernelMap_eq_zero. -/
lemma originalFour_zero_zero_relative_connecting_normalized :
    let k := kernel.map (F₄.map (K₄.sc 0).g) (F₄.map (K₄.sc 0).g)
      ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₂)
      ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₃)
      ((0 : F₄ ⟶ F₄).naturality (K₄.sc 0).g)
    letI : IsIso (kernel.ι k) := kernel.ι_of_zero originalFourZeroKernelMap_eq_zero
    letI : IsIso (cokernel.π k) := cokernel.π_of_zero originalFourZeroKernelMap_eq_zero
    (asIso (kernel.ι k)).inv ≫ kernelCokernelCompSequence.δ k k ≫
      (asIso (cokernel.π k)).inv = -(𝟙 (kernel (F₄.map (K₄.sc 0).g))) :=
  nativeZeroEndomorphismConnecting_normalized _ _ originalFourZeroKernelMap_eq_zero

/-- **Actual nonzero relative rows coexist with uncontrolled noninvertible coefficients.**

For the unchanged original K₄,F₄,S₈,H₄, both displayed relative rows are short exact,
their first and last objects respectively are nonzero, and
\[
 (\forall i\in\mathbb Z, K_4.X_i\ne0),\qquad
 \neg\mathrm{Mono}(0_{F_4(S.X_2)}),\qquad
 \neg\mathrm{Epi}(0_{H_4(V_4)}).
\]
The actual one-controlled-component hypotheses suffice for these original native rows.

Source: the preceding earned relative-row and original unbounded controls. -/
lemma genuine_nonzero_relative_rows :
    (ShortComplex.incomingRelativeCoefficientCokernelRow (K₄.sc 0)
      (0 : F₄ ⟶ F₄) (𝟙 F₄)).ShortExact ∧
      ¬ IsZero (ShortComplex.incomingRelativeCoefficientCokernelRow (K₄.sc 0)
        (0 : F₄ ⟶ F₄) (𝟙 F₄)).X₁ ∧
      (ShortComplex.outgoingRelativeCoefficientKernelRow outgoingResidueComplex
        (𝟙 homCoefficient) (0 : homCoefficient ⟶ homCoefficient)).ShortExact ∧
      ¬ IsZero (ShortComplex.outgoingRelativeCoefficientKernelRow outgoingResidueComplex
        (𝟙 homCoefficient) (0 : homCoefficient ⟶ homCoefficient)).X₃ ∧
      (∀ i : ℤ, ¬ IsZero (K₄.X i)) ∧
      ¬ Mono ((0 : F₄ ⟶ F₄).app (K₄.sc 0).X₂) ∧
      ¬ Epi ((0 : homCoefficient ⟶ homCoefficient).app outgoingResidueComplex.X₂) :=
  ⟨originalFour_zero_identity_relative_row_shortExact,
    originalFour_zero_identity_relative_row_first_not_isZero,
    residue_identity_zero_relative_row_shortExact,
    residue_identity_zero_relative_row_last_not_isZero, original_four_term_not_isZero,
    originalFour_first_zero_component_not_mono, residue_final_zero_component_not_epi⟩

end CategoryTheory.NonzeroRelativeCoefficientRows
