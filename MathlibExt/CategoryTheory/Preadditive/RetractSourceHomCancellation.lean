/-
Copyright \(c\) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.RetractSourceHomQuotient

/-!
# Cancellation and coefficient kernels for source restriction

For an actual source retract \(X\triangleleft Y\) in preadditive \(C\), let
\(R,E,P=E\circ R\) be the original opposite-centralizer linear hom maps.
Restriction detects equality precisely on the projector-fixed arrows.
The statements retain the actual arrows and the original centralizer coefficients.

Postcomposition by any target morphism preserves the restriction, extension,
projector and kernel diagrams. Finally, the kernel of the compressed coefficient
ring map is detected by its action on all smaller hom groups, using the identity
arrow as a genuine reader.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {X Y : C} (r : Retract X Y) (Z : C)

local notation "A" => Subring.centralizer ({retractEndProjector r} : Set (End Y))

/-- **Restriction detects exactly equality of the source-projected arrows.**
For \(f,g:Y\to Z\), \(R(f)=R(g)\) exactly when \(P(f)=P(g)\).
The reverse direction uses the original extension's injectivity.

Source: derived here.
-/
theorem retractSourceRestrict_eq_iff_projector (f g : Y ⟶ Z) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    retractSourceRestrict r Z f = retractSourceRestrict r Z g ↔
      retractSourceHomProjector r Z f = retractSourceHomProjector r Z g := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  constructor
  · intro h
    exact congrArg (retractSourceExtend r Z) h
  · intro h
    exact retractSourceExtend_injective r Z h

/-- **Original source restriction cancels on the projector-fixed arrows.**
For \(P(f)=f\) and \(P(g)=g\), equality of the smaller restrictions implies
\(f=g\). No faithfulness of a coefficient functor is assumed.

Source: derived here.
-/
theorem retractSourceRestrict_cancel_fixed (f g : Y ⟶ Z) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    retractSourceHomProjector r Z f = f → retractSourceHomProjector r Z g = g →
      retractSourceRestrict r Z f = retractSourceRestrict r Z g → f = g := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  intro hf hg h
  have hp := (retractSourceRestrict_eq_iff_projector r Z f g).1 h
  simpa only [hf, hg] using hp

/-- **The source restriction kernel has the literal original-arrow criterion.**
For \(f:Y\to Z\), membership in \(\ker R\) means precisely \(f\circ i=0\).
This identifies the kernel before choosing a quotient representative.

Source: derived here.
-/
theorem mem_retractSourceRestrict_ker (f : Y ⟶ Z) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    f ∈ (retractSourceRestrict r Z).ker ↔ r.i ≫ f = 0 := Iff.rfl

/-- **Postcomposition preserves the actual source restriction square.**
For \(f:Y\to Z\) and \(h:Z\to W\), \(R(h\circ f)=h\circ R(f)\).
The source coefficient ring and its compressed action are unchanged.

Source: derived here.
-/
theorem retractSourceRestrict_postcomp {W : C} (f : Y ⟶ Z) (h : Z ⟶ W) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    letI := retractLargerSourceHomModule r W
    letI := retractSmallerSourceHomModule r W
    retractSourceRestrict r W (f ≫ h) = retractSourceRestrict r Z f ≫ h := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  letI := retractLargerSourceHomModule r W
  letI := retractSmallerSourceHomModule r W
  exact (Category.assoc _ _ _).symm

/-- **Postcomposition preserves the actual source extension square.**
For \(f:X\to Z\) and \(h:Z\to W\), \(E(h\circ f)=h\circ E(f)\),
using the same original retraction arrow.

Source: derived here.
-/
theorem retractSourceExtend_postcomp {W : C} (f : X ⟶ Z) (h : Z ⟶ W) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    letI := retractLargerSourceHomModule r W
    letI := retractSmallerSourceHomModule r W
    retractSourceExtend r W (f ≫ h) = retractSourceExtend r Z f ≫ h := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  letI := retractLargerSourceHomModule r W
  letI := retractSmallerSourceHomModule r W
  exact (Category.assoc _ _ _).symm

/-- **The original restriction kernel is stable under every target morphism.**
For \(f\in\ker R\) and \(h:Z\to W\), one has \(h\circ f\in\ker R\).
This is earned from the actual source restriction square.

Source: derived here.
-/
theorem retractSourceRestrict_ker_postcomp {W : C} (f : Y ⟶ Z) (h : Z ⟶ W) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    letI := retractLargerSourceHomModule r W
    letI := retractSmallerSourceHomModule r W
    f ∈ (retractSourceRestrict r Z).ker →
      f ≫ h ∈ (retractSourceRestrict r W).ker := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  letI := retractLargerSourceHomModule r W
  letI := retractSmallerSourceHomModule r W
  intro hf
  change retractSourceRestrict r W (f ≫ h) = 0
  rw [retractSourceRestrict_postcomp, LinearMap.mem_ker.mp hf, zero_comp]

/-- **A zero compressed coefficient kills every original smaller hom group.**
For \(a\in\operatorname{Cent}(p)\) with \(c(a)=0\), the opposite coefficient
\(a^{\mathrm{op}}\) acts as zero on each \(f:X\to Z\).

Source: derived here.
-/
theorem retractSmallerSourceHom_smul_zero (a : A)
    (ha : retractCentralizerAction r a = 0) (f : X ⟶ Z) :
    letI := retractSmallerSourceHomModule r Z
    MulOpposite.op a • f = 0 := by
  letI := retractSmallerSourceHomModule r Z
  change (retractCentralizerAction r a).asHom ≫ f = 0
  rw [ha]
  exact zero_comp

/-- **All smaller hom-group actions detect the actual compressed coefficient kernel.**
For \(a\in\operatorname{Cent}(p)\), \(c(a)=0\) exactly when its opposite
coefficient kills every \(f:X\to Z\). The identity arrow at \(Z=X\) proves
the reverse implication, rather than a fixed-target faithfulness premise.

Source: derived here.
-/
theorem retractCentralizerAction_zero_iff_all_source_homs (a : A) :
    retractCentralizerAction r a = 0 ↔
      ∀ (Z : C) (f : X ⟶ Z),
        letI := retractSmallerSourceHomModule r Z
        MulOpposite.op a • f = 0 := by
  constructor
  · intro ha Z f
    exact retractSmallerSourceHom_smul_zero r Z a ha f
  · intro h
    have hid := h X (𝟙 X)
    apply End.ext
    change (retractCentralizerAction r a).asHom ≫ 𝟙 X = 0 at hid
    simpa only [Category.comp_id] using hid

end CategoryTheory.Limits.WeightedKernel
