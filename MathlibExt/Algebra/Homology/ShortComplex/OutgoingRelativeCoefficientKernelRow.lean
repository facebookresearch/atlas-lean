/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientArrowOneSidedMaps
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientArrowComparisonComposition
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Actual relative coefficient kernel rows of an ordered coefficient triangle

Let C have zero morphisms, D be abelian and F,G,H:C⥤D be arbitrary
functors. For τ:F⟶G,υ:G⟶H and S:ShortComplex C, use the native
cokernel maps qτ,qυ on S.f. The native composition sequence gives the
exact head row ker(qτ)→ker(qτqυ)→ker(qυ). Its middle object is
canonically ker(q_{τυ}). The row is short exact when τ.app S.X₂ is
epic; no condition on υ is needed for this conclusion.

The actual maps preserve the native head row through its earned
middle-object chart. No source exactness, zero preservation by the
coefficient functors or expected composite-object isomorphism is supplied.

Source: native kernelCokernelCompSequence and actual coefficient cokernel-map composition.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The native relative middle kernel is the actual composite-coefficient kernel.**

For C,D,S,F,G,H,τ,υ as above, let R be the native sequence of qτ,qυ. Then
\[
 R_1\cong\ker(q_{\tau\upsilon}).
\]
The actual equality q_{τυ}=qτqυ constructs the kernel chart.

Source: coefficientCokernelMap_comp and native kernelIsoOfEq. -/
noncomputable def coefficientCokernelCompositeRelativeKernelIso
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    let qτ := cokernel.map (F.map S.f) (G.map S.f)
      (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
    let qυ := cokernel.map (G.map S.f) (H.map S.f)
      (υ.app S.X₁) (υ.app S.X₂) (υ.naturality S.f)
    (kernelCokernelCompSequence qτ qυ).obj' 1 ≅
      kernel (cokernel.map (F.map S.f) (H.map S.f)
        ((τ ≫ υ).app S.X₁) ((τ ≫ υ).app S.X₂) ((τ ≫ υ).naturality S.f)) := by
  change kernel (_ ≫ _) ≅ kernel _
  exact kernelIsoOfEq (coefficientCokernelMap_comp S τ υ).symm

/-- **The native relative kernel row is short exact from an epic first middle component.**

For the same data with Epi(τ.app S.X₂), the actual native head row is
\[
 0\to\ker(q_\tau)\to\ker(q_\tau q_\upsilon)\to\ker(q_\upsilon)\to0.
\]
The following native cokernel of qτ is zero, which earns the last epimorphism.

Source: native six-term exactness and the actual one-component cokernel-map test. -/
lemma coefficientCokernelNativeKernelRow_shortExact
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H)
    [Epi (τ.app S.X₂)] :
    let qτ := cokernel.map (F.map S.f) (G.map S.f)
      (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
    let qυ := cokernel.map (G.map S.f) (H.map S.f)
      (υ.app S.X₁) (υ.app S.X₂) (υ.naturality S.f)
    let R := kernelCokernelCompSequence qτ qυ
    let hR := kernelCokernelCompSequence_exact qτ qυ
    (R.sc' hR.toIsComplex 0 1 2).ShortExact := by
  let qτ := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  let qυ := cokernel.map (G.map S.f) (H.map S.f)
    (υ.app S.X₁) (υ.app S.X₂) (υ.naturality S.f)
  let R := kernelCokernelCompSequence qτ qυ
  let hR := kernelCokernelCompSequence_exact qτ qυ
  letI : Epi qτ := coefficientCokernelMap_epi_of_middle_component S τ
  have hz := isZero_cokernel_of_epi qτ
  have h23 : R.map' 2 3 = 0 := hz.eq_of_tgt _ _
  have he : Epi (R.map' 1 2) :=
    (exact_iff_epi (R.sc' hR.toIsComplex 1 2 3) h23).mp
      (hR.exact' 1 2 3 rfl rfl (by decide))
  exact ShortExact.mk' (hR.exact' 0 1 2 rfl rfl (by decide)) inferInstance he

/-- **The displayed composite-coefficient kernel row retains the actual native arrows.**

For arbitrary S and τ,υ, replace only the native middle object by its chart
e:R₁≅ker(q_{τυ}). The displayed maps are
\[
 R_{01}e.\mathrm{hom},\qquad e.\mathrm{inv}R_{12}.
\]
Their zero-composite law follows from the original native row.

Source: the actual middle kernel chart and native six-term head row. -/
noncomputable def outgoingRelativeCoefficientKernelRow
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    ShortComplex D := by
  let qτ := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  let qυ := cokernel.map (G.map S.f) (H.map S.f)
    (υ.app S.X₁) (υ.app S.X₂) (υ.naturality S.f)
  let R := kernelCokernelCompSequence qτ qυ
  let hR := kernelCokernelCompSequence_exact qτ qυ
  let N := R.sc' hR.toIsComplex 0 1 2
  let e := coefficientCokernelCompositeRelativeKernelIso S τ υ
  exact .mk (N.f ≫ e.hom) (e.inv ≫ N.g)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc, N.zero])

/-- **The displayed relative kernel row is canonically the actual native head row.**

For C,D,S,F,G,H,τ,υ and N=R.sc'(0,1,2),
\[
 N\cong\mathrm{outgoingRelativeCoefficientKernelRow}(S,\tau,\upsilon).
\]
The end components are identities; only the earned middle kernel chart is inserted.

Source: native ShortComplex.isoMk and the actual composite-coefficient kernel chart. -/
noncomputable def outgoingRelativeCoefficientKernelRowIso
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    let qτ := cokernel.map (F.map S.f) (G.map S.f)
      (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
    let qυ := cokernel.map (G.map S.f) (H.map S.f)
      (υ.app S.X₁) (υ.app S.X₂) (υ.naturality S.f)
    let R := kernelCokernelCompSequence qτ qυ
    let hR := kernelCokernelCompSequence_exact qτ qυ
    R.sc' hR.toIsComplex 0 1 2 ≅ outgoingRelativeCoefficientKernelRow S τ υ :=
  ShortComplex.isoMk (Iso.refl _) (coefficientCokernelCompositeRelativeKernelIso S τ υ)
    (Iso.refl _) (by simp [outgoingRelativeCoefficientKernelRow])
    (by simp [outgoingRelativeCoefficientKernelRow, Category.assoc])

/-- **The actual composite-coefficient kernel row is short exact.**

For the same original data with Epi(τ.app S.X₂),
\[
 \mathrm{outgoingRelativeCoefficientKernelRow}(S,\tau,\upsilon).\mathrm{ShortExact}.
\]
The property is transported through the constructed row isomorphism.

Source: coefficientCokernelNativeKernelRow_shortExact and native shortExact_of_iso. -/
lemma outgoingRelativeCoefficientKernelRow_shortExact
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H)
    [Epi (τ.app S.X₂)] : (outgoingRelativeCoefficientKernelRow S τ υ).ShortExact :=
  shortExact_of_iso (outgoingRelativeCoefficientKernelRowIso S τ υ)
    (coefficientCokernelNativeKernelRow_shortExact S τ υ)

end CategoryTheory.ShortComplex
