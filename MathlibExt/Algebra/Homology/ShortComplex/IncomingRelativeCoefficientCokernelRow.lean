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
# Actual relative coefficient cokernel rows of an ordered coefficient triangle

Let C be a category with zero morphisms, D an abelian category and
F,G,H:C⥤D arbitrary functors. For τ:F⟶G,υ:G⟶H and S:ShortComplex C,
use their native kernel maps kτ,kυ on S.g. The native composition
sequence gives the exact row coker(kτ)→coker(kτkυ)→coker(kυ).
Its middle object is canonically coker(k_{τυ}) by the proved actual
coefficient composition equality. The resulting row is short exact when
υ.app S.X₂ is monic; no condition on τ is needed for this conclusion.

The displayed maps are the original native row maps with only the actual
middle-object chart inserted. No supplied exact row, coefficient exactness,
source exactness or expected composite comparison is assumed.

Source: native kernelCokernelCompSequence and actual coefficient kernel-map composition.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The native relative middle cokernel is the actual composite-coefficient cokernel.**

For C,D,S,F,G,H,τ,υ as above, let R be the native sequence of kτ,kυ. Then
\[
 R_4\cong\operatorname{coker}(k_{\tau\upsilon}).
\]
The equality k_{τυ}=kτkυ is proved from the original coefficient components.

Source: coefficientKernelMap_comp and native cokernelIsoOfEq. -/
noncomputable def coefficientKernelCompositeRelativeCokernelIso
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    let kτ := kernel.map (F.map S.g) (G.map S.g)
      (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
    let kυ := kernel.map (G.map S.g) (H.map S.g)
      (υ.app S.X₂) (υ.app S.X₃) (υ.naturality S.g)
    (kernelCokernelCompSequence kτ kυ).obj' 4 ≅
      cokernel (kernel.map (F.map S.g) (H.map S.g)
        ((τ ≫ υ).app S.X₂) ((τ ≫ υ).app S.X₃) ((τ ≫ υ).naturality S.g)) := by
  change cokernel (_ ≫ _) ≅ cokernel _
  exact cokernelIsoOfEq (coefficientKernelMap_comp S τ υ).symm

/-- **The native relative cokernel row is short exact from a monic final middle component.**

For the same data with Mono(υ.app S.X₂), the actual native tail row is
\[
 0\to\operatorname{coker}(k_\tau)\to
 \operatorname{coker}(k_\tau k_\upsilon)\to\operatorname{coker}(k_\upsilon)\to0.
\]
The native preceding kernel of kυ is zero, which earns the first monomorphism.

Source: the native six-term exact sequence and the actual one-component kernel-map test. -/
lemma coefficientKernelNativeCokernelRow_shortExact
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H)
    [Mono (υ.app S.X₂)] :
    let kτ := kernel.map (F.map S.g) (G.map S.g)
      (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
    let kυ := kernel.map (G.map S.g) (H.map S.g)
      (υ.app S.X₂) (υ.app S.X₃) (υ.naturality S.g)
    let R := kernelCokernelCompSequence kτ kυ
    let hR := kernelCokernelCompSequence_exact kτ kυ
    (R.sc' hR.toIsComplex 3 4 5).ShortExact := by
  let kτ := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  let kυ := kernel.map (G.map S.g) (H.map S.g)
    (υ.app S.X₂) (υ.app S.X₃) (υ.naturality S.g)
  let R := kernelCokernelCompSequence kτ kυ
  let hR := kernelCokernelCompSequence_exact kτ kυ
  letI : Mono kυ := coefficientKernelMap_mono_of_middle_component S υ
  have hz := isZero_kernel_of_mono kυ
  have h23 : R.map' 2 3 = 0 := hz.eq_of_src _ _
  have hm : Mono (R.map' 3 4) :=
    (exact_iff_mono (R.sc' hR.toIsComplex 2 3 4) h23).mp
      (hR.exact' 2 3 4 rfl rfl (by decide))
  exact ShortExact.mk' (hR.exact' 3 4 5 rfl rfl (by decide)) hm inferInstance

/-- **The actual composite-coefficient cokernel row uses the original native arrows.**

For arbitrary S and τ,υ, replace only the native middle object by its actual
chart e:R₄≅coker(k_{τυ}). The resulting row has maps
\[
 R_{34}e.\mathrm{hom},\qquad e.\mathrm{inv}R_{45}.
\]
Its zero-composite law is earned from the native row and the chart inverse laws.

Source: the actual middle cokernel chart and native six-term row. -/
noncomputable def incomingRelativeCoefficientCokernelRow
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    ShortComplex D := by
  let kτ := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  let kυ := kernel.map (G.map S.g) (H.map S.g)
    (υ.app S.X₂) (υ.app S.X₃) (υ.naturality S.g)
  let R := kernelCokernelCompSequence kτ kυ
  let hR := kernelCokernelCompSequence_exact kτ kυ
  let N := R.sc' hR.toIsComplex 3 4 5
  let e := coefficientKernelCompositeRelativeCokernelIso S τ υ
  exact .mk (N.f ≫ e.hom) (e.inv ≫ N.g)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc, N.zero])

/-- **The displayed relative cokernel row is canonically the actual native tail row.**

For C,D,S,F,G,H,τ,υ and the native row N=R.sc'(3,4,5),
\[
 N\cong\mathrm{incomingRelativeCoefficientCokernelRow}(S,\tau,\upsilon).
\]
The end components are identities and the middle component is the earned composite chart.

Source: native ShortComplex.isoMk and the actual middle cokernel chart. -/
noncomputable def incomingRelativeCoefficientCokernelRowIso
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    let kτ := kernel.map (F.map S.g) (G.map S.g)
      (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
    let kυ := kernel.map (G.map S.g) (H.map S.g)
      (υ.app S.X₂) (υ.app S.X₃) (υ.naturality S.g)
    let R := kernelCokernelCompSequence kτ kυ
    let hR := kernelCokernelCompSequence_exact kτ kυ
    R.sc' hR.toIsComplex 3 4 5 ≅ incomingRelativeCoefficientCokernelRow S τ υ :=
  ShortComplex.isoMk (Iso.refl _) (coefficientKernelCompositeRelativeCokernelIso S τ υ)
    (Iso.refl _) (by simp [incomingRelativeCoefficientCokernelRow])
    (by simp [incomingRelativeCoefficientCokernelRow, Category.assoc])

/-- **The displayed actual composite-coefficient cokernel row is short exact.**

For the same original data with Mono(υ.app S.X₂),
\[
 \mathrm{incomingRelativeCoefficientCokernelRow}(S,\tau,\upsilon).\mathrm{ShortExact}.
\]
The property is transported along the actual row isomorphism, with no expected row premise.

Source: coefficientKernelNativeCokernelRow_shortExact and native shortExact_of_iso. -/
lemma incomingRelativeCoefficientCokernelRow_shortExact
    (S : ShortComplex C) {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H)
    [Mono (υ.app S.X₂)] : (incomingRelativeCoefficientCokernelRow S τ υ).ShortExact :=
  shortExact_of_iso (incomingRelativeCoefficientCokernelRowIso S τ υ)
    (coefficientKernelNativeCokernelRow_shortExact S τ υ)

end CategoryTheory.ShortComplex
