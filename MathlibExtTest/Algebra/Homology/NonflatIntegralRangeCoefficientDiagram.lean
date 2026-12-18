/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.IntegralTwoArrowOperatorDiagram
public import MathlibExt.Algebra.Homology.OperatorDiagramCoefficientZeroCriteria

/-!
# Actual nonflat integral range diagram with a killed nonzero tensor component

The original range inclusion is monic and occurs in the native short
exact sequence. Its tensor with ZMod2 kills the retained nonzero range
class, now as an actual arrow of a finite coefficient diagram.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatIntegralRangeCoefficientDiagram

open CategoryTheory CategoryTheory.Limits

local notation "B" => IntegralRangeTwoTensorInclusion.b
local notation "M" => IntegralRangeTwoTensorInclusion.M

/-- **The finite original range diagram retains its actual inclusion.**
Let \(p=\operatorname{range}(2:\mathbb Z\to\mathbb Z)=2\mathbb Z\).
The diagram has parallel arrows zero and the native inclusion
\(i:p\to\mathbb Z\), on the original range carrier.

Source: derived here.
-/
def originalRangeDiagram : WalkingParallelPair ⥤ ModuleCat ℤ :=
  parallelPair 0 (ModuleCat.ofHom (LinearMap.range B).subtype)

/-- **The original range diagram right arrow is monic.**
For \(p=2\mathbb Z\), the original inclusion is injective by its native
subtype structure; the actual diagram arrow therefore satisfies \(\operatorname{Mono}(i)\).

Source: derived here.
-/
theorem originalRangeDiagram_right_mono :
    Mono (originalRangeDiagram.map WalkingParallelPairHom.right) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  exact IntegralRangeTwoTensorInclusion.original_range_inclusion_injective

/-- **The actual tensor coefficient diagram retains the same inclusion map.**
For \(M=\mathbb Z/2\mathbb Z\) and \(p=2\mathbb Z\), its right arrow is
the actual \(1_M\otimes i:M\otimes p\to M\otimes\mathbb Z\), not an assumed monic map.

Source: derived here.
-/
def tensorRangeDiagram : WalkingParallelPair ⥤ ModuleCat ℤ :=
  parallelPair 0 (ModuleCat.ofHom ((LinearMap.range B).subtype.lTensor M))

/-- **The nonflat tensor diagram contains the original nonzero range tensor.**
For \(w=1_M\otimes e(1)\), where \(e:\mathbb Z\simeq p\) is the published
earned rank-one range chart, the actual zero-object fiber contains \(w\ne0\).

Source: derived here.
-/
theorem tensorRangeDiagram_original_value_nonzero :
    (IntegralRangeTwoTensorInclusion.w :
      tensorRangeDiagram.obj WalkingParallelPair.zero) ≠ 0 :=
  IntegralRangeTwoTensorInclusion.w_nonzero

/-- **The actual tensor coefficient arrow kills that original nonzero value.**
For the same \(w\), the actual diagram arrow satisfies
\((1_M\otimes i)(w)=0\), while \(w\ne0\) in its original tensor carrier.

Source: derived here.
-/
theorem tensorRangeDiagram_kills_original_value :
    tensorRangeDiagram.map WalkingParallelPairHom.right
      IntegralRangeTwoTensorInclusion.w = 0 :=
  IntegralRangeTwoTensorInclusion.tensor_range_inclusion_w_zero

/-- **The actual nonflat tensor coefficient arrow is not monic.**
The original nonzero \(w\) is killed by \(1_M\otimes i\); therefore this
right diagram arrow is not monic, despite the native monicity of the original inclusion.

Source: derived here.
-/
theorem tensorRangeDiagram_right_not_mono :
    ¬ Mono (tensorRangeDiagram.map WalkingParallelPairHom.right) := by
  intro hi
  exact IntegralRangeTwoTensorInclusion.tensor_range_inclusion_not_injective
    ((ModuleCat.mono_iff_injective _).mp hi)

/-- **The original range sequence underlying the diagram is natively short exact.**
For \(p=2\mathbb Z\), the actual \(\ker(p.\mathrm{mkQ})\to\mathbb Z\to\mathbb Z/p\)
is native short exact. The tensor diagram therefore tests a genuine original exact sequence.

Source: derived here.
-/
theorem original_native_sequence_shortExact : B.range.mkQ.shortComplexKer.ShortExact :=
  IntegralRangeTwoTensorInclusion.original_range_cokernel_shortExact

/-- **The original integral quotient has no linear section.**
For the actual quotient \(q:\mathbb Z\to\mathbb Z/2\mathbb Z\), there is
no \(\mathbb Z\)-linear \(s\) with \(qs=\mathrm{id}\). Thus the finite diagram
and its tensor obstruction arise from the retained nonsplit original sequence.

Source: derived here.
-/
theorem original_native_quotient_has_no_section :
    ¬ ∃ s : (ℤ ⧸ LinearMap.range B) →ₗ[ℤ] ℤ,
      (LinearMap.range B).mkQ.comp s = LinearMap.id :=
  IntegralRangeTwoTensorInclusion.original_range_cokernel_no_section

end MathlibExtTest.NonflatIntegralRangeCoefficientDiagram
