/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorNativeExactSequenceMapLaws
public import MathlibExt.Algebra.Homology.OperatorDiagramIntertwinerElementTransport

/-!
# Actual native operator short exact sequences assemble into diagrams

A natural endomorphism of a module diagram gives two genuine diagrams
of the published native short exact sequences. Arrow maps are exactly
their original coefficient maps; identity and composition are earned.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits MathlibExt.PiOperatorExact

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]

/-- **The original diagram arrow intertwines the pointwise operator.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(F:J\to\mathrm{Mod}_R\), \(b:F\to F\), and \(f:j\to k\), naturality
gives the actual carrier equation \(F(f)b_j=b_kF(f)\).

Source: derived here.
-/
theorem diagramArrowIntertwiner (F : J ⥤ ModuleCat.{vM} R) (b : F ⟶ F)
    {j k : J} (f : j ⟶ k) :
    (F.map f).hom.comp (b.app j).hom = (b.app k).hom.comp (F.map f).hom := by
  exact congrArg (fun t : F.obj j ⟶ F.obj k => t.hom) (b.naturality f).symm

/-- **The actual native kernel/range sequences form a diagram.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(F,b\), the object at \(j\) is the published native
\(\ker(b_j.\mathrm{rangeRestrict})\to F_j\to\operatorname{range}b_j\).
Its arrow at \(f:j\to k\) is the original sequence map of \(F(f)\).

Source: derived here.
-/
def kernelRangeSequenceDiagram (F : J ⥤ ModuleCat.{vM} R) (b : F ⟶ F) :
    J ⥤ ShortComplex (ModuleCat.{vM} R) where
  obj j := (b.app j).hom.rangeRestrict.shortComplexKer
  map f := operatorKernelRangeSequenceMap _ _ (F.map f).hom
    (diagramArrowIntertwiner F b f)
  map_id j := by
    have hS := operatorKernelRange_shortExact (b.app j).hom
    letI : Epi (b.app j).hom.rangeRestrict.shortComplexKer.g := hS.epi_g
    letI : Mono (b.app j).hom.rangeRestrict.shortComplexKer.f := hS.mono_f
    apply sequenceMap_ext_middle
    change F.map (𝟙 j) = 𝟙 (F.obj j)
    exact F.map_id j
  map_comp {j k l} f g := by
    have hS := operatorKernelRange_shortExact (b.app j).hom
    have hT := operatorKernelRange_shortExact (b.app l).hom
    letI : Epi (b.app j).hom.rangeRestrict.shortComplexKer.g := hS.epi_g
    letI : Mono (b.app l).hom.rangeRestrict.shortComplexKer.f := hT.mono_f
    apply sequenceMap_ext_middle
    change F.map (f ≫ g) = F.map f ≫ F.map g
    exact F.map_comp f g

/-- **Every object of the assembled kernel/range diagram is natively short exact.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(F,b,j\), the native range restriction is surjective, so the actual
sequence \((\mathrm{KR}(F,b))_j\) is short exact without a preservation premise.

Source: derived here.
-/
theorem kernelRangeSequenceDiagram_shortExact (F : J ⥤ ModuleCat.{vM} R)
    (b : F ⟶ F) (j : J) :
    ((kernelRangeSequenceDiagram F b).obj j).ShortExact :=
  operatorKernelRange_shortExact (b.app j).hom

/-- **The actual native range/cokernel sequences form a diagram.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(F,b\), the object at \(j\) is the native sequence
\(\ker(q_j)\to F_j\to F_j/\operatorname{range}b_j\), with \(q_j\) the actual
quotient map. Its arrow is the published map of the original coefficient \(F(f)\).

Source: derived here.
-/
def rangeCokernelSequenceDiagram (F : J ⥤ ModuleCat.{vM} R) (b : F ⟶ F) :
    J ⥤ ShortComplex (ModuleCat.{vM} R) where
  obj j := (b.app j).hom.range.mkQ.shortComplexKer
  map f := operatorRangeCokernelSequenceMap _ _ (F.map f).hom
    (diagramArrowIntertwiner F b f)
  map_id j := by
    have hS := operatorRangeCokernel_shortExact (b.app j).hom
    letI : Epi (b.app j).hom.range.mkQ.shortComplexKer.g := hS.epi_g
    letI : Mono (b.app j).hom.range.mkQ.shortComplexKer.f := hS.mono_f
    apply sequenceMap_ext_middle
    change F.map (𝟙 j) = 𝟙 (F.obj j)
    exact F.map_id j
  map_comp {j k l} f g := by
    have hS := operatorRangeCokernel_shortExact (b.app j).hom
    have hT := operatorRangeCokernel_shortExact (b.app l).hom
    letI : Epi (b.app j).hom.range.mkQ.shortComplexKer.g := hS.epi_g
    letI : Mono (b.app l).hom.range.mkQ.shortComplexKer.f := hT.mono_f
    apply sequenceMap_ext_middle
    change F.map (f ≫ g) = F.map f ≫ F.map g
    exact F.map_comp f g

/-- **Every object of the assembled range/cokernel diagram is natively short exact.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(F,b,j\), the actual quotient map \(q_j\) is surjective; hence
\((\mathrm{RC}(F,b))_j\) is short exact on its native objects.

Source: derived here.
-/
theorem rangeCokernelSequenceDiagram_shortExact (F : J ⥤ ModuleCat.{vM} R)
    (b : F ⟶ F) (j : J) :
    ((rangeCokernelSequenceDiagram F b).obj j).ShortExact :=
  operatorRangeCokernel_shortExact (b.app j).hom

end MathlibExt.OperatorDiagram
