/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PiOperatorExactSequenceMaps

/-!
# Composition of the original native operator exact-sequence maps

The already-published original sequence maps satisfy identity and
composition by their actual middle component and the native mono/epi
properties of the short exact sequences. Their native objects are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vM uC vC

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits MathlibExt.PiOperatorExact

/-- **Native short exact sequence maps are determined by their middle component.**
Let \(C\) be a category with zero morphisms, and \(S,T\) native short complexes. The actual
\(S.g\) is epic and the actual \(T.f\) is monic.

For short complexes \(S,T\) in a category with zero morphisms, assume the actual
\(S.g\) is epic and \(T.f\) is monic. If \(\phi_2=\psi_2\), then \(\phi=\psi\).
The two remaining components are recovered from the native commutative squares.

Source: derived here.
-/
theorem sequenceMap_ext_middle {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
    {S T : ShortComplex C} [Epi S.g] [Mono T.f] (φ ψ : S ⟶ T)
    (h : φ.τ₂ = ψ.τ₂) : φ = ψ := by
  apply ShortComplex.hom_ext
  · apply (cancel_mono T.f).mp
    rw [φ.comm₁₂, ψ.comm₁₂, h]
  · exact h
  · apply (cancel_epi S.g).mp
    rw [← φ.comm₂₃, ← ψ.comm₂₃, h]

variable {R : Type uR} [Ring R]
variable {C D E : Type vM} [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
variable [Module R C] [Module R D] [Module R E]

/-- **Composed original coefficient intertwiners keep their actual operator square.**
Let \(R\) be a ring and \(C,D,E\) be \(R\)-modules in a common carrier universe independent of the
ring universe.

Let \(b\in\operatorname{End}_R C\), \(c\in\operatorname{End}_R D\),
\(d\in\operatorname{End}_R E\), \(g:C\to D\), and \(k:D\to E\), with
\(gb=cg\) and \(kc=dk\). Then \((kg)b=d(kg)\) on the original carriers.

Source: derived here.
-/
theorem carrierIntertwiner_comp (b : Module.End R C) (c : Module.End R D)
    (d : Module.End R E) (g : C →ₗ[R] D) (k : D →ₗ[R] E)
    (hg : g.comp b = c.comp g) (hk : k.comp c = d.comp k) :
    (k.comp g).comp b = d.comp (k.comp g) := by
  calc
    (k.comp g).comp b = k.comp (g.comp b) := by rw [LinearMap.comp_assoc]
    _ = k.comp (c.comp g) := by rw [hg]
    _ = (k.comp c).comp g := by rw [LinearMap.comp_assoc]
    _ = (d.comp k).comp g := by rw [hk]
    _ = d.comp (k.comp g) := by rw [LinearMap.comp_assoc]

/-- **Original kernel/range sequence maps compose on the actual carriers.**
Let \(R\) be a ring and \(C,D,E\) be \(R\)-modules in a common carrier universe independent of the
ring universe.

For \(b,c,d,g,k,h_g,h_k\) above, the native map of \(kg\) equals the
composition of the two published maps. The source is \(\ker(b.\mathrm{rangeRestrict})\),
and the right endpoint is the actual \(\operatorname{range}d\).

Source: derived here.
-/
theorem operatorKernelRangeSequenceMap_comp (b : Module.End R C)
    (c : Module.End R D) (d : Module.End R E) (g : C →ₗ[R] D) (k : D →ₗ[R] E)
    (hg : g.comp b = c.comp g) (hk : k.comp c = d.comp k) :
    operatorKernelRangeSequenceMap b d (k.comp g) (carrierIntertwiner_comp b c d g k hg hk) =
      operatorKernelRangeSequenceMap b c g hg ≫ operatorKernelRangeSequenceMap c d k hk := by
  have hS := operatorKernelRange_shortExact b
  have hT := operatorKernelRange_shortExact d
  letI : Epi b.rangeRestrict.shortComplexKer.g := hS.epi_g
  letI : Mono d.rangeRestrict.shortComplexKer.f := hT.mono_f
  apply sequenceMap_ext_middle
  rfl

/-- **Original range/cokernel sequence maps compose on the actual quotient classes.**
Let \(R\) be a ring and \(C,D,E\) be \(R\)-modules in a common carrier universe independent of the
ring universe.

For the same \(b,c,d,g,k\), the native map associated with \(kg\) is the
composition of the published range/cokernel maps. Each endpoint remains the
actual native quotient by the original operator range.

Source: derived here.
-/
theorem operatorRangeCokernelSequenceMap_comp (b : Module.End R C)
    (c : Module.End R D) (d : Module.End R E) (g : C →ₗ[R] D) (k : D →ₗ[R] E)
    (hg : g.comp b = c.comp g) (hk : k.comp c = d.comp k) :
    operatorRangeCokernelSequenceMap b d (k.comp g) (carrierIntertwiner_comp b c d g k hg hk) =
      operatorRangeCokernelSequenceMap b c g hg ≫ operatorRangeCokernelSequenceMap c d k hk := by
  have hS := operatorRangeCokernel_shortExact b
  have hT := operatorRangeCokernel_shortExact d
  letI : Epi b.range.mkQ.shortComplexKer.g := hS.epi_g
  letI : Mono d.range.mkQ.shortComplexKer.f := hT.mono_f
  apply sequenceMap_ext_middle
  rfl

end MathlibExt.OperatorDiagram
