/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PiOperatorNativeExactSequences

/-!
# Actual maps of the native operator exact sequences

An original operator square induces actual maps of the native kernel/range and
range/cokernel sequences. Their components use native domain and codomain
restriction and mapQ, retaining the original carrier maps and image witnesses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vC

namespace MathlibExt.PiOperatorExact

open CategoryTheory

variable {R : Type uR} [Ring R]
variable {C D : Type vC} [AddCommGroup C] [AddCommGroup D] [Module R C] [Module R D]

/-- **Original operator square maps the native kernel/range exact sequences.**
For \(b\in\operatorname{End}_R C\), \(c\in\operatorname{End}_R D\), and
\(g:C\to_R D\) with \(gb=cg\), the actual maps on kernel, carrier and range
give a morphism \(S_b\to S_c\) between the native shortComplexKer sequences
of \(b.\mathrm{rangeRestrict}\) and \(c.\mathrm{rangeRestrict}\).
Both carriers live in the same stated ModuleCat universe, with arbitrary ring universe.

Source: derived here.
-/
def operatorKernelRangeSequenceMap (b : Module.End R C) (c : Module.End R D)
    (g : C →ₗ[R] D) (h : g.comp b = c.comp g) :
    b.rangeRestrict.shortComplexKer ⟶ c.rangeRestrict.shortComplexKer := by
  let K := LinearMap.codRestrict c.rangeRestrict.ker
    (g.domRestrict b.rangeRestrict.ker) (fun q => by
      change c.rangeRestrict (g q) = 0
      apply Subtype.ext
      have hq : b q = 0 := congrArg Subtype.val q.property
      simpa only [LinearMap.comp_apply, hq, map_zero] using (LinearMap.congr_fun h q).symm)
  let V := LinearMap.codRestrict c.range (g.domRestrict b.range) (fun q => by
    rcases q.property with ⟨z, hz⟩
    exact ⟨g z, (LinearMap.congr_fun h z).symm.trans (congrArg g hz)⟩)
  refine ShortComplex.homMk (ModuleCat.ofHom K) (ModuleCat.ofHom g)
    (ModuleCat.ofHom V) ?_ ?_
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply Subtype.ext
    exact (LinearMap.congr_fun h q).symm

/-- **Original operator square maps the native range/cokernel exact sequences.**
For the same \(b,c,g\) and actual operator square, native codomain restriction
and mapQ give the source and target quotient components. Together with the
unchanged \(g\), they define a morphism of the native shortComplexKer sequences
of \((\operatorname{range}b).\mathrm{mkQ}\) and \((\operatorname{range}c).\mathrm{mkQ}\).

Source: derived here.
-/
def operatorRangeCokernelSequenceMap (b : Module.End R C) (c : Module.End R D)
    (g : C →ₗ[R] D) (h : g.comp b = c.comp g) :
    b.range.mkQ.shortComplexKer ⟶ c.range.mkQ.shortComplexKer := by
  have hr : b.range ≤ c.range.comap g := by
    rintro q ⟨z, rfl⟩
    exact ⟨g z, (LinearMap.congr_fun h z).symm⟩
  let K := LinearMap.codRestrict c.range.mkQ.ker
    (g.domRestrict b.range.mkQ.ker) (fun q => by
      apply (Submodule.Quotient.mk_eq_zero).mpr
      exact hr ((Submodule.Quotient.mk_eq_zero).mp q.property))
  let Q := b.range.mapQ c.range g hr
  refine ShortComplex.homMk (ModuleCat.ofHom K) (ModuleCat.ofHom g)
    (ModuleCat.ofHom Q) ?_ ?_
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    rfl

/-- **The native kernel/range sequence morphism keeps the original carrier component.**
For \(b,c,g,h\) above, its middle component is exactly ModuleCat.ofHom \(g\),
so the original coefficient map is retained in the actual exact-sequence diagram.

Source: derived here.
-/
@[simp]
theorem operatorKernelRangeSequenceMap_middle (b : Module.End R C) (c : Module.End R D)
    (g : C →ₗ[R] D) (h : g.comp b = c.comp g) :
    (operatorKernelRangeSequenceMap b c g h).τ₂ = ModuleCat.ofHom g := rfl

/-- **The native range/cokernel sequence morphism keeps the original carrier component.**
For the same original operator square, the middle component is exactly
ModuleCat.ofHom \(g\), with the native quotient component retaining its actual class map.

Source: derived here.
-/
@[simp]
theorem operatorRangeCokernelSequenceMap_middle (b : Module.End R C) (c : Module.End R D)
    (g : C →ₗ[R] D) (h : g.comp b = c.comp g) :
    (operatorRangeCokernelSequenceMap b c g h).τ₂ = ModuleCat.ofHom g := rfl

end MathlibExt.PiOperatorExact
