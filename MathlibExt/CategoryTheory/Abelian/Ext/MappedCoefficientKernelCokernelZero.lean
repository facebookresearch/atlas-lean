/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientScalarCriteria

/-!
# Actual kernel/cokernel model zero and original map-lifting criteria

The kernel relative quotient is zero exactly when every actual killed cycle is
an original source boundary, which is the original homology-map injectivity
criterion. The target-cycle cokernel quotient is zero exactly when every target
class has an original homology-map preimage. The earned charts transfer these
criteria to native categorical kernels and cokernels. Scalar invariance follows
from the actual scalar homology-map criteria, with no flatness assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **The actual kernel relative quotient is zero exactly when all killed cycles are
relative boundaries.**
For original `b,r,m`, `Z_0(b)/B_0(b)` is a zero native module object iff every
actual `z∈Z_0(b)` belongs to the original relative boundary submodule.

Source: native module object-zero criterion and actual relative quotient representatives.
-/
theorem coefficientKernelModel_zero_iff_boundaries :
    IsZero (ModuleCat.of A (coefficientKilledCycles r b m ⧸
      coefficientKilledBoundaries r b m)) ↔
      ∀ z : coefficientKilledCycles r b m, z ∈ coefficientKilledBoundaries r b m := by
  rw [ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro h
    letI := h
    intro z
    exact Submodule.Quotient.mk_eq_zero.mp (Subsingleton.elim (Submodule.Quotient.mk z) 0)
  · intro hz
    refine ⟨fun x y => ?_⟩
    refine Quotient.inductionOn' x ?_
    intro z
    refine Quotient.inductionOn' y ?_
    intro z'
    exact (Submodule.Quotient.mk_eq_zero.mpr (hz z)).trans
      (Submodule.Quotient.mk_eq_zero.mpr (hz z')).symm

/-- **Zero of the actual kernel relative quotient is injectivity of the original homology map.**
For original `b,r,m`, `Z_0(b)/B_0(b)=0` iff `H(b)` is injective, because the
actual killed-cycle predicate is exactly the original target-boundary preimage.

Source: original boundary reflection and actual relative quotient zero criterion.
-/
theorem coefficientKernelModel_zero_iff_injective :
    IsZero (ModuleCat.of A (coefficientKilledCycles r b m ⧸
      coefficientKilledBoundaries r b m)) ↔
      Function.Injective ((coefficientHomologyFunctor r m).map b).hom := by
  rw [coefficientKernelModel_zero_iff_boundaries, coefficientHomologyMap_injective_iff]
  constructor
  · intro h z hz
    exact h ⟨z, hz⟩
  · intro h z
    exact h z.val z.property

/-- **The actual target cycle-span quotient is zero exactly when all target cycles lie
in its span.**
For original `b,r,m`, the native module `Z(T)/W(b)` is zero iff every actual
target cycle belongs to the original boundary/image span.

Source: native module object-zero criterion and original quotient representatives.
-/
theorem coefficientCokernelModel_zero_iff_span :
    IsZero (ModuleCat.of A (coefficientCycles r T m ⧸ coefficientCokernelSpan r b m)) ↔
      ∀ z : coefficientCycles r T m, z ∈ coefficientCokernelSpan r b m := by
  rw [ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro h
    letI := h
    intro z
    exact Submodule.Quotient.mk_eq_zero.mp (Subsingleton.elim (Submodule.Quotient.mk z) 0)
  · intro hz
    refine ⟨fun x y => ?_⟩
    refine Quotient.inductionOn' x ?_
    intro z
    refine Quotient.inductionOn' y ?_
    intro z'
    exact (Submodule.Quotient.mk_eq_zero.mpr (hz z)).trans
      (Submodule.Quotient.mk_eq_zero.mpr (hz z')).symm

/-- **Zero of the actual target cycle-span quotient is original homology-map surjectivity.**
For original `b,r,m`, `Z(T)/W(b)=0` iff `H(b)` is surjective, using actual
target cycle representatives and the native cokernel class-range criterion.

Source: earned original target class surjectivity and actual span/kernel equality.
-/
theorem coefficientCokernelModel_zero_iff_surjective :
    IsZero (ModuleCat.of A (coefficientCycles r T m ⧸ coefficientCokernelSpan r b m)) ↔
      Function.Surjective ((coefficientHomologyFunctor r m).map b).hom := by
  rw [coefficientCokernelModel_zero_iff_span]
  constructor
  · intro hz h
    obtain ⟨z, hzh⟩ := coefficientCycleClass_surjective r T m h
    have h0 := coefficientCokernelSpan_le_kernel r b m (hz z)
    obtain ⟨x, hx⟩ := (coefficientCokernelClassMap_zero_iff_range r b m z).mp h0
    exact ⟨x, hx.trans hzh⟩
  · intro hs z
    obtain ⟨x, hx⟩ := hs ((coefficientCycleClass r T m).hom z)
    have hz := (coefficientCokernelClassMap_zero_iff_range r b m z).mpr ⟨x, hx⟩
    change z ∈ (coefficientCokernelClassMap r b m).ker at hz
    rwa [coefficientCokernelClassMap_kernel] at hz

/-- **The actual categorical homology-map kernel is zero exactly when the original map
is injective.**
For original `b,r,m`, the earned relative quotient chart transfers its actual
boundary-reflection criterion to the native categorical kernel.

Source: the earned original relative kernel chart and native object-zero transport along an iso.
-/
theorem coefficientHomologyKernel_zero_iff_injective :
    IsZero (kernel ((coefficientHomologyFunctor r m).map b)) ↔
      Function.Injective ((coefficientHomologyFunctor r m).map b).hom := by
  constructor
  · intro h
    exact (coefficientKernelModel_zero_iff_injective r b m).mp
      (h.of_iso (coefficientHomologyKernelIso r b m))
  · intro h
    exact ((coefficientKernelModel_zero_iff_injective r b m).mpr h).of_iso
      (coefficientHomologyKernelIso r b m).symm

/-- **The actual categorical homology-map cokernel is zero exactly when the original
map is surjective.**
For original `b,r,m`, its earned target cycle-span quotient chart transfers the
actual original class-lifting criterion to the native categorical cokernel.

Source: actual original cokernel chart and native object-zero transport along an iso.
-/
theorem coefficientHomologyCokernel_zero_iff_surjective :
    IsZero (cokernel ((coefficientHomologyFunctor r m).map b)) ↔
      Function.Surjective ((coefficientHomologyFunctor r m).map b).hom := by
  constructor
  · intro h
    exact (coefficientCokernelModel_zero_iff_surjective r b m).mp
      (h.of_iso (coefficientHomologyCokernelIso r b m))
  · intro h
    exact ((coefficientCokernelModel_zero_iff_surjective r b m).mpr h).of_iso
      (coefficientHomologyCokernelIso r b m).symm

variable {B : Type uB} [Ring B]

/-- **Arbitrary scalar change retains zero of the actual homology-kernel cycle quotient.**
For original `b` over `B` and `χ:A→B`, the actual kernel relative quotient is
zero before scalar change iff it is zero after the original scalar-restricted complex map.

Source: actual model-zero injectivity criterion and the earned scalar homology-map equivalence.
-/
theorem coefficientKernelModel_scalar_zero_iff (χ : A →+* B)
    {S' T' : ShortComplex (CoefficientObstructionDiagram C B)} (b' : S' ⟶ T') :
    IsZero (ModuleCat.of A (coefficientKilledCycles r
        ((restrictFunctor χ).mapShortComplex.map b') m ⧸ coefficientKilledBoundaries r
          ((restrictFunctor χ).mapShortComplex.map b') m)) ↔
      IsZero (ModuleCat.of B (coefficientKilledCycles r b' m ⧸
        coefficientKilledBoundaries r b' m)) := by
  rw [coefficientKernelModel_zero_iff_injective, coefficientKernelModel_zero_iff_injective]
  exact coefficientHomologyMap_scalar_injective_iff r χ b' m

/-- **Arbitrary scalar change retains zero of the actual homology-cokernel target cycle quotient.**
For original `b` over `B` and `χ:A→B`, the actual target boundary/image quotient
is zero before and after scalar restriction together, without a flatness premise.

Source: actual model-zero surjectivity criterion and the earned scalar homology-map equivalence.
-/
theorem coefficientCokernelModel_scalar_zero_iff (χ : A →+* B)
    {S' T' : ShortComplex (CoefficientObstructionDiagram C B)} (b' : S' ⟶ T') :
    IsZero (ModuleCat.of A (coefficientCycles r (T'.map (restrictFunctor χ)) m ⧸
        coefficientCokernelSpan r ((restrictFunctor χ).mapShortComplex.map b') m)) ↔
      IsZero (ModuleCat.of B (coefficientCycles r T' m ⧸ coefficientCokernelSpan r b' m)) := by
  rw [coefficientCokernelModel_zero_iff_surjective, coefficientCokernelModel_zero_iff_surjective]
  exact coefficientHomologyMap_scalar_surjective_iff r χ b' m

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
