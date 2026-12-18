/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerScalarSnake
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual module coordinates of the native graded-layer snake boundary

The native short-complex kernel and cokernel have their actual component
charts from projection functors preserving limits and colimits. Composing
them with the native module kernel and range-quotient charts gives concrete
integer-module endpoints for the original connecting map.

The coordinate reader is the actual lift formula: a right kernel element
lifted to the middle row, whose scalar image is the left-row image of x,
maps to the original quotient class of x. No boundary value is an assumed
premise, and the native concrete snake reader retains independent universes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHomLayerBockstein

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The actual right native kernel column has its concrete module chart.**
The chart identifies the right snake-kernel object with the actual
linear kernel of the right scalar endomorphism.

**Context.** The native short-complex projection preserves the actual
kernel, and the module-category kernel chart retains the original subtype.

Source: derived here. -/
def rightKernelChart (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).L₀.X₃ ≅
      ModuleCat.of ℤ (layerScalarEndomorphism X e n z).τ₃.hom.ker :=
  PreservesKernel.iso (ShortComplex.π₃) (layerScalarEndomorphism X e n z) ≪≫
    ModuleCat.kernelIsoKer (layerScalarEndomorphism X e n z).τ₃

/-- **The actual left native cokernel column has its original module quotient chart.**
The chart identifies the left snake-cokernel object with the quotient
by the actual range of the left scalar endomorphism.

**Context.** Native projection preserves cokernels, and the native
module-category range-quotient chart is used without an expected isomorphism input.

Source: derived here. -/
def leftCokernelChart (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).L₃.X₁ ≅
      ModuleCat.of ℤ ((kernelLayerRangeSequence X e n).X₁ ⧸
        (layerScalarEndomorphism X e n z).τ₁.hom.range) :=
  PreservesCokernel.iso (ShortComplex.π₁) (layerScalarEndomorphism X e n z) ≪≫
    ModuleCat.cokernelIsoRangeQuotient (layerScalarEndomorphism X e n z).τ₁

/-- **The right kernel chart retains the original subtype inclusion.**
The actual inverse chart followed by the native kernel-column map is
the original linear-kernel subtype map.

Source: derived here. -/
theorem rightKernelChart_inv_column (e : End Y) (n : ℕ) (z : ℤ) :
    (rightKernelChart X e n z).inv ≫ (layerScalarSnake X e n z).v₀₁.τ₃ =
      ModuleCat.ofHom (layerScalarEndomorphism X e n z).τ₃.hom.ker.subtype := by
  change ((ModuleCat.kernelIsoKer (layerScalarEndomorphism X e n z).τ₃).inv ≫
    (PreservesKernel.iso ShortComplex.π₃ (layerScalarEndomorphism X e n z)).inv) ≫
      (kernel.ι (layerScalarEndomorphism X e n z)).τ₃ = _
  rw [Category.assoc, PreservesKernel.iso_inv_ι, ModuleCat.kernelIsoKer_inv_kernel_ι]

/-- **The left cokernel chart retains the original quotient projection.**
The native cokernel-column map followed by its chart is the original
linear range-quotient projection on the left row.

Source: derived here. -/
theorem leftCokernelChart_column_hom (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).v₂₃.τ₁ ≫ (leftCokernelChart X e n z).hom =
      ModuleCat.ofHom (layerScalarEndomorphism X e n z).τ₁.hom.range.mkQ := by
  change (cokernel.π (layerScalarEndomorphism X e n z)).τ₁ ≫
    ((PreservesCokernel.iso ShortComplex.π₁ (layerScalarEndomorphism X e n z)).hom ≫
      (ModuleCat.cokernelIsoRangeQuotient (layerScalarEndomorphism X e n z).τ₁).hom) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]

/-- **The actual coordinate connecting map uses the original native boundary.**
The map is the right kernel inverse chart, the native snake boundary,
and the left quotient chart, in that original order.

**Context.** All three maps have been constructed from actual native
kernels, cokernels, and the original exact layer sequence.

Source: derived here. -/
def connectingCoordinates (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    ModuleCat.of ℤ (layerScalarEndomorphism X e n z).τ₃.hom.ker ⟶
      ModuleCat.of ℤ ((kernelLayerRangeSequence X e n).X₁ ⧸
        (layerScalarEndomorphism X e n z).τ₁.hom.range) :=
  ((rightKernelChart X e n z).inv ≫ nativeConnecting X e n z) ≫
    (leftCokernelChart X e n z).hom

/-- **Actual coordinate zero is equivalent to zero of the original native boundary.**
The equation \(\partial_{n,z}=0\) holds exactly when \(\delta_{n,z}=0\).

**Context.** The actual right kernel inverse and left quotient charts
are isomorphisms; native epi/mono cancellation retains the original connecting map.

Source: derived here. -/
theorem connectingCoordinates_zero_iff (e : End Y) (n : ℕ) (z : ℤ) :
    connectingCoordinates X e n z = 0 ↔ nativeConnecting X e n z = 0 := by
  constructor
  · intro h
    apply (cancel_epi (rightKernelChart X e n z).inv).mp
    apply (cancel_mono (leftCokernelChart X e n z).hom).mp
    change connectingCoordinates X e n z =
      ((rightKernelChart X e n z).inv ≫ 0) ≫ (leftCokernelChart X e n z).hom
    rw [h, comp_zero, zero_comp]
  · intro h
    rw [connectingCoordinates, h, comp_zero, zero_comp]

/-- **The coordinate boundary has the actual original lift formula.**
For \(y\) in the right scalar kernel, a middle lift \(m\) with
\(g(m)=y\), and an actual left value \(a\) with \(f(a)=z m\), the
coordinate boundary sends \(y\) to the original quotient class \([a]\).

**Context.** The two displayed equations are actual representative
and lift data in the original short exact sequence. The boundary value is
derived from the native concrete snake reader, not given as a premise.

Source: derived here. -/
theorem connectingCoordinates_apply_of_lift (e : End Y) (n : ℕ) (z : ℤ)
    (y : (layerScalarEndomorphism X e n z).τ₃.hom.ker)
    (m : (kernelLayerRangeSequence X e n).X₂)
    (a : (kernelLayerRangeSequence X e n).X₁)
    (hm : (kernelLayerRangeSequence X e n).g m = (y : _))
    (ha : (kernelLayerRangeSequence X e n).f a =
      (layerScalarEndomorphism X e n z).τ₂ m) :
    connectingCoordinates X e n z y = Submodule.Quotient.mk a := by
  have hy := congrArg (fun f : ModuleCat.of ℤ
    (layerScalarEndomorphism X e n z).τ₃.hom.ker ⟶
      (kernelLayerRangeSequence X e n).X₃ => f y)
    (rightKernelChart_inv_column (X := X) e n z)
  have hd := (layerScalarSnake X e n z).δ_apply
    ((rightKernelChart X e n z).inv y) m a (hm.trans hy.symm) ha
  have hq := congrArg (fun f : (kernelLayerRangeSequence X e n).X₁ ⟶
    ModuleCat.of ℤ ((kernelLayerRangeSequence X e n).X₁ ⧸
      (layerScalarEndomorphism X e n z).τ₁.hom.range) => f a)
    (leftCokernelChart_column_hom (X := X) e n z)
  change (leftCokernelChart X e n z).hom
    ((layerScalarSnake X e n z).δ ((rightKernelChart X e n z).inv y)) = _
  rw [hd]
  exact hq

end MathlibExt.EndHomLayerBockstein
