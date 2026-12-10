/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailHomologyFiltration
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Exact adjacent-tail obstructions of infinite cycles

For the actual first-layer connecting map `δ`, the inverse cycles are
`kernel (δ ≫ θ)`, where `θ` is the canonical inverse-cohomology comparison.
Their obstruction maps onto the kernel of the actual adjacent Milnor map.
The kernel of that obstruction is precisely `kernel δ`.

The epimorphism is obtained by pulling back the epimorphism onto the kernel
in the original long exact cohomology sequence. No Milnor object is set to
zero, and no bound on the complex or page is imposed. This establishes the
cycle obstruction sequence; identifying its boundary quotients with the
homology filtration is a separate step.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex.InverseCycle

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : ShortComplex C) (hS : S.ShortExact)
  {X Y M : C} (δ : X ⟶ S.X₂) (t : S.X₂ ⟶ Y)
  (j : M ⟶ Y) [Mono j] (m : S.X₁ ⟶ M)
  (hm : m ≫ j = S.f ≫ t) (w : δ ≫ t = 0)

/-- The inclusion of actual cycles into inverse cycles. -/
def actualToInverse : kernel δ ⟶ kernel (δ ≫ S.g) :=
  kernel.lift (δ ≫ S.g) (kernel.ι δ) (by
    rw [← Category.assoc, kernel.condition, zero_comp])

@[reassoc]
theorem actualToInverse_ι :
    actualToInverse S δ ≫ kernel.ι (δ ≫ S.g) = kernel.ι δ :=
  kernel.lift_ι _ _ _

instance actualToInverse_mono : Mono (actualToInverse S δ) :=
  mono_of_mono_fac (actualToInverse_ι S δ)

/-- The actual connecting map of an inverse cycle lifts into the
kernel object in the given short exact sequence. -/
def raw : kernel (δ ≫ S.g) ⟶ S.X₁ := by
  letI : Mono S.f := hS.mono_f
  exact hS.exact.lift (kernel.ι (δ ≫ S.g) ≫ δ) (by
    rw [Category.assoc, kernel.condition])

@[reassoc]
theorem raw_f :
    raw S hS δ ≫ S.f = kernel.ι (δ ≫ S.g) ≫ δ := by
  letI : Mono S.f := hS.mono_f
  exact hS.exact.lift_f _ _

/-- The obstruction of an inverse cycle vanishes under the adjacent map. -/
theorem raw_adjacent : raw S hS δ ≫ m = 0 := by
  apply (cancel_mono j).1
  rw [Category.assoc, hm, ← Category.assoc, raw_f, Category.assoc, w,
    comp_zero, zero_comp]

/-- The obstruction into the actual kernel of the adjacent map. -/
def adjacent : kernel (δ ≫ S.g) ⟶ kernel m :=
  kernel.lift m (raw S hS δ) (raw_adjacent S hS δ t j m hm w)

@[reassoc]
theorem adjacent_ι :
    adjacent S hS δ t j m hm w ≫ kernel.ι m = raw S hS δ :=
  kernel.lift_ι _ _ _

/-- Actual cycles have zero adjacent obstruction. -/
theorem actualToInverse_adjacent :
    actualToInverse S δ ≫ adjacent S hS δ t j m hm w = 0 := by
  letI : Mono S.f := hS.mono_f
  apply (cancel_mono (kernel.ι m)).1
  apply (cancel_mono S.f).1
  simp only [Category.assoc, adjacent_ι_assoc, raw_f,
    actualToInverse_ι_assoc, kernel.condition, zero_comp]

/-- The actual-cycle inclusion is the kernel of the adjacent obstruction. -/
def actualIsKernel :
    IsLimit (KernelFork.ofι (actualToInverse S δ)
      (actualToInverse_adjacent S hS δ t j m hm w)) := by
  refine KernelFork.IsLimit.ofι' _ _ ?_
  intro A x hx
  have hxδ : (x ≫ kernel.ι (δ ≫ S.g)) ≫ δ = 0 := by
    calc
      (x ≫ kernel.ι (δ ≫ S.g)) ≫ δ = x ≫ raw S hS δ ≫ S.f := by
        rw [Category.assoc, raw_f]
      _ = (x ≫ adjacent S hS δ t j m hm w) ≫ kernel.ι m ≫ S.f := by
        simp only [Category.assoc, adjacent_ι_assoc]
      _ = 0 := by simp only [hx, zero_comp]
  refine ⟨kernel.lift δ (x ≫ kernel.ι (δ ≫ S.g)) hxδ, ?_⟩
  apply (cancel_mono (kernel.ι (δ ≫ S.g))).1
  rw [Category.assoc, actualToInverse_ι, kernel.lift_ι]

/-- Exactness of the original connecting sequence makes the adjacent
obstruction epic, even when the two kernel objects are nonzero. -/
theorem adjacent_epi (hδt : (ShortComplex.mk δ t w).Exact) :
    Epi (adjacent S hS δ t j m hm w) := by
  let e := kernel.lift t δ w
  letI : Epi e := hδt.epi_kernelLift
  have hz : (kernel.ι m ≫ S.f) ≫ t = 0 := by
    rw [Category.assoc, ← hm, ← Category.assoc, kernel.condition, zero_comp]
  let z := kernel.lift t (kernel.ι m ≫ S.f) hz
  let a := pullback.fst e z
  let b := pullback.snd e z
  have hab : a ≫ δ = b ≫ kernel.ι m ≫ S.f := by
    have h := congrArg (fun f => f ≫ kernel.ι t) (pullback.condition e z)
    simpa only [a, b, e, z, Category.assoc, kernel.lift_ι] using h
  have ha : a ≫ (δ ≫ S.g) = 0 := by
    rw [← Category.assoc, hab]
    simp only [Category.assoc, S.zero, comp_zero]
  let l := kernel.lift (δ ≫ S.g) a ha
  have hl : l ≫ adjacent S hS δ t j m hm w = b := by
    letI : Mono S.f := hS.mono_f
    apply (cancel_mono (kernel.ι m)).1
    apply (cancel_mono S.f).1
    simp only [Category.assoc, adjacent_ι_assoc, raw_f,
      kernel.lift_ι_assoc, l]
    exact hab
  exact epi_of_epi_fac hl

/-- The actual cycle obstruction short complex. -/
def shortComplex : ShortComplex C :=
  ShortComplex.mk (actualToInverse S δ) (adjacent S hS δ t j m hm w)
    (actualToInverse_adjacent S hS δ t j m hm w)

/-- The actual cycle obstruction sequence is short exact. -/
theorem shortExact (hδt : (ShortComplex.mk δ t w).Exact) :
    (shortComplex S hS δ t j m hm w).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (actualIsKernel S hS δ t j m hm w)
    mono_f := actualToInverse_mono S δ
    epi_g := adjacent_epi S hS δ t j m hm w hδt }

/-- The quotient of inverse cycles by actual cycles is the actual
adjacent kernel, through the computed obstruction map. -/
def cokernelIso (hδt : (ShortComplex.mk δ t w).Exact) :
    cokernel (actualToInverse S δ) ≅ kernel m :=
  (cokernelIsCokernel (actualToInverse S δ)).coconePointUniqueUpToIso
    (shortExact S hS δ t j m hm w hδt).gIsCokernel

@[reassoc]
theorem cokernelIso_π (hδt : (ShortComplex.mk δ t w).Exact) :
    cokernel.π (actualToInverse S δ) ≫
        (cokernelIso S hS δ t j m hm w hδt).hom =
      adjacent S hS δ t j m hm w :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

end CategoryTheory.ShortComplex.InverseCycle

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)] [HasCountableProducts D] [CountableAB4Star D]

/-- The actual adjacent Milnor map in cohomological degree `n`,
transported through the computed exact-product cokernel isomorphisms. -/
def dualResolutionFiniteQuotientMilnorLimitObstructionMap (p n : ℤ) :
    (K.dualResolutionFiniteQuotientMilnorLimitShortComplex (p + 1) n).X₁ ⟶
      (K.dualResolutionFiniteQuotientMilnorLimitShortComplex p n).X₁ :=
  (K.dualResolutionFiniteQuotientCohomologyObstructionIso (p + 1) (n - 1)).inv ≫
    K.dualResolutionFiniteQuotientMilnorObstructionMap p (n - 1) ≫
      (K.dualResolutionFiniteQuotientCohomologyObstructionIso p (n - 1)).hom

/-- The transported adjacent map preserves the actual Milnor inclusions
into homology of the two original tails. -/
@[reassoc]
theorem dualResolutionFiniteQuotientMilnorLimitObstructionMap_inclusion (p n : ℤ) :
    K.dualResolutionFiniteQuotientMilnorLimitObstructionMap p n ≫
        (K.dualResolutionFiniteQuotientMilnorLimitShortComplex p n).f =
      (K.dualResolutionFiniteQuotientMilnorLimitShortComplex (p + 1) n).f ≫
        HomologicalComplex.homologyMap
          (K.dualResolutionTailMap p (p + 1) (by omega)) n := by
  have h : K.dualResolutionFiniteQuotientMilnorObstructionMap p (n - 1) ≫
        (K.dualResolutionFiniteQuotientMilnorShortComplex p n).f =
      (K.dualResolutionFiniteQuotientMilnorShortComplex (p + 1) n).f ≫
        HomologicalComplex.homologyMap
          (K.dualResolutionTailMap p (p + 1) (by omega)) n :=
    (K.dualResolutionFiniteQuotientMilnorAdjacentTailMap p n).comm₁₂
  dsimp only [dualResolutionFiniteQuotientMilnorLimitObstructionMap,
    dualResolutionFiniteQuotientMilnorLimitShortComplex,
    dualResolutionFiniteQuotientCohomologyMilnorShortComplex]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h]

/-- Transport of the computed cokernels identifies the adjacent kernel
with the kernel of the original physical Milnor map. -/
def dualResolutionFiniteQuotientMilnorLimitObstructionKernelIso (p n : ℤ) :
    kernel (K.dualResolutionFiniteQuotientMilnorLimitObstructionMap p n) ≅
      kernel (K.dualResolutionFiniteQuotientMilnorObstructionMap p (n - 1)) :=
  kernel.mapIso _ _
    (K.dualResolutionFiniteQuotientCohomologyObstructionIso (p + 1) (n - 1)).symm
    (K.dualResolutionFiniteQuotientCohomologyObstructionIso p (n - 1)).symm (by
      simp only [dualResolutionFiniteQuotientMilnorLimitObstructionMap,
        Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc])

/-- The adjacent-kernel transport preserves its inclusion into the
original physical Milnor object. -/
@[reassoc]
theorem dualResolutionFiniteQuotientMilnorLimitObstructionKernelIso_ι (p n : ℤ) :
    (K.dualResolutionFiniteQuotientMilnorLimitObstructionKernelIso p n).hom ≫
        kernel.ι (K.dualResolutionFiniteQuotientMilnorObstructionMap p (n - 1)) =
      kernel.ι (K.dualResolutionFiniteQuotientMilnorLimitObstructionMap p n) ≫
        (K.dualResolutionFiniteQuotientCohomologyObstructionIso (p + 1) (n - 1)).inv := by
  simp only [dualResolutionFiniteQuotientMilnorLimitObstructionKernelIso,
    kernel.mapIso_hom, kernel.map, kernel.lift_ι, Iso.symm_hom]

/-- The cycle obstruction sequence for the original unflipped product
tails, with the same physical connecting map and canonical comparison. -/
def dualResolutionTailInverseCycleAdjacentObstructionShortComplex (p n : ℤ) :
    ShortComplex D := by
  let S := K.dualResolutionFiniteQuotientMilnorLimitShortComplex (p + 1) (n + 1)
  let hS := K.dualResolutionFiniteQuotientMilnorLimitShortComplex_shortExact
    (p + 1) (n + 1)
  let T := K.dualResolutionFiniteQuotientMilnorLimitShortComplex p (n + 1)
  letI : Mono T.f :=
    (K.dualResolutionFiniteQuotientMilnorLimitShortComplex_shortExact p (n + 1)).mono_f
  let δ := K.dualResolutionTailFirstLayerConnecting p n
  let t := HomologicalComplex.homologyMap
    (K.dualResolutionTailMap p (p + 1) (by omega)) (n + 1)
  let m := K.dualResolutionFiniteQuotientMilnorLimitObstructionMap p (n + 1)
  have hm : m ≫ T.f = S.f ≫ t :=
    K.dualResolutionFiniteQuotientMilnorLimitObstructionMap_inclusion p (n + 1)
  have w : δ ≫ t = 0 :=
    (K.dualResolutionTailFirstLayerShortComplex_shortExact p).δ_comp n (n + 1) rfl
  exact ShortComplex.InverseCycle.shortComplex S hS δ t T.f m hm w

/-- The inverse cycles of the actual product-tail sequence map onto
the actual adjacent Milnor kernel, with the actual cycles as kernel. -/
theorem dualResolutionTailInverseCycleAdjacentObstructionShortComplex_shortExact
    (p n : ℤ) :
    (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p n).ShortExact := by
  let S := K.dualResolutionFiniteQuotientMilnorLimitShortComplex (p + 1) (n + 1)
  let hS := K.dualResolutionFiniteQuotientMilnorLimitShortComplex_shortExact
    (p + 1) (n + 1)
  let T := K.dualResolutionFiniteQuotientMilnorLimitShortComplex p (n + 1)
  letI : Mono T.f :=
    (K.dualResolutionFiniteQuotientMilnorLimitShortComplex_shortExact p (n + 1)).mono_f
  let δ := K.dualResolutionTailFirstLayerConnecting p n
  let t := HomologicalComplex.homologyMap
    (K.dualResolutionTailMap p (p + 1) (by omega)) (n + 1)
  let m := K.dualResolutionFiniteQuotientMilnorLimitObstructionMap p (n + 1)
  have hm : m ≫ T.f = S.f ≫ t :=
    K.dualResolutionFiniteQuotientMilnorLimitObstructionMap_inclusion p (n + 1)
  have w : δ ≫ t = 0 :=
    (K.dualResolutionTailFirstLayerShortComplex_shortExact p).δ_comp n (n + 1) rfl
  have hδt : (ShortComplex.mk δ t w).Exact :=
    (K.dualResolutionTailFirstLayerShortComplex_shortExact p).homology_exact₁ n (n + 1) rfl
  exact ShortComplex.InverseCycle.shortExact S hS δ t T.f m hm w hδt

/-- The middle object is the actual inverse first-layer cycle kernel. -/
theorem dualResolutionTailInverseCycleAdjacentObstructionShortComplex_X₂ (p n : ℤ) :
    (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p n).X₂ =
      kernel (K.dualResolutionTailFirstLayerInverseConnecting p n) := rfl

/-- The first object is the actual physical first-layer cycle kernel. -/
theorem dualResolutionTailInverseCycleAdjacentObstructionShortComplex_X₁ (p n : ℤ) :
    (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p n).X₁ =
      kernel (K.dualResolutionTailFirstLayerConnecting p n) := rfl

/-- The last object is the kernel of the actual transported adjacent
Milnor map in degree `n + 1`. -/
theorem dualResolutionTailInverseCycleAdjacentObstructionShortComplex_X₃ (p n : ℤ) :
    (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p n).X₃ =
      kernel (K.dualResolutionFiniteQuotientMilnorLimitObstructionMap p (n + 1)) := rfl

/-- The obstruction retains the original first-layer connecting map
after both of its genuine kernel inclusions. -/
@[reassoc]
theorem dualResolutionTailInverseCycleAdjacentObstructionShortComplex_g_inclusion
    (p n : ℤ) :
    (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p n).g ≫
        kernel.ι (K.dualResolutionFiniteQuotientMilnorLimitObstructionMap p (n + 1)) ≫
          (K.dualResolutionFiniteQuotientMilnorLimitShortComplex (p + 1) (n + 1)).f =
      kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p n) ≫
        K.dualResolutionTailFirstLayerConnecting p n := by
  dsimp only [dualResolutionTailInverseCycleAdjacentObstructionShortComplex,
    ShortComplex.InverseCycle.shortComplex]
  rw [ShortComplex.InverseCycle.adjacent_ι_assoc, ShortComplex.InverseCycle.raw_f]

/-- The actual quotient of inverse cycles by actual cycles is the
adjacent Milnor kernel. No boundary quotient has been substituted. -/
def dualResolutionTailInverseCycleAdjacentObstructionCokernelIso (p n : ℤ) :
    cokernel (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p n).f ≅
      kernel (K.dualResolutionFiniteQuotientMilnorLimitObstructionMap p (n + 1)) :=
  (cokernelIsCokernel
    (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p n).f).
      coconePointUniqueUpToIso
        (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex_shortExact p n).
          gIsCokernel

/-- The quotient of the genuine inverse cycles by physical actual
cycles is the original adjacent-tail Milnor kernel, with the degree
identity proved explicitly. -/
def dualResolutionTailInverseCycleRawAdjacentObstructionCokernelIso (p n : ℤ) :
    cokernel (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p n).f ≅
      K.dualResolutionFiniteQuotientMilnorAdjacentObstructionKernel p n := by
  simpa only [add_sub_cancel_right, dualResolutionFiniteQuotientMilnorAdjacentObstructionKernel]
    using K.dualResolutionTailInverseCycleAdjacentObstructionCokernelIso p n ≪≫
      K.dualResolutionFiniteQuotientMilnorLimitObstructionKernelIso p (n + 1)

end HomologicalComplex₂
