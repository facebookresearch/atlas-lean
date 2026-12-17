/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneObstructionNaturality
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels

/-!
# The actual dual right-derived obstruction for right-exact coefficients

Let \(F:C\to D\) be additive and right exact, expressed by finite-colimit
preservation and the stated finite-limit preservation of \(F^{\mathrm{op}}\).
Apply the actual first right-derived obstruction sequence to \(F^{\mathrm{op}}\)
and the original opposite short exact sequence.

After unop and the native opposite-kernel comparison, its final object is
\(\ker(Ff)\). Its middle object is the actual
\((R^1(F^{\mathrm{op}})(X_3^{\mathrm{op}}))^{\mathrm{unop}}\).
The projection is epic and its composite with the raw kernel inclusion is
the unop of the original native connecting map. No identification with a
different derived-functor model is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions Cᵒᵖ] [EnoughInjectives Cᵒᵖ]
  [HasDerivedCategory Cᵒᵖ] [HasDerivedCategory Dᵒᵖ]
  (F : C ⥤ D) [F.Additive] [F.op.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteLimits F.op]

def oppositeCokernelKernelIso {X Y : D} (f : X ⟶ Y) :
    cokernel f.op ≅ Opposite.op (kernel f) :=
  (cokernelIsCokernel f.op).coconePointUniqueUpToIso
    (KernelFork.IsLimit.ofιOp (kernel.ι f) (kernel.condition f) (kernelIsKernel f))

private theorem oppositeCokernelKernelIso_projection {X Y : D} (f : X ⟶ Y) :
    cokernel.π f.op ≫ (oppositeCokernelKernelIso f).hom = (kernel.ι f).op :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

private theorem oppositeCokernelKernelIso_inv_projection {X Y : D} (f : X ⟶ Y) :
    (kernel.ι f).op ≫ (oppositeCokernelKernelIso f).inv = cokernel.π f.op := by
  rw [← oppositeCokernelKernelIso_projection f, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem unopCokernelKernelIso_projection {X Y : D} (f : X ⟶ Y) :
    (oppositeCokernelKernelIso f).unop.hom ≫ kernel.ι f = (cokernel.π f.op).unop := by
  simpa only [unop_comp] using
    congrArg Quiver.Hom.unop (oppositeCokernelKernelIso_inv_projection f)

def dualRawObstructionSequence (S : ShortComplex C) (hS : S.ShortExact) :
    ShortComplex D :=
  (F.op.rightDerivedOneObstructionSequence S.op hS.op).unop

/-- **The actual dual right-derived middle object.** For the original
short exact \(S=(X_1\to X_2\to X_3)\), it is
\((R^1(F^{\mathrm{op}})(X_3^{\mathrm{op}}))^{\mathrm{unop}}\), with the native
opposite injective-resolution and derived-category structures.

Source: derived here. -/
abbrev dualRightDerivedOneObstructionObject (S : ShortComplex C) : D :=
  Opposite.unop ((F.op.rightDerived 1).obj (Opposite.op S.X₃))

/-- **The actual dual right-derived projection lands in the raw kernel.**
For original short exact \(S\), unop of the original obstruction inclusion
followed by the native opposite-kernel comparison gives an actual map
\((R^1F^{\mathrm{op}}(X_3^{\mathrm{op}}))^{\mathrm{unop}}\to\ker(Ff)\).

Source: derived here. -/
def dualRightDerivedOneObstructionProjection (S : ShortComplex C) (hS : S.ShortExact) :
    F.dualRightDerivedOneObstructionObject S ⟶ kernel (F.map S.f) :=
  (dualRawObstructionSequence F S hS).g ≫
    (oppositeCokernelKernelIso (F.map S.f)).unop.hom

/-- **The actual dual obstruction short complex.** Its first two objects
and first map are the original unop first-derived obstruction sequence;
its third object is the raw kernel \(\ker(Ff)\), with the actual projected map.

Source: derived here. -/
def dualRightDerivedOneObstructionSequence (S : ShortComplex C) (hS : S.ShortExact) :
    ShortComplex D :=
  ShortComplex.mk (dualRawObstructionSequence F S hS).f
    (F.dualRightDerivedOneObstructionProjection S hS)
    (by
      change (dualRawObstructionSequence F S hS).f ≫
        ((dualRawObstructionSequence F S hS).g ≫
          (oppositeCokernelKernelIso (F.map S.f)).unop.hom) = 0
      rw [← Category.assoc, (dualRawObstructionSequence F S hS).zero, zero_comp])

private def dualSequenceIso (S : ShortComplex C) (hS : S.ShortExact) :
    dualRawObstructionSequence F S hS ≅ F.dualRightDerivedOneObstructionSequence S hS :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (oppositeCokernelKernelIso (F.map S.f)).unop
    (by simp) (by simp [dualRightDerivedOneObstructionProjection])

/-- **The dual obstruction sequence is genuinely short exact.** For the
same original short exact \(S\), native unop short-exactness and the actual
opposite-kernel isomorphism make the sequence ending in \(\ker(Ff)\) short exact.

Source: derived here. -/
theorem dualRightDerivedOneObstructionSequence_shortExact
    (S : ShortComplex C) (hS : S.ShortExact) :
    (F.dualRightDerivedOneObstructionSequence S hS).ShortExact :=
  ShortComplex.shortExact_of_iso (dualSequenceIso F S hS)
    (F.op.rightDerivedOneObstructionSequence_shortExact S.op hS.op).unop

/-- **The actual dual right-derived projection is epic.** It is the final
map of the genuine short exact sequence ending in the original raw kernel
\(\ker(Ff)\).

Source: derived here. -/
instance dualRightDerivedOneObstructionProjection_epi (S : ShortComplex C) (hS : S.ShortExact) :
    Epi (F.dualRightDerivedOneObstructionProjection S hS) :=
  (F.dualRightDerivedOneObstructionSequence_shortExact S hS).epi_g

/-- **The dual projection retains the original native connecting map.**
For the same original \(S\), its composite with \(\iota_{Ff}\) is precisely
the unop degree-zero-to-one connecting map of \(F^{\mathrm{op}}\) and \(S^{\mathrm{op}}\).

Source: derived here. -/
@[reassoc]
theorem dualRightDerivedOneObstructionProjection_ι (S : ShortComplex C) (hS : S.ShortExact) :
    F.dualRightDerivedOneObstructionProjection S hS ≫ kernel.ι (F.map S.f) =
      (F.op.nativeRightDerivedZeroConnecting S.op hS.op).unop := by
  change ((F.op.rightDerivedOneObstructionInclusion S.op hS.op).unop ≫
      (oppositeCokernelKernelIso (F.map S.f)).unop.hom) ≫
        kernel.ι (F.map S.f) =
    (F.op.nativeRightDerivedZeroConnecting S.op hS.op).unop
  rw [Category.assoc, unopCokernelKernelIso_projection, ← unop_comp,
    rightDerivedOneObstructionInclusion_projection]

/-- **Original mapped monomorphisms have zero dual first-derived obstruction.**
If the actual \(Ff\) is monic, the final raw kernel of the dual obstruction
sequence is zero. This is the native zero kernel of that original mapped arrow.

Source: derived here. -/
theorem dualRightDerivedOneObstructionKernel_isZero (S : ShortComplex C) (hS : S.ShortExact)
    [Mono (F.map S.f)] : IsZero (kernel (F.map S.f)) :=
  Limits.isZero_kernel_of_mono _

end CategoryTheory.Functor
