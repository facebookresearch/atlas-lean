/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Morphisms
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Constructor
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Negation
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Split
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerSum
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# A nonsplit framed extension ℤ/4 → ℤ/2

The nonzero kernel element 2 has square zero and is framed by 1 in ℤ/2.
The kernel action is multiplication by any lift of the residue scalar.
There is no unital algebra section, and the extension is not equivalent
to the split one. Its natural map to the split algebra kills the kernel
and therefore cannot be a framed morphism.

Negating the framing gives an actual framed morphism back to this same
extension. In its binary Baer representative the kernel pair (2,0) has
frame 1, while the diagonal pair (2,2) is killed. The Baer representative
therefore has characteristic two, although the original algebra does not.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CommAlgCat

namespace MathlibExtTest.SquareZeroZModFour

abbrev S : CommAlgCat ℤ := CommAlgCat.of ℤ (ZMod 2)
abbrev E : CommAlgCat ℤ := CommAlgCat.of ℤ (ZMod 4)
abbrev M : ModuleCat (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

def residue : E ⟶ S := CommAlgCat.ofHom
  { toRingHom := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
    commutes' := by
      intro z
      change (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) (z : ZMod 4) = (z : ZMod 2)
      exact map_intCast _ _ }

abbrev kernel : Ideal (ZMod 4) := RingHom.ker residue.hom.toRingHom

theorem residue_surjective : Function.Surjective residue.hom := by
  intro a
  fin_cases a
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

theorem residue_zero_cases (x : ZMod 4) (hx : residue.hom x = 0) : x = 0 ∨ x = 2 := by
  fin_cases x <;> norm_num at hx ⊢

def kernelFrame : ↥kernel ≃+ ZMod 2 where
  toFun x := (x.val.val / 2 : ℕ)
  invFun a := ⟨(2 : ZMod 4) * (a.val : ZMod 4), by
    change residue.hom ((2 : ZMod 4) * (a.val : ZMod 4)) = 0
    rw [map_mul]
    norm_num⟩
  left_inv x := by
    apply Subtype.ext
    change (2 : ZMod 4) * (((x.val.val / 2 : ℕ) : ZMod 2).val : ZMod 4) = x.val
    rcases residue_zero_cases x.val (RingHom.mem_ker.mp x.property) with hx | hx <;>
      norm_num [hx]
  right_inv a := by
    change ((((2 : ZMod 4) * (a.val : ZMod 4)).val / 2 : ℕ) : ZMod 2) = a
    fin_cases a <;> norm_num
  map_add' x y := by
    change (((x.val + y.val).val / 2 : ℕ) : ZMod 2) =
      ((x.val.val / 2 : ℕ) : ZMod 2) + ((y.val.val / 2 : ℕ) : ZMod 2)
    rcases residue_zero_cases x.val (RingHom.mem_ker.mp x.property) with hx | hx <;>
      rcases residue_zero_cases y.val (RingHom.mem_ker.mp y.property) with hy | hy <;>
        norm_num [hx, hy]

theorem kernel_square_zero : kernel * kernel = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Ideal.mul_le.mpr
  intro x hx y hy
  change x * y = 0
  rcases residue_zero_cases x (RingHom.mem_ker.mp hx) with hx' | hx' <;>
    rcases residue_zero_cases y (RingHom.mem_ker.mp hy) with hy' | hy' <;>
      norm_num [hx', hy']

private theorem kernelFrame_mul (a : ZMod 4) (x : ↥kernel) (hx : a * x.val ∈ kernel) :
    kernelFrame ⟨a * x.val, hx⟩ = residue.hom a * kernelFrame x := by
  change (((a * x.val).val / 2 : ℕ) : ZMod 2) =
    residue.hom a * ((x.val.val / 2 : ℕ) : ZMod 2)
  rcases residue_zero_cases x.val (RingHom.mem_ker.mp x.property) with h0 | h2
  · simp [h0]
  · rw [h2]
    fin_cases a <;> norm_num

theorem kernel_lift_action :
    letI := kernelFrame.module (ZMod 2)
    ∀ (s : ZMod 2) (x : ↥kernel) (a : ZMod 4), residue.hom a = s →
      ((s • x : ↥kernel) : ZMod 4) = a * x.val := by
  letI := kernelFrame.module (ZMod 2)
  intro s x a ha
  have hm : a * x.val ∈ kernel := by
    change residue.hom (a * x.val) = 0
    rw [map_mul, RingHom.mem_ker.mp x.property, mul_zero]
  have h : (s • x : ↥kernel) = ⟨a * x.val, hm⟩ := by
    apply kernelFrame.injective
    calc
      kernelFrame (s • x) = s • kernelFrame x :=
        (kernelFrame.linearEquiv (ZMod 2)).map_smul s x
      _ = kernelFrame ⟨a * x.val, hm⟩ := by
        rw [← ha]
        exact (kernelFrame_mul a x hm).symm
  exact congrArg Subtype.val h

def extension : FramedSquareZeroExtension S M := by
  letI := kernelFrame.module (ZMod 2)
  exact
    { E := E
      proj := residue
      ker := kernel
      proj_surj := residue_surjective
      ker_eq := rfl
      sqZero := kernel_square_zero
      kerMod := kernelFrame.module (ZMod 2)
      smul_eq_lift_mul := kernel_lift_action
      kerIso := kernelFrame.linearEquiv (ZMod 2) }

def two : ↥extension.ker := ⟨(2 : ZMod 4), by change residue.hom 2 = 0; norm_num⟩

theorem two_nonzero : two.val ≠ (0 : ZMod 4) := by norm_num [two]
theorem two_square_zero : two.val * two.val = (0 : ZMod 4) := by norm_num [two]
theorem frame_two : extension.kerIso two = (1 : ZMod 2) := by
  change (((2 : ZMod 4).val / 2 : ℕ) : ZMod 2) = 1
  norm_num

theorem no_unital_map : ¬ Nonempty (S ⟶ E) := by
  rintro ⟨s⟩
  have h := congrArg s.hom (show (2 : ZMod 2) = 0 by norm_num)
  norm_num at h

theorem no_algebra_section : ¬ ∃ s : S ⟶ extension.E, s ≫ extension.proj = 𝟙 S := by
  rintro ⟨s, _⟩
  exact no_unital_map ⟨s⟩

theorem not_equiv_split : ¬ extension.Equiv (FramedSquareZeroExtension.split S M) := by
  rintro ⟨φ, _, _⟩
  exact no_unital_map ⟨FramedSquareZeroExtension.splitSection S M ≫ φ.inv⟩

def unframedToSplit : extension.E ⟶ (FramedSquareZeroExtension.split S M).E :=
  extension.proj ≫ FramedSquareZeroExtension.splitSection S M

theorem unframedToSplit_kills_two : unframedToSplit two.val = 0 := by
  change (FramedSquareZeroExtension.splitSection S M) (residue.hom (2 : ZMod 4)) = 0
  norm_num

theorem no_framed_morphism_to_split :
    IsEmpty (FramedSquareZeroExtension.Hom extension (FramedSquareZeroExtension.split S M)) :=
  ⟨fun f => not_equiv_split f.equiv⟩

def negativeFramingHom : FramedSquareZeroExtension.Hom extension.neg extension where
  hom := 𝟙 E
  comm := Category.id_comp residue
  frame x hx := by
    change kernelFrame ⟨x.val, hx⟩ = -(kernelFrame x)
    have hsub : (⟨x.val, hx⟩ : ↥kernel) = x := Subtype.ext rfl
    rw [hsub]
    exact ((show ∀ a : ZMod 2, -a = a by decide) (kernelFrame x)).symm

theorem negative_framing_equiv_self : extension.neg.Equiv extension := negativeFramingHom.equiv

def leftFiberKernel : ↥(RingHom.ker (extension.baerFiberProj extension).toRingHom) :=
  ⟨⟨((2 : ZMod 4), 0), by change residue.hom 2 = residue.hom 0; norm_num⟩,
    by change residue.hom 2 = 0; norm_num⟩

def diagonalFiberKernel : ↥(RingHom.ker (extension.baerFiberProj extension).toRingHom) :=
  ⟨2, by norm_num⟩

theorem baer_left_kernel_frame :
    (extension.baerSumRep extension).kerIso
      (extension.baerKernelMap extension leftFiberKernel) = (1 : ZMod 2) := by
  rw [FramedSquareZeroExtension.baerSumRep_kerIso_map]
  change (((2 : ZMod 4).val / 2 : ℕ) : ZMod 2) +
    (((0 : ZMod 4).val / 2 : ℕ) : ZMod 2) = 1
  norm_num

theorem baer_left_kernel_nonzero : extension.baerKernelMap extension leftFiberKernel ≠ 0 := by
  intro h
  have hf := baer_left_kernel_frame
  rw [h, map_zero] at hf
  norm_num at hf

theorem baer_diagonal_kernel_zero : extension.baerKernelMap extension diagonalFiberKernel = 0 := by
  apply (extension.baerSumRep extension).kerIso.injective
  rw [FramedSquareZeroExtension.baerSumRep_kerIso_map, map_zero]
  change (((2 : ZMod 4).val / 2 : ℕ) : ZMod 2) +
    (((2 : ZMod 4).val / 2 : ℕ) : ZMod 2) = 0
  norm_num

theorem baer_representative_characteristic_two :
    (2 : ↥(extension.baerSumRep extension).E) = 0 := by
  have h := congrArg Subtype.val baer_diagonal_kernel_zero
  change Ideal.Quotient.mk (extension.baerIdeal extension)
    (2 : ↥(extension.baerFiber extension)) = 0 at h
  simpa using h

/-- The native cotangent-kernel construction uses the same explicit finite additive framing. -/
def nativeExtension : FramedSquareZeroExtension S M :=
  FramedSquareZeroExtension.ofAdditiveFraming residue residue_surjective kernel_square_zero
    kernelFrame (by
      intro a x
      change kernelFrame (a • x : ↥kernel) = residue.hom a * kernelFrame x
      exact kernelFrame_mul a x (a • x).property)

/-- The canonical kernel action and the finite-coordinate kernel action define equivalent frames. -/
def nativeComparison : FramedSquareZeroExtension.Hom nativeExtension extension where
  hom := 𝟙 E
  comm := Category.id_comp residue
  frame x hx := by
    change kernelFrame ⟨x.val, hx⟩ = kernelFrame x
    exact congrArg kernelFrame (Subtype.ext rfl)

theorem nativeConstructor_equiv : nativeExtension.Equiv extension := nativeComparison.equiv

theorem nativeConstructor_frame_two : nativeExtension.kerIso two = (1 : ZMod 2) := by
  rw [nativeExtension, FramedSquareZeroExtension.ofAdditiveFraming_kerIso_apply]
  exact frame_two

theorem nativeConstructor_distinct_lifts : (1 : ZMod 4) * two.val = (3 : ZMod 4) * two.val :=
  nativeExtension.lift_mul_independent (1 : ZMod 2) two 1 3 (by norm_num) (by norm_num)

end MathlibExtTest.SquareZeroZModFour
