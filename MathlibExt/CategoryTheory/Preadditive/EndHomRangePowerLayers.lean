/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomPowerCokernelSequences

/-!
# Actual range layers and exact power-cokernel sequences

The previous operator range contains the next range. Its actual quotient by
that next-range submodule embeds in the next cokernel. The image is exactly
the kernel of the native backward cokernel factor, which is surjective.

This constructs the short exact sequence I_n/I_(n+1) → C_(n+1) → C_n
with original Hom representatives. No splitting or expected graded quotient
comparison is supplied as a premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The actual next range as a submodule of the previous range.**
The denominator is \(I_{n+1}\) inside \(I_n\), expressed by native
comap along the actual previous-range subtype.

Source: derived here. -/
def rangeLayerSubmodule (X : E) (e : End Y) (n : ℕ) :
    Submodule ℤ (postOperator X (e ^ n)).range :=
  (postOperator X (e ^ (n + 1))).range.comap (postOperator X (e ^ n)).range.subtype

/-- **The original range layer as a native integer-module object.**
The object is \(L^I_n=I_n/I_{n+1}\), in the original Hom carrier universe.

Source: derived here. -/
def rangeLayerObject (X : E) (e : End Y) (n : ℕ) : ModuleCat.{vE} ℤ :=
  ModuleCat.of ℤ ((postOperator X (e ^ n)).range ⧸ rangeLayerSubmodule X e n)

/-- **The next-cokernel map has exactly the actual next range as its kernel.**
The map \(r_n:I_n\to C_{n+1}\) has kernel \(I_{n+1}\) inside \(I_n\).

**Context.** Native quotient zero means actual next-range membership,
retaining the original power operator and range subtype.

Source: derived here. -/
theorem rangeToNextCokernel_ker (e : End Y) (n : ℕ) :
    (rangeToNextCokernel X e n).ker = rangeLayerSubmodule X e n := by
  apply Submodule.ext
  intro y
  change (Submodule.Quotient.mk (y : X ⟶ Y) : Cokernel X (e ^ (n + 1))) = 0 ↔
    (y : X ⟶ Y) ∈ (postOperator X (e ^ (n + 1))).range
  exact Submodule.Quotient.mk_eq_zero

/-- **The actual range layer embeds in the next power cokernel.**
The native quotient map \(j_n:L^I_n\to C_{n+1}\) sends \([y]\) to \([y]_{n+1}\).

**Context.** The actual kernel identity proves well-definedness; the
same original range value is retained in the target quotient.

Source: derived here. -/
def rangeLayerToCokernel (X : E) (e : End Y) (n : ℕ) :
    ((postOperator X (e ^ n)).range ⧸ rangeLayerSubmodule X e n) →ₗ[ℤ]
      Cokernel X (e ^ (n + 1)) :=
  (rangeLayerSubmodule X e n).liftQ (rangeToNextCokernel X e n)
    (rangeToNextCokernel_ker (X := X) e n).ge

/-- **The range-layer map retains its original quotient representative.**
For \(y\in I_n\), one has \(j_n([y])=[y]_{n+1}\).

Source: derived here. -/
@[simp] theorem rangeLayerToCokernel_mk (e : End Y) (n : ℕ)
    (y : (postOperator X (e ^ n)).range) :
    rangeLayerToCokernel X e n (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (y : X ⟶ Y) := rfl

/-- **The actual range-layer map is injective.**
The original native quotient removes exactly the kernel of the
range-to-next-cokernel map.

**Context.** Native quotient-kernel equality earns injectivity; it is
not a desired graded-layer or cokernel-comparison premise.

Source: derived here. -/
theorem rangeLayerToCokernel_injective (e : End Y) (n : ℕ) :
    Function.Injective (rangeLayerToCokernel X e n) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot _ _ (rangeToNextCokernel_ker (X := X) e n).ge
    (rangeToNextCokernel_ker (X := X) e n).le

/-- **The actual range-layer cokernel short complex.**
The maps are \(L^I_n\xrightarrow{j_n}C_{n+1}\xrightarrow{b_n}C_n\).

**Context.** The original range value is zero in the previous cokernel,
so the native composite vanishes on every actual quotient representative.

Source: derived here. -/
def rangeLayerCokernelSequence (X : E) (e : End Y) (n : ℕ) :
    ShortComplex (ModuleCat.{vE} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (rangeLayerToCokernel X e n))
    (ModuleCat.ofHom (decreasePowerCokernel X e n)) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨y, rfl⟩ := (rangeLayerSubmodule X e n).mkQ_surjective q
      exact Submodule.Quotient.mk_eq_zero.mpr y.property)

/-- **The actual range-layer cokernel sequence is short exact.**
The sequence \(0\to I_n/I_{n+1}\to C_{n+1}\to C_n\to0\) is short exact.

**Context.** A next-cokernel representative killed by the original
factor lies in \(I_n\) and supplies its actual source quotient class.
The native layer map is injective and the quotient factor is surjective.

Source: derived here. -/
theorem rangeLayerCokernelSequence_shortExact (e : End Y) (n : ℕ) :
    (rangeLayerCokernelSequence X e n).ShortExact where
  exact := (rangeLayerCokernelSequence X e n).moduleCat_exact_iff.mpr (by
    intro q hq
    obtain ⟨f, rfl⟩ := (postOperator X (e ^ (n + 1))).range.mkQ_surjective q
    refine ⟨Submodule.Quotient.mk ⟨f, Submodule.Quotient.mk_eq_zero.mp hq⟩, rfl⟩)
  mono_f := (ModuleCat.mono_iff_injective _).mpr (rangeLayerToCokernel_injective e n)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (decreasePowerCokernel_surjective e n)

end MathlibExt.EndHom
