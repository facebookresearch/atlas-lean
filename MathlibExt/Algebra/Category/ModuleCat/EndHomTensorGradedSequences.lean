/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.EndHomTensorCoefficientSquares
public import MathlibExt.CategoryTheory.Preadditive.EndHomGradedOperatorSquares

/-!
# Functorial tensor-coefficient transport of actual graded End-Hom sequences

The intrinsic actual End value on Y tensor N has its own original kernel,
range and graded quotient objects. A coefficient map N → N' gives an actual
commuting Hom-operator square, hence the two native graded short exact
sequence maps. Coefficient identities and composition retain their original
map order on the kernel-layer range sequence.

All modules belong to the original module-category carrier universe, while
the arbitrary commutative ring universe is independent. No coefficient
flatness or expected preservation of a previously formed kernel is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe uR vM

namespace MathlibExt.EndHomTensorCoefficient

variable {R : Type uR} [CommRing R] {X Y N N' N'' : ModuleCat.{max uR vM} R}

/-- **The actual coefficient map induces the intrinsic tensor kernel-layer sequence map.**
The three components use the actual kernel quotient and original range
restrictions of \(L_u\) in powers \(n\) and \(n+1\).

**Context.** The native operator square is proved from tensor naturality;
no flatness or expected graded-layer comparison is a premise.

Source: derived here. -/
def tensorKernelLayerMap (e : End Y) (u : N ⟶ N') (n : ℕ) :
    EndHom.kernelLayerRangeSequence X (tensorTargetEnd N e) n ⟶
      EndHom.kernelLayerRangeSequence X (tensorTargetEnd N' e) n :=
  EndHom.kernelLayerRangeSquare _ _ (coefficientHomMap u)
    (coefficientHomMap_operator_square e u) n

/-- **The actual coefficient map induces the intrinsic tensor range-cokernel layer map.**
Its components are the actual range quotient map and native quotient
restrictions in powers \(n+1\) and \(n\).

**Context.** The two intrinsic tensor operators retain their actual
kernel/range models; no tensor exactness or expected cokernel comparison is assumed.

Source: derived here. -/
def tensorRangeLayerMap (e : End Y) (u : N ⟶ N') (n : ℕ) :
    EndHom.rangeLayerCokernelSequence X (tensorTargetEnd N e) n ⟶
      EndHom.rangeLayerCokernelSequence X (tensorTargetEnd N' e) n :=
  EndHom.rangeLayerCokernelSquare _ _ (coefficientHomMap u)
    (coefficientHomMap_operator_square e u) n

/-- **The intrinsic tensor kernel-layer maps preserve actual coefficient composition.**
For \(u:N\to N'\), \(v:N'\to N''\), one has
\(T_{uv}=T_u\gg T_v\) on the original graded short exact sequences.

**Context.** Native quotient representatives and actual Hom restriction
values retain the original coefficient order, using the proved Hom-map composition.

Source: derived here. -/
theorem tensorKernelLayerMap_comp (e : End Y) (u : N ⟶ N') (v : N' ⟶ N'') (n : ℕ) :
    tensorKernelLayerMap (X := X) e (u ≫ v) n =
      tensorKernelLayerMap e u n ≫ tensorKernelLayerMap e v n := by
  apply ShortComplex.Hom.ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨f, rfl⟩ := (EndHom.kernelLayerSubmodule X (tensorTargetEnd N e) n).mkQ_surjective q
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact LinearMap.congr_fun (coefficientHomMap_comp (X := X) (Y := Y) u v) (f : _)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact LinearMap.congr_fun (coefficientHomMap_comp (X := X) (Y := Y) u v) (f : _)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact LinearMap.congr_fun (coefficientHomMap_comp (X := X) (Y := Y) u v) (f : _)

/-- **The actual coefficient identity gives the intrinsic graded-sequence identity.**
For every original power layer, one has \(T_{1_N}=1\).

**Context.** The actual native Hom identity is restricted and passed
to the original quotient models; no expected identity comparison is supplied.

Source: derived here. -/
theorem tensorKernelLayerMap_id (e : End Y) (n : ℕ) :
    tensorKernelLayerMap (X := X) e (𝟙 N) n = 𝟙 _ := by
  apply ShortComplex.Hom.ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨f, rfl⟩ := (EndHom.kernelLayerSubmodule X (tensorTargetEnd N e) n).mkQ_surjective q
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact LinearMap.congr_fun (coefficientHomMap_id (X := X) (Y := Y) (N := N)) (f : _)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact LinearMap.congr_fun (coefficientHomMap_id (X := X) (Y := Y) (N := N)) (f : _)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact LinearMap.congr_fun (coefficientHomMap_id (X := X) (Y := Y) (N := N)) (f : _)

/-- **Both intrinsic tensor graded sequences are actually short exact.**
For \(e_N=(\operatorname{tensorRight}N)(e)\), one has actual exact rows
\(0\to K_{n+1}/K_n\to I_n\to I_{n+1}\to0\) and
\(0\to I_n/I_{n+1}\to C_{n+1}\to C_n\to0\), where
\(K_j=\ker P_{e_N^j}\), \(I_j=\operatorname{range}P_{e_N^j}\),
and \(C_j=\operatorname{Hom}(X,Y\otimes_R N)/I_j\).

**Context.** This is native intrinsic operator exactness, not an
assertion that tensoring a previously formed short exact row preserves it.

Source: derived here. -/
theorem tensorIntrinsicLayerSequences_shortExact (e : End Y) (n : ℕ) :
    (EndHom.kernelLayerRangeSequence X (tensorTargetEnd N e) n).ShortExact ∧
      (EndHom.rangeLayerCokernelSequence X (tensorTargetEnd N e) n).ShortExact :=
  ⟨EndHom.kernelLayerRangeSequence_shortExact _ _,
    EndHom.rangeLayerCokernelSequence_shortExact _ _⟩

end MathlibExt.EndHomTensorCoefficient
