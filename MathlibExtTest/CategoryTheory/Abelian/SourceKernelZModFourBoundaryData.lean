/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelBoundaryNaturality
public import MathlibExtTest.CategoryTheory.Abelian.ZModFourProjectiveSelfExtension
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Actual positive ZMod-four kernel-boundary data

Reuse the published non-split self-extension of the residue module over
`R = ZMod 4`. Its powers are the original proved nonzero native Ext classes.
The two-coordinate residue biproduct gives actual left and right retracts;
extension through the right projection is a class in the left source kernel.

The original mono inclusion kills every positive power, and hence these
nonzero source-kernel classes. No nonzero class or comparison Iso is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open MathlibExtTest.ZModFourPositiveYoneda

namespace MathlibExtTest.SourceKernelZModFourBoundary

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The original larger source is the two-coordinate residue biproduct.**
For `R = ZMod 4` and the published residue module \(\bar R\),
\(V=\bar R\oplus\bar R\) in the original `ModuleCat R`.

Source: the native biproduct of the published residue object.
-/
abbrev large := residue ⊞ residue

/-- **The first original residue coordinate gives an actual native source retract.**
For \(V=\bar R\oplus\bar R\), the maps are `biprod.inl` and `biprod.fst`.

Source: native biproduct identities.
-/
def leftRetract : Retract residue large where
  i := biprod.inl
  r := biprod.fst
  retract := biprod.inl_fst

/-- **The second original residue coordinate gives an actual native source retract.**
For \(V=\bar R\oplus\bar R\), the maps are `biprod.inr` and `biprod.snd`.

Source: native biproduct identities.
-/
def rightRetract : Retract residue large where
  i := biprod.inr
  r := biprod.snd
  retract := biprod.inr_snd

/-- **Every original positive self-extension power is killed by the actual mono inclusion.**
For the published \(0\to\bar R\xrightarrow{i}R\to\bar R\to0\),
\(\varepsilon^{n+1}[i]=0\) in native Ext, while \(\varepsilon^{n+1}\ne0\) is published.

Source: the published power composition and native extension-class inclusion law.
-/
theorem positive_power_inclusion_zero (n : ℕ) :
    (selfPower (n + 1)).comp (mk₀ injection) (add_zero (n + 1)) = 0 := by
  have h1 : selfPower 1 = selfClass := degreeOneYonedaPower_one selfClass
  rw [← selfPower_comp n 1, h1, comp_assoc_of_third_deg_zero]
  rw [show selfClass.comp (mk₀ injection) (add_zero 1) = 0 from
    residueSelfExtension_shortExact.extClass_comp, comp_zero]

/-- **The second original positive coordinate is an actual class in the first source kernel.**
For \(V=\bar R\oplus\bar R\), set
\(k_n=[\operatorname{snd}]\varepsilon^n\in K_{\operatorname{inl}}^n(\bar R)\).
The native identity `inl ≫ snd = 0` proves membership in the original kernel.

Source: the published powers and existing source-extension map.
-/
def positiveKernel (n : ℕ) : sourceKernel leftRetract n residue :=
  ⟨sourceExtension rightRetract n residue (selfPower n), by
    change (mk₀ (biprod.inl : residue ⟶ large)).comp
      ((mk₀ biprod.snd).comp (selfPower n) (zero_add n)) (zero_add n) = 0
    rw [mk₀_comp_mk₀_assoc, biprod.inl_snd, mk₀_zero, zero_comp]⟩

/-- **The actual right-coordinate source-kernel class is nonzero in every positive degree.**
For \(R=\mathbb Z/4\), \(V=\bar R\oplus\bar R\),
\(k_{n+1}\ne0\) follows from the published \(\varepsilon^{n+1}\ne0\)
and the actual source-extension injectivity of the right retract.

Source: the published nonzero powers and existing source-retract injectivity.
-/
theorem positiveKernel_ne_zero (n : ℕ) : positiveKernel (n + 1) ≠ 0 := by
  intro h
  have hv := congrArg
    (fun a : sourceKernel leftRetract (n + 1) residue => a.val) h
  apply selfPower_positive_ne_zero n
  apply sourceExtension_injective rightRetract (n + 1) residue
  exact hv.trans (sourceExtension rightRetract (n + 1) residue).map_zero.symm

/-- **The actual mono inclusion kills the nonzero positive source-kernel class.**
For the same original `R`, residue biproduct and self-extension,
\(C_i(k_{n+1})=0\). The statement uses native coefficient postcomposition.

Source: the original power inclusion value and graded source-extension naturality.
-/
theorem positiveKernel_inclusion_zero (n : ℕ) :
    sourceKernelCoefficient leftRetract (n + 1) injection (positiveKernel (n + 1)) = 0 := by
  apply Subtype.ext
  change ((mk₀ (biprod.snd : large ⟶ residue)).comp
    (selfPower (n + 1)) (zero_add (n + 1))).comp
    (mk₀ injection) (add_zero (n + 1)) = 0
  rw [comp_assoc_of_third_deg_zero, positive_power_inclusion_zero, comp_zero]

/-- **Every original positive kernel class is the actual preceding right-Yoneda boundary.**
For \(R=\mathbb Z/4\), the published self-extension \(S\) gives
\(k_n[S]=k_{n+1}\) with the literal native degree `n+1`.

Source: published power composition and existing source-extension graded naturality.
-/
theorem positiveKernel_boundary (n : ℕ) :
    sourceKernelRightComp leftRetract n selfClass rfl (positiveKernel n) =
      positiveKernel (n + 1) := by
  have h1 : selfPower 1 = selfClass := degreeOneYonedaPower_one selfClass
  have hp : (selfPower n).comp selfClass rfl = selfPower (n + 1) := by
    simpa only [h1] using selfPower_comp n 1
  apply Subtype.ext
  change (sourceExtension rightRetract n residue (selfPower n)).comp selfClass rfl =
    sourceExtension rightRetract (n + 1) residue (selfPower (n + 1))
  rw [← sourceExtension_comp, hp]

/-- **The actual mono coefficient fails to be injective in every positive source-kernel degree.**
For the original self-extension inclusion \(i:\bar R\hookrightarrow R\),
`Mono i` is earned from the published short exact sequence, while
\(C_i:K_{\operatorname{inl}}^{n+1}(\bar R)\to K_{\operatorname{inl}}^{n+1}(R)\)
is not injective because it kills the proved nonzero \(k_{n+1}\).

Source: the actual original mono and nonzero kernel boundary values.
-/
theorem original_mono_positive_kernel_nonreflection (n : ℕ) :
    Mono injection ∧
      ¬ Function.Injective (sourceKernelCoefficient leftRetract (n + 1) injection) := by
  refine ⟨residueSelfExtension_shortExact.mono_f, ?_⟩
  intro hi
  apply positiveKernel_ne_zero n
  exact hi ((positiveKernel_inclusion_zero n).trans
    (sourceKernelCoefficient leftRetract (n + 1) injection).map_zero.symm)

end MathlibExtTest.SourceKernelZModFourBoundary
