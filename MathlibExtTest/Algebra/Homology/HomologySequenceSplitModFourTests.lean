/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequenceSplitMaps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonidentity original split-sequence quasi-isomorphism over ZMod four

The original complex is the single integer module ZMod four. Multiplication
by three is an actual involutive automorphism, with nonidentity coefficient
readout. The original sequence map uses it on the first summand and the identity
on the last. The middle quasi-isomorphism is obtained from the new native
long-exact-sequence criterion. Scalar two remains a genuinely noninvertible
coefficient endomorphism with a nonzero value.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.HomologySequence

namespace CochainComplex.HomologySequenceSplitModFour

/-- **Original integer-module category.**

Use \(C=\mathrm{Mod}_{\mathbb Z}\) in universe zero.

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ

/-- **Original nonzero coefficient module.**

Let \(M=\mathbb Z/4\mathbb Z\) with the native integer-module structure.

Source: derived here.
-/
abbrev M : C := ModuleCat.of ℤ (ZMod 4)

/-- **Original single complex.**

Let \(X=M[0]\), the actual ordinary cochain single complex in integer degree zero.

Source: derived here.
-/
def X : CochainComplex C ℤ := (CochainComplex.singleFunctor C (0 : ℤ)).obj M

/-- **Actual scalar-three coefficient map.**

The original map \(t:M\to M\) is \(x\mapsto3x\).

Source: derived here.
-/
def three : M ⟶ M := ModuleCat.ofHom (3 • LinearMap.id : M →ₗ[ℤ] M)

/-- **Original scalar-three coefficient readout.**

For every \(x\in M\), \(t(x)=3x\).

Source: derived here.
-/
theorem three_apply (x : ZMod 4) : three.hom x = 3 • x := rfl

/-- **Scalar-three is an actual involution.**

On the original coefficient module, \(t^2=1_M\), since \(9=1\) modulo four.

Source: derived here.
-/
theorem three_comp_three : three ≫ three = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℤ) • ((3 : ℤ) • x) = x
  simp only [← Int.cast_smul_eq_zsmul (R := ZMod 4), Int.cast_ofNat,
    smul_smul]
  norm_num


/-- **Original scalar-three isomorphism.**

The actual map \(t:M\to M\) has itself as inverse.

Source: derived here.
-/
def threeIso : M ≅ M where
  hom := three
  inv := three
  hom_inv_id := three_comp_three
  inv_hom_id := three_comp_three

/-- **Actual single-complex scalar-three arrow.**

The original chain map \(u:X\to X\) is the native single functor applied to \(t\).

Source: derived here.
-/
def u : X ⟶ X := (CochainComplex.singleFunctor C (0 : ℤ)).map three

/-- **Original single-complex isomorphism.**

The native single functor maps \(t\) and its earned inverse to \(X\simeq X\).

Source: derived here.
-/
def uIso : X ≅ X := (CochainComplex.singleFunctor C (0 : ℤ)).mapIso threeIso

/-- **The actual scalar-three arrow is a quasi-isomorphism.**

The actual single-complex map \(u\) is a quasi-isomorphism via its earned isomorphism.

Source: derived here.
-/
theorem u_quasiIso : QuasiIso u := by
  change QuasiIso uIso.hom
  infer_instance

/-- **Original short exact split sequence.**

Use \(S:X\to X\oplus X\to X\) with native inclusion and projection.

Source: derived here.
-/
def S : ShortComplex (CochainComplex C ℤ) := splitSequence X X

/-- **Original splitting earns exactness.**

The actual sequence \(S\) is short exact by its native biproduct splitting.

Source: derived here.
-/
theorem S_shortExact : S.ShortExact := splitSequence_shortExact X X

/-- **Nonidentity coefficient sequence map.**

The actual sequence map \(v:S\to S\) has components \(u,u\oplus1,1\).

Source: derived here.
-/
def v : S ⟶ S := splitSequenceMap u (𝟙 X)

/-- **The actual middle map is a quasi-isomorphism by the original long exact sequence.**

From \(\operatorname{QI}(u)\) and \(\operatorname{QI}(1_X)\), the original
middle map \(v_2=u\oplus1_X\) is a quasi-isomorphism.

Source: derived here.
-/
theorem middle_quasiIso : QuasiIso v.τ₂ :=
  quasiIso_middle v S_shortExact S_shortExact u_quasiIso inferInstance

/-- **Nonidentity original coefficient value.**

The actual coefficient map satisfies \(t(1)=3\neq1\).

Source: derived here.
-/
theorem three_one : three.hom (1 : ZMod 4) = 3 := by norm_num [three_apply]

/-- **Original scalar-three map is not identity.**

The actual coefficient endomorphism \(t\) differs from \(1_M\).

Source: derived here.
-/
theorem three_ne_id : three ≠ 𝟙 M := by
  intro h
  have h1 := congrArg (fun f : M ⟶ M => f.hom (1 : ZMod 4)) h
  norm_num [three_apply] at h1

/-- **Original scalar-two coefficient map.**

Use \(s:M\to M\), \(x\mapsto2x\), on the same original module.

Source: derived here.
-/
def two : M ⟶ M := ModuleCat.ofHom (2 • LinearMap.id : M →ₗ[ℤ] M)

/-- **Original scalar-two coefficient readout.**

For every \(x\in M\), \(s(x)=2x\).

Source: derived here.
-/
theorem two_apply (x : ZMod 4) : two.hom x = 2 • x := rfl

/-- **Original scalar-two has a nonzero value.**

The same original coefficient map satisfies \(s(1)=2\neq0\).

Source: derived here.
-/
theorem two_one_ne_zero : two.hom (1 : ZMod 4) ≠ 0 := by norm_num [two_apply]

/-- **Original scalar-two kills a nonzero element.**

The original element \(2\neq0\) satisfies \(s(2)=0\).

Source: derived here.
-/
theorem two_two_zero : two.hom (2 : ZMod 4) = 0 := by norm_num [two_apply]

/-- **Original scalar-two map is not mono.**

The actual map \(s\) is not a monomorphism, witnessed by its values on \(2,0\).

Source: derived here.
-/
theorem two_not_mono : ¬ Mono two := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective two).1 inferInstance
  have h2 : (2 : ZMod 4) = 0 := hi (by norm_num [two_apply])
  norm_num at h2

end CochainComplex.HomologySequenceSplitModFour
