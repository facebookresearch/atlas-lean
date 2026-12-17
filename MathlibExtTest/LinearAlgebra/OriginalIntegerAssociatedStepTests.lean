/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.OriginalAssociatedStepCoefficientMaps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Actual integer associated-step maps with zero-divisor coefficients

The original ambient module is the integers, the upper filtration step is all
integers and the lower step is the actual span of six. Scalar two preserves both
steps and yields a nonzero noninjective map on the original quotient; scalar three
is nonidentity there. A residue reader into ZMod six is constructed from the
actual integer-cast linear map and its vanishing on the lower step. It verifies
original quotient values without assuming a target quotient isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalIntegerAssociatedStep

/-- **Original upper filtration step.**

Use the actual submodule \(P=\mathbb Z\subseteq\mathbb Z\).

Source: derived here.
-/
abbrev P : Submodule ℤ ℤ := ⊤

/-- **Original lower filtration step.**

Use the actual submodule \(Q=\operatorname{span}_{\mathbb Z}\{6\}\).

Source: derived here.
-/
def Q : Submodule ℤ ℤ := Submodule.span ℤ {6}

/-- **Original associated-step quotient.**

Use the actual module \(G=P/(Q\cap P)\), with its original quotient map.

Source: derived here.
-/
abbrev G := P ⧸ Submodule.originalStepSubmodule P Q

/-- **Original integer residue linear map.**

Map the original upper-step integer \(x\) to its residue \(x\bmod6\).

Source: derived here.
-/
def residue : P →ₗ[ℤ] ZMod 6 where
  toFun x := x.val
  map_add' _ _ := by simp
  map_smul' a x := by
    change ((a * x.val : ℤ) : ZMod 6) = a • (x.val : ZMod 6)
    simp [zsmul_eq_mul]

/-- **Original lower step has zero actual residue.**

Every integer in the actual span of six has residue zero modulo six.

Source: derived here.
-/
theorem residue_lower : Submodule.originalStepSubmodule P Q ≤ LinearMap.ker residue := by
  intro x hx
  change x.val ∈ Q at hx
  change (x.val : ZMod 6) = 0
  apply Submodule.span_induction (p := fun z : ℤ => (z : ZMod 6) = 0) ?_ ?_ ?_ ?_ hx
  · intro z hz
    have : z = 6 := Set.mem_singleton_iff.mp hz
    subst z
    norm_num
  · norm_num
  · intro x y hx hy
    simp [hx, hy]
  · intro a x hx
    simp [hx]

/-- **Actual quotient residue reader.**

The native quotient lift \(\rho:G\to\mathbb Z/6\) reads the original
upper-step representative and kills only the proved original lower-step classes.

Source: derived here.
-/
def quotientResidue : G →ₗ[ℤ] ZMod 6 :=
  (Submodule.originalStepSubmodule P Q).liftQ residue residue_lower

/-- **Actual original integer class.**

For \(z\in\mathbb Z\), use the original class of \(z\in P\) in \(G\).

Source: derived here.
-/
def cls (z : ℤ) : G := Submodule.Quotient.mk (⟨z, trivial⟩ : P)

/-- **Original quotient residue readout.**

The actual reader satisfies \(\rho([z])=z\bmod6\).

Source: derived here.
-/
theorem quotientResidue_cls (z : ℤ) : quotientResidue (cls z) = z := rfl

/-- **Actual scalar-two associated-step map.**

The original coefficient map \(f(x)=2x\) preserves upper and lower steps,
so it induces \(f_G:G\to G\) through the native quotient construction.

Source: derived here.
-/
def two : G →ₗ[ℤ] G :=
  Submodule.originalAssociatedStepMap (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) P Q P Q
    (by intro x hx; trivial) (by intro x hx; exact Q.smul_mem (2 : ℤ) hx)

/-- **Actual scalar-three associated-step map.**

The original coefficient map \(g(x)=3x\) preserves both original steps and
induces the actual map \(g_G:G\to G\).

Source: derived here.
-/
def three : G →ₗ[ℤ] G :=
  Submodule.originalAssociatedStepMap (3 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) P Q P Q
    (by intro x hx; trivial) (by intro x hx; exact Q.smul_mem (3 : ℤ) hx)

/-- **Original scalar-two quotient value.**

The actual associated-step map sends \([z]\) to the original class \([2z]\).

Source: derived here.
-/
theorem two_cls (z : ℤ) : two (cls z) = cls (2 * z) := rfl

/-- **Original scalar-three quotient value.**

The actual associated-step map sends \([z]\) to the original class \([3z]\).

Source: derived here.
-/
theorem three_cls (z : ℤ) : three (cls z) = cls (3 * z) := rfl

/-- **Original class three is nonzero.**

The actual residue reader gives \(\rho([3])=3\neq0\).

Source: derived here.
-/
theorem cls_three_ne_zero : cls 3 ≠ 0 := by
  intro h
  have hh := congrArg quotientResidue h
  rw [quotientResidue_cls, map_zero] at hh
  norm_num at hh

/-- **Original scalar-two quotient map kills a nonzero class.**

The original value \(f_G([3])=[6]=0\) follows from actual membership \(6\in Q\).

Source: derived here.
-/
theorem two_cls_three_zero : two (cls 3) = 0 := by
  rw [two_cls]
  change Submodule.Quotient.mk (⟨6, trivial⟩ : P) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (by simp)

/-- **Original scalar-two associated-step map is not injective.**

The actual nonzero class \([3]\) and zero class have the same \(f_G\) image.

Source: derived here.
-/
theorem two_not_injective : ¬ Function.Injective two := by
  intro h
  exact cls_three_ne_zero (h (two_cls_three_zero.trans (map_zero two).symm))

/-- **Original scalar-two map has a nonzero original quotient value.**

The actual residue reader gives \(\rho(f_G([1]))=2\neq0\).

Source: derived here.
-/
theorem two_cls_one_ne_zero : two (cls 1) ≠ 0 := by
  intro h
  have hh := congrArg quotientResidue h
  rw [two_cls, quotientResidue_cls, map_zero] at hh
  norm_num at hh

/-- **Original scalar-three map is not identity.**

The actual residue values \(\rho(g_G([1]))=3\) and \(\rho([1])=1\) differ.

Source: derived here.
-/
theorem three_ne_id : three ≠ LinearMap.id := by
  intro h
  have hh := congrArg (fun f : G →ₗ[ℤ] G => quotientResidue (f (cls 1))) h
  rw [three_cls, quotientResidue_cls] at hh
  change (3 : ZMod 6) = 1 at hh
  norm_num at hh

end OriginalIntegerAssociatedStep
