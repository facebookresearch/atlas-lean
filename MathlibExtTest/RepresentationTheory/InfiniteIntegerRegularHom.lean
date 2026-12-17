/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Data.ZMod.Basic
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomGroupComparison

/-!
# **Actual regular-Hom computation over the infinite integer group**

Let \(G=\mathbf Z\) multiplicatively and \(A=\mathbf Z/4\mathbf Z\) with the original
trivial action. The ordinary untwisted \(H^1(G,A)\) contains the nonzero reduction
character \(n\mapsto n\bmod4\). The original regular-Hom representation is the existing
coinduced function representation; its actual degree-zero class of \(1\) has constant
coinduced reader \(1\) on all of the infinite group. Every positive regular-Hom cohomology
degree vanishes, and the original comparison from the trivial group is a cochain
quasi-isomorphism. No finite-group or invertible-order condition is present.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits groupCohomology

namespace InfiniteIntegerRegularHom

/-- **The actual infinite integer group.** The existing multiplicative form is \(G=\mathbf Z\).

Source: derived here. -/
abbrev G := Multiplicative ℤ

/-- **The original modular coefficient representation.**
The object \(A\) is \(\mathbf Z/4\mathbf Z\) with the existing trivial \(\mathbf Z\)-action.

Source: derived here. -/
abbrev A : Rep (ZMod 4) G := Rep.trivial (ZMod 4) G (ZMod 4)

/-- **The actual reduction character on the integer group.**
The original additive character sends \(n\) to \(n\bmod4\).

Source: derived here. -/
def reductionCharacter : Additive G →+ A where
  toFun x := (x.toMul.toAdd : ZMod 4)
  map_zero' := rfl
  map_add' x y := by
    change (((x.toMul.toAdd + y.toMul.toAdd : ℤ) : ZMod 4)) =
      (x.toMul.toAdd : ZMod 4) + (y.toMul.toAdd : ZMod 4)
    exact Int.cast_add _ _

/-- **The original untwisted first cohomology class.**
The existing trivial-action \(H^1\) chart sends the reduction character to its actual class.

Source: derived here. -/
def reductionClass : groupCohomology A 1 := (H1IsoOfIsTrivial A).inv reductionCharacter

/-- **The original reduction class is nonzero.**
Its existing \(H^1\) reader takes the integer generator \(1\) to the nonzero element \(1\bmod4\).

Source: derived here. -/
theorem reductionClass_ne_zero : reductionClass ≠ 0 := by
  intro h
  have hr := congrArg (fun z => (H1IsoOfIsTrivial A).hom z
    (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)))) h
  have he := congrArg (fun f => f reductionCharacter) (H1IsoOfIsTrivial A).inv_hom_id
  have hev := congrArg (fun f => f (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)))) he
  change (H1IsoOfIsTrivial A).hom reductionClass
    (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ))) = 1 at hev
  rw [hev, map_zero] at hr
  exact one_ne_zero hr

/-- **The original regular-Hom class of one.**
This is the actual inverse class \(e_A^{-1}(1)\in H^0(G,\operatorname{Hom}(k[G],A))\).

Source: derived here. -/
def regularClassOne : groupCohomology ((Rep.ihom (Rep.leftRegular (ZMod 4) G)).obj A) 0 :=
  (regularHomH0Iso A).inv (1 : ZMod 4)

/-- **The original regular-Hom class of one is nonzero.**
Its actual coefficient reader is the nonzero modular element \(1\).

Source: derived here. -/
theorem regularClassOne_ne_zero : regularClassOne ≠ 0 := by
  intro h
  have hr := congrArg (regularHomH0Iso A).hom h
  rw [regularHomH0Iso_roundtrip, map_zero] at hr
  exact one_ne_zero hr

/-- **The actual coinduced reader of that class is constant on the infinite group.**
For every integer \(x\), the original coinduced coefficient of \(e_A^{-1}(1)\) equals \(1\).

Source: derived here. -/
theorem regularClassOne_coinduced_reader (x : G) :
    ((regularHomCoindIso A).hom.hom
      ((H0Iso ((Rep.ihom (Rep.leftRegular (ZMod 4) G)).obj A)).hom regularClassOne).val).val x =
        (1 : ZMod 4) := by
  rw [regularHomCoindIso_hom_apply]
  change A.ρ x
    (((H0Iso ((Rep.ihom (Rep.leftRegular (ZMod 4) G)).obj A)).hom
      ((regularHomH0Iso A).inv 1)).val (MonoidAlgebra.single x⁻¹ (1 : ZMod 4))) = 1
  rw [regularHomH0Iso_inv_generator]
  rfl

/-- **Every positive original regular-Hom cohomology degree is zero over the infinite group.**
For all \(n\ge0\), the actual \(H^{n+1}(\mathbf Z,\operatorname{Hom}(k[\mathbf Z],A))\) is zero.

Source: derived here. -/
theorem regularHom_positive_isZero (n : ℕ) :
    IsZero (groupCohomology ((Rep.ihom (Rep.leftRegular (ZMod 4) G)).obj A) (n + 1)) :=
  regularHomCohomology_isZero_succ A n

/-- **The original regular-Hom cochains compare from the trivial group without finiteness.**
The actual map induced by the unit homomorphism \(1\to\mathbf Z\) is a quasi-isomorphism.

Source: derived here. -/
theorem trivial_group_comparison_quasiIso :
    HomologicalComplex.QuasiIso
      (cochainsMap (1 : PUnit.{1} →* G) (regularHomGroupRestriction (1 : PUnit.{1} →* G) A)) :=
  regularHomGroupRestriction_cochains_quasiIso _ A

end InfiniteIntegerRegularHom
