/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientNatIsoExtCoherence
public import MathlibExtTest.Algebra.Homology.ZModFourNonfaithfulCoefficientExtActionTests
public import Mathlib.Tactic.Ring

/-!
# A nonidentity coefficient isomorphism with trivial Ext transport modulo four

For $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$, scalar three is a
nonidentity natural automorphism of the identity functor on $R$-modules. Both actual
coefficient comparison maps on the supplied rank-two projective model construct a
homotopy equivalence. The resulting additive equivalence on $\operatorname{Ext}^n_R(k,k)$
is identity in every degree.

Conjugation by this automorphism retains every scalar coefficient, including the
nonzero scalar-two element whose source action is zero. The original nonzero positive
unit classes remain fixed. These distinctions hold simultaneously at the level of
natural coefficient maps, given chain representatives and native Ext classes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourNaturalCoefficient
open MathlibExtTest.ZModFourRankTwoResolutionComparison
open MathlibExtTest.ZModFourCoefficientIntertwining
open MathlibExtTest.ZModFourNonfaithfulCoefficientExtAction

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourCoefficientNatIso

/-- **The scalar-three coefficient automorphism.** On modules over
$\mathbb Z/4\mathbb Z$, scalar three is its own inverse as an actual natural map
of the identity coefficient functor.

Source: derived here.
-/
def tripleIso : I ≅ I where
  hom := scalarTransformation 3
  inv := scalarTransformation 3
  hom_inv_id := scalarTransformation_three_squared
  inv_hom_id := scalarTransformation_three_squared

/-- **The coefficient automorphism is nonidentity.** The actual scalar-three
automorphism of the identity functor on $\mathbb Z/4\mathbb Z$-modules differs from
the identity, as its component on the regular module sends $1$ to $3$.

Source: derived here.
-/
theorem tripleIso_ne_refl : tripleIso ≠ Iso.refl I := by
  intro h
  exact scalarTransformation_three_ne_id (congrArg (fun e : I ≅ I => e.hom) h)

/-- **The original comparison maps.** The scalar-three coefficient automorphism
on the actual rank-two projective model of $k=\mathbb Z/2\mathbb Z$ constructs a
homotopy equivalence from its two given augmented chain maps.

Source: derived here.
-/
def tripleComparison : HomotopyEquiv wideResolution.complex wideResolution.complex :=
  coefficientNatIsoComparisonEquiv resolution wideResolution wideResolution
    reverseComparison forwardComparison reverseComparison forwardComparison tripleIso

/-- **The forward chain characteristic.** The actual scalar-three coefficient
comparison homotopy equivalence on the rank-two model has forward map equal to the
original augmented scalar-three comparison map.

Source: derived here.
-/
@[simp] theorem tripleComparison_hom : tripleComparison.hom = (comparedCoefficient 3).hom := rfl

/-- **The reverse chain characteristic.** The scalar-three coefficient comparison
homotopy equivalence on the actual rank-two model has the same given reverse map,
because scalar three is its own inverse modulo four.

Source: derived here.
-/
@[simp] theorem tripleComparison_inv : tripleComparison.inv = (comparedCoefficient 3).hom := rfl

/-- **The actual additive Ext equivalence.** The two given scalar-three comparison
maps on the rank-two projective model induce an additive self-equivalence of
$\operatorname{Ext}^n_{\mathbb Z/4\mathbb Z}(k,k)$.

Source: derived here.
-/
def tripleExtEquiv (n : ℕ) : Ext.{0} residue residue n ≃+ Ext.{0} residue residue n :=
  coefficientNatIsoExtEquiv resolution wideResolution wideResolution
    reverseComparison forwardComparison reverseComparison forwardComparison residue n tripleIso

/-- **Trivial Ext transport from a nonidentity coefficient automorphism.** On
$\operatorname{Ext}^n_R(k,k)$ for $R=\mathbb Z/4\mathbb Z$, the actual scalar-three
comparison equivalence is identity in every degree.

Source: derived here.
-/
theorem tripleExtEquiv_identity (n : ℕ) :
    tripleExtEquiv n = AddEquiv.refl (Ext.{0} residue residue n) := by
  ext ξ
  change chainExtAction wideResolution wideResolution (comparedCoefficient 3).hom
    residue n ξ = ξ
  exact comparedCoefficient_three n ξ

/-- **Scalar conjugation is unchanged.** The nonidentity scalar-three coefficient
automorphism of $\mathbb Z/4\mathbb Z$-modules conjugates each scalar natural
endomorphism to itself.

Source: derived here.
-/
theorem tripleIso_conj_scalar (a : R) :
    tripleIso.conj (End.of (scalarTransformation a)) = End.of (scalarTransformation a) := by
  apply End.ext
  rw [Iso.conj_apply_asHom]
  change scalarTransformation 3 ≫ scalarTransformation a ≫ scalarTransformation 3 =
    scalarTransformation a
  rw [scalarTransformation_comp, scalarTransformation_comp]
  have h : (3 : R) * (a * 3) = a := by
    calc
      _ = ((3 : R) * 3) * a := by ring
      _ = a := by rw [show (3 : R) * 3 = 1 from by decide, one_mul]
  rw [h]

/-- **The given-model intertwining square.** On every Ext degree of
$k=\mathbb Z/2\mathbb Z$ over $R=\mathbb Z/4\mathbb Z$, the actual scalar-three
Ext equivalence commutes with every original opposite scalar coefficient action.

Source: derived here.
-/
theorem tripleExtEquiv_action (a : R) (n : ℕ) (ξ : Ext.{0} residue residue n) :
    action n (MulOpposite.op (End.of (scalarTransformation a) : End I)) (tripleExtEquiv n ξ) =
      tripleExtEquiv n (action n (MulOpposite.op (End.of (scalarTransformation a) : End I)) ξ) := by
  simpa only [tripleIso_conj_scalar] using
    coefficientNatIsoExtEquiv_conjugation resolution wideResolution wideResolution
      reverseComparison forwardComparison reverseComparison forwardComparison residue n
      tripleIso (End.of (scalarTransformation a)) ξ

/-- **The original positive unit class is fixed.** For the actual periodic
resolution over $\mathbb Z/4\mathbb Z$, scalar-three coefficient transport fixes
the native nonzero class $1$ in every positive Ext degree.

Source: derived here.
-/
theorem tripleExtEquiv_positive_unit (n : ℕ) :
    tripleExtEquiv (n + 1) (positiveClass n 1) = positiveClass n 1 :=
  congrArg (fun e : Ext.{0} residue residue (n + 1) ≃+
    Ext.{0} residue residue (n + 1) => e (positiveClass n 1)) (tripleExtEquiv_identity (n + 1))

/-- **Nonzero positive transport.** The scalar-three coefficient equivalence of
the actual periodic projective model sends the original positive unit class to a
nonzero class in every positive degree.

Source: derived here.
-/
theorem tripleExtEquiv_positive_unit_ne_zero (n : ℕ) :
    tripleExtEquiv (n + 1) (positiveClass n 1) ≠ 0 := by
  rw [tripleExtEquiv_positive_unit]
  exact positiveClass_one_ne_zero n

example : tripleIso ≠ Iso.refl I := tripleIso_ne_refl
example (n : ℕ) : tripleExtEquiv n = AddEquiv.refl (Ext.{0} residue residue n) :=
  tripleExtEquiv_identity n
example : tripleIso.conj (End.of (scalarTransformation 2)) = End.of (scalarTransformation 2) :=
  tripleIso_conj_scalar 2
example (n : ℕ) : tripleExtEquiv (n + 1) (positiveClass n 1) ≠ 0 :=
  tripleExtEquiv_positive_unit_ne_zero n
example (n : ℕ) : action n (MulOpposite.op (End.of (scalarTransformation 2) : End I)) = 0 :=
  action_two n

end MathlibExtTest.ZModFourCoefficientNatIso
