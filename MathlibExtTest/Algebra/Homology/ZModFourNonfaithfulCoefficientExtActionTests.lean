/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtAction
public import MathlibExtTest.Algebra.Homology.ZModFourCoefficientIntertwiningTests

/-!
# A nonfaithful coefficient-End action modulo four

Put $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. The original periodic
resolution and actual rank-two comparison maps give the source action of
$\operatorname{End}(\mathrm{Id}_{R\text{-}\mathrm{Mod}})^{\mathrm{op}}$ on
$\operatorname{Ext}_R^n(k,k)$. The nonzero scalar-two natural transformation acts
by zero, and scalar three differs from identity but induces the identity action.

Thus the action is noninjective in every degree, including degrees with the
original nonzero positive unit class. All action maps use the actual augmented
comparison maps and their computed homotopy equivalence.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourNaturalCoefficient
open MathlibExtTest.ZModFourRankTwoResolutionComparison
open MathlibExtTest.ZModFourCoefficientIntertwining

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourNonfaithfulCoefficientExtAction

/-- **The given-model source action.** For $R=\mathbb Z/4\mathbb Z$ and
$k=\mathbb Z/2\mathbb Z$, the original periodic resolution and its supplied
rank-two comparison model give the opposite coefficient-End action on
$\operatorname{Ext}_R^n(k,k)$.

Source: derived here.
-/
abbrev action (n : ℕ) : (End I)ᵐᵒᵖ →* AddMonoid.End (Ext.{0} residue residue n) :=
  coefficientSourceExtAction resolution wideResolution reverseComparison forwardComparison
    residue n

/-- For the identity coefficient functor on $\mathbb Z/4\mathbb Z$-modules,
the opposite scalar-three natural endomorphism differs from the identity element.

Source: derived here.
-/
theorem scalarThree_op_ne_one :
    MulOpposite.op (End.of (scalarTransformation 3) : End I) ≠ 1 := by
  intro h
  have hh := congrArg (fun a : (End I)ᵐᵒᵖ => a.unop.asHom) h
  exact scalarTransformation_three_ne_id hh

/-- For the identity coefficient functor on $\mathbb Z/4\mathbb Z$-modules,
the opposite scalar-two natural endomorphism is nonzero.

Source: derived here.
-/
theorem scalarTwo_op_ne_zero :
    MulOpposite.op (End.of (scalarTransformation 2) : End I) ≠ 0 := by
  intro h
  have hh := congrArg (fun a : (End I)ᵐᵒᵖ => a.unop.asHom) h
  exact scalarTransformation_two_ne_zero hh

/-- On every Ext degree of $k=\mathbb Z/2\mathbb Z$ over $R=\mathbb Z/4\mathbb Z$,
the source action of the opposite scalar-three coefficient is identity.

Source: derived here.
-/
theorem action_three (n : ℕ) :
    action n (MulOpposite.op (End.of (scalarTransformation 3) : End I)) = 1 := by
  ext ξ
  change chainExtAction wideResolution wideResolution (comparedCoefficient 3).hom
      residue n ξ = ξ
  exact comparedCoefficient_three n ξ

/-- On every Ext degree of $k=\mathbb Z/2\mathbb Z$ over $R=\mathbb Z/4\mathbb Z$,
the source action of the nonzero opposite scalar-two coefficient is zero.

Source: derived here.
-/
theorem action_two (n : ℕ) :
    action n (MulOpposite.op (End.of (scalarTransformation 2) : End I)) = 0 := by
  ext ξ
  change chainExtAction wideResolution wideResolution (comparedCoefficient 2).hom
      residue n ξ = 0
  exact comparedCoefficient_two n ξ

/-- The source coefficient-End action on every $\operatorname{Ext}_R^n(k,k)$ for
$R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ is noninjective: scalar three
and identity are distinct coefficient elements with the same action.

Source: derived here.
-/
theorem action_not_injective (n : ℕ) : ¬ Function.Injective (action n) := by
  intro h
  have he : action n (MulOpposite.op (End.of (scalarTransformation 3) : End I)) =
      action n 1 := by rw [action_three, (action n).map_one]
  exact scalarThree_op_ne_one (h he)

example (n : ℕ) : ¬ Function.Injective (action n) := action_not_injective n
example : MulOpposite.op (End.of (scalarTransformation 2) : End I) ≠ 0 := scalarTwo_op_ne_zero
example (n : ℕ) : action (n + 1)
    (MulOpposite.op (End.of (scalarTransformation 2) : End I)) (positiveClass n 1) = 0 :=
  congrArg (fun f : AddMonoid.End (Ext.{0} residue residue (n + 1)) => f (positiveClass n 1))
    (action_two (n + 1))
example (n : ℕ) : positiveClass n 1 ≠ 0 := positiveClass_one_ne_zero n

end MathlibExtTest.ZModFourNonfaithfulCoefficientExtAction
