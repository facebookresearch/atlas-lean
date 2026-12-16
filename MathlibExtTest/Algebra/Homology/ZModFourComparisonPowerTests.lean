/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonExtAction
public import MathlibExtTest.Algebra.Homology.ZModFourRankTwoResolutionComparisonTests

/-!
# Powers after a rank-two resolution comparison modulo four

Put $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Let $P\to k$ be the periodic
resolution on $R$ with differential $2$, and $Q\to k$ the resolution on $R^2$ with
alternating differentials $\operatorname{diag}(2,0)$ and $\operatorname{diag}(2,1)$.
Termwise inclusion $\iota$ and projection $p$ give a homotopy equivalence. For
$U_a=a1_P$ put $V_a=\iota U_a p$. All powers of $V_a$ have the same Ext action as
the corresponding powers of $U_a$. Positive powers of $V_2$ kill every class,
and every power of $V_3$ fixes every class.

The transported unit $V_1$ is a nonidentity projection on the chain complex $Q$,
while its homotopy class and its Ext action are identity. Thus the computation
retains the distinction between the literal chain maps and their homotopy actions.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourNaturalCoefficient
open MathlibExtTest.ZModFourRankTwoResolutionComparison

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourComparisonPower

/-- For the periodic resolutions $P,Q\to k$ over $R=\mathbb Z/4\mathbb Z$, let
$V_a=\iota(a1_P)p$ be the scalar map transported through inclusion and projection.
Every natural power of $V_a$ has the same action on $\operatorname{Ext}_R^n(k,k)$
as the corresponding power of $a1_P$.

Source: derived here.
-/
theorem transportedScalar_pow_chainExtAction (a : R) (j n : ℕ)
    (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution ((End.of (transportedScalarHom a).hom) ^ j).asHom
        residue n ξ =
      chainExtAction resolution resolution ((End.of (generatedHom a).hom) ^ j).asHom
        residue n ξ := by
  simpa only [comparisonConjugateEndOfHoms, transportedScalarHom_hom,
    actualComparison_hom, actualComparison_inv] using
      comparisonConjugateEndOfHoms_pow_chainExtAction resolution wideResolution
        inclusionComparison projectionComparison (End.of (generatedHom a).hom) j n ξ

/-- For the rank-two periodic resolution $Q\to k$ over $R=\mathbb Z/4\mathbb Z$,
every positive power of the transported scalar map $V_2=\iota(2\,1_P)p$ acts by zero
on every $\xi\in\operatorname{Ext}_R^n(k,k)$.

Source: derived here.
-/
theorem transportedScalar_two_positive_power (j n : ℕ) (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution ((End.of (transportedScalarHom 2).hom) ^ (j + 1)).asHom
        residue n ξ = 0 := by
  rw [transportedScalar_pow_chainExtAction, chainExtAction_end_pow_succ]
  exact generatedHom_two_chainExtAction n _

/-- For the rank-two periodic resolution $Q\to k$ over $R=\mathbb Z/4\mathbb Z$,
every natural power of the transported scalar map $V_3=\iota(3\,1_P)p$ fixes every
$\xi\in\operatorname{Ext}_R^n(k,k)$.

Source: derived here.
-/
theorem transportedScalar_three_power (j n : ℕ) (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution ((End.of (transportedScalarHom 3).hom) ^ j).asHom
        residue n ξ = ξ := by
  rw [transportedScalar_pow_chainExtAction]
  induction j with
  | zero => simpa only [pow_zero, End.one_asHom] using chainExtAction_id resolution n ξ
  | succ j hj =>
    rw [chainExtAction_end_pow_succ, generatedHom_three_chainExtAction, hj]

/-- In the periodic resolution $Q\to\mathbb Z/2\mathbb Z$ with terms
$(\mathbb Z/4\mathbb Z)^2$, the transported unit $V_1=\iota p$ equals the literal
first-coordinate projection supplied by the comparison homotopy equivalence.

Source: derived here.
-/
theorem transportedScalar_one_projection :
    (transportedScalarHom 1).hom = actualComparison.inv ≫ actualComparison.hom := by
  rw [transportedScalarHom_hom, generatedHom_hom_smul, one_smul, Category.id_comp]

/-- For the rank-two periodic resolution $Q\to\mathbb Z/2\mathbb Z$, the transported
unit $V_1=\iota p$ is not the identity chain map: it kills the extra degree-zero coordinate.

Source: derived here.
-/
theorem transportedScalar_one_ne_id :
    (transportedScalarHom 1).hom ≠ 𝟙 wideResolution.complex := by
  rw [transportedScalar_one_projection]
  exact actualComparison_inv_hom_ne_id

/-- For the periodic resolution $Q\to\mathbb Z/2\mathbb Z$ with rank-two free terms,
the transported unit $V_1=\iota p$ has an explicit chain homotopy to $1_Q$.

Source: derived here.
-/
def transportedScalar_one_homotopy : Homotopy (transportedScalarHom 1).hom (𝟙 wideResolution.complex) := by
  rw [transportedScalar_one_projection]
  exact actualProjectionHomotopy

example : (transportedScalarHom 1).hom ≠ 𝟙 _ := transportedScalar_one_ne_id
example : Nonempty (Homotopy (transportedScalarHom 1).hom (𝟙 _)) := ⟨transportedScalar_one_homotopy⟩
example (j n : ℕ) : chainExtAction wideResolution wideResolution
    ((End.of (transportedScalarHom 2).hom) ^ (j + 1)).asHom
    residue (n + 1) (positiveClass n 1) = 0 := transportedScalar_two_positive_power j _ _
example (j n : ℕ) : chainExtAction wideResolution wideResolution
    ((End.of (transportedScalarHom 3).hom) ^ j).asHom
    residue (n + 1) (positiveClass n 1) = positiveClass n 1 := transportedScalar_three_power j _ _

end MathlibExtTest.ZModFourComparisonPower
