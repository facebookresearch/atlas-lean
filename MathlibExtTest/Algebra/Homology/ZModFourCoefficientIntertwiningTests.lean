/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import
  MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientConjugateExtNaturality
public import MathlibExtTest.Algebra.Homology.ZModFourComparisonPowerTests

/-!
# Coefficient intertwining on a rank-two resolution modulo four

Put $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. The periodic resolution
$P\to k$ on $R$ and the rank-two resolution $Q\to k$ have actual inclusion and
projection comparison maps. Combining them with the identity coefficient comparison
gives a homotopy equivalence $\mathrm{Id}_*(P)\simeq Q$ retaining both maps.

For scalar coefficient $\tau_a$ and original scalar chain map $U_b$, let $\kappa_a$
and $V_b$ be their literal transports to $Q$. The maps satisfy the graded equation
$(V_b^j)^*\kappa_a^*=\kappa_a^*(V_b^j)^*$. Scalar two kills every Ext class and
scalar three fixes every class. The transported unit is a nonidentity chain
projection with an explicit identity homotopy.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourNaturalCoefficient
open MathlibExtTest.ZModFourRankTwoResolutionComparison

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourCoefficientIntertwining

abbrev I := 𝟭 (ModuleCat.{0} R)

/-- For the periodic resolutions $P,Q\to\mathbb Z/2\mathbb Z$ over $R=\mathbb Z/4\mathbb Z$,
the identity coefficient comparison followed by termwise inclusion is an augmented
identity map $\phi:\mathrm{Id}_*(P)\to Q$.

Source: derived here.
-/
def forwardComparison :
    ProjectiveResolution.Hom (I.mapProjectiveResolution resolution) wideResolution (𝟙 residue) :=
  ((Functor.mapProjectiveResolutionIdHom resolution).comp inclusionComparison).cast
    (Category.id_comp (𝟙 residue))

/-- For the periodic resolutions $P,Q\to\mathbb Z/2\mathbb Z$ over $R=\mathbb Z/4\mathbb Z$,
termwise projection followed by the inverse identity coefficient comparison is an
augmented identity map $\psi:Q\to\mathrm{Id}_*(P)$.

Source: derived here.
-/
def reverseComparison :
    ProjectiveResolution.Hom wideResolution (I.mapProjectiveResolution resolution) (𝟙 residue) :=
  (projectionComparison.comp (Functor.mapProjectiveResolutionIdInvHom resolution)).cast
    (Category.id_comp (𝟙 residue))

/-- For the periodic and rank-two resolutions over $\mathbb Z/4\mathbb Z$, the
actual forward and reverse augmented maps give a homotopy equivalence
$e:\mathrm{Id}_*(P)\simeq Q$.

Source: derived here.
-/
def comparedIdentityEquiv :
    HomotopyEquiv (I.mapProjectiveResolution resolution).complex wideResolution.complex :=
  comparisonEquivOfHoms (I.mapProjectiveResolution resolution) wideResolution
    forwardComparison reverseComparison

/-- For the comparison $e:\mathrm{Id}_*(P)\simeq Q$ over $\mathbb Z/4\mathbb Z$,
the chain product $ee^{-1}$ is the same first-coordinate projection as the original
termwise inclusion/projection equivalence between $P$ and $Q$.

Source: derived here.
-/
theorem comparedIdentityEquiv_projection :
    comparedIdentityEquiv.inv ≫ comparedIdentityEquiv.hom =
      actualComparison.inv ≫ actualComparison.hom := by
  change (projectionComparison.hom ≫ (Functor.mapProjectiveResolutionIdIso resolution).inv) ≫
      ((Functor.mapProjectiveResolutionIdIso resolution).hom ≫ inclusionComparison.hom) =
    actualComparison.inv ≫ actualComparison.hom
  rw [Category.assoc, Iso.inv_hom_id_assoc, actualComparison_inv, actualComparison_hom]

/-- For the rank-two resolution of $\mathbb Z/2\mathbb Z$ over $\mathbb Z/4\mathbb Z$,
the product $ee^{-1}$ of the actual identity-mapped comparison is a nonidentity
chain projection.

Source: derived here.
-/
theorem comparedIdentityEquiv_projection_ne_id :
    comparedIdentityEquiv.inv ≫ comparedIdentityEquiv.hom ≠ 𝟙 wideResolution.complex := by
  rw [comparedIdentityEquiv_projection]
  exact actualComparison_inv_hom_ne_id

/-- For the same rank-two comparison $e:\mathrm{Id}_*(P)\simeq Q$, the actual
nonidentity product $ee^{-1}$ has a chain homotopy to $1_Q$.

Source: derived here.
-/
def comparedIdentityProjectionHomotopy :
    Homotopy (comparedIdentityEquiv.inv ≫ comparedIdentityEquiv.hom)
      (𝟙 wideResolution.complex) := comparedIdentityEquiv.homotopyInvHomId

/-- For the rank-two periodic resolution $Q\to k$ over $R=\mathbb Z/4\mathbb Z$,
transport of scalar coefficient $\tau_a$ through the actual identity-mapped
comparison maps gives the augmented map $\kappa_a=\phi(\tau_a)_P\psi$.

Source: derived here.
-/
def comparedCoefficient (a : R) :
    ProjectiveResolution.Hom wideResolution wideResolution ((scalarTransformation a).app residue) :=
  coefficientConjugateHom resolution wideResolution wideResolution
    reverseComparison forwardComparison (scalarTransformation a)

/-- For the actual rank-two comparison over $\mathbb Z/4\mathbb Z$, the transported
unit coefficient $\kappa_1$ is the literal comparison product $ee^{-1}$ on $Q$.

Source: derived here.
-/
theorem comparedCoefficient_one_projection :
    (comparedCoefficient 1).hom = comparedIdentityEquiv.inv ≫ comparedIdentityEquiv.hom := by
  have h : ((scalarTransformation 1).mapProjectiveResolution resolution).hom =
      𝟙 (I.mapProjectiveResolution resolution).complex := by
    ext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (1 : R) • x = x
    exact one_smul R x
  change reverseComparison.hom ≫
      ((scalarTransformation 1).mapProjectiveResolution resolution).hom ≫
      forwardComparison.hom = comparedIdentityEquiv.inv ≫ comparedIdentityEquiv.hom
  simpa only [h, Category.id_comp] using
    (rfl : reverseComparison.hom ≫ forwardComparison.hom =
      comparedIdentityEquiv.inv ≫ comparedIdentityEquiv.hom)

/-- For the rank-two periodic resolution $Q\to k$ over $R=\mathbb Z/4\mathbb Z$,
transport of the original scalar chain map $U_b=b1_P$ through the actual
identity-mapped comparison is $V_b=\phi\mathrm{Id}_*(U_b)\psi$.

Source: derived here.
-/
def comparedEnd (b : R) : End wideResolution.complex :=
  comparisonConjugateEndOfHoms (I.mapProjectiveResolution resolution) wideResolution
    forwardComparison reverseComparison
    ((I.mapHomologicalComplex (.down ℕ)).mapEnd (End.of (generatedHom b).hom))

/-- For scalar $a\in\mathbb Z/4\mathbb Z$ and the actual rank-two comparison,
the transported coefficient map $\kappa_a$ is homotopic to the original
termwise inclusion/projection transport of scalar multiplication on $P$.

Source: derived here.
-/
def comparedCoefficientHomotopy (a : R) :
    Homotopy (comparedCoefficient a).hom (transportedScalarHom a).hom := by
  let κ := (comparedCoefficient a).cast (scalarTransformation_residue a)
  exact liftHomotopy (coefficient (reduction a)) _ _
    κ.hom_comp_π (transportedScalarHom a).hom_comp_π

/-- For scalar $b\in\mathbb Z/4\mathbb Z$ and the actual rank-two comparison,
the transported endomorphism $V_b$ is homotopic to the original
termwise inclusion/projection transport of the scalar chain map $U_b$.

Source: derived here.
-/
def comparedEndHomotopy (b : R) :
    Homotopy (comparedEnd b).asHom (transportedScalarHom b).hom := by
  let a := mappedComparisonConjugateEndHom resolution wideResolution
    forwardComparison reverseComparison (End.of (generatedHom b).hom)
  let c : ProjectiveResolution.Hom wideResolution wideResolution (coefficient (reduction b)) :=
    a.cast (by
      change chainBaseMap resolution resolution (generatedHom b).hom = coefficient (reduction b)
      exact chainBaseMap_of_hom resolution resolution (generatedHom b))
  exact liftHomotopy (coefficient (reduction b)) _ _
    c.hom_comp_π (transportedScalarHom b).hom_comp_π

/-- On the rank-two periodic resolution over $\mathbb Z/4\mathbb Z$, the actual
coefficient transport $\kappa_a$ has the same action as the original transported
scalar on every $\operatorname{Ext}_R^n(k,k)$.

Source: derived here.
-/
theorem comparedCoefficient_chainExtAction (a : R) (n : ℕ)
    (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution (comparedCoefficient a).hom residue n ξ =
      chainExtAction wideResolution wideResolution (transportedScalarHom a).hom residue n ξ :=
  chainExtAction_homotopy wideResolution wideResolution (comparedCoefficientHomotopy a) n ξ

/-- On the rank-two periodic resolution over $\mathbb Z/4\mathbb Z$, each power of
the actual transported endomorphism $V_b$ has the same Ext action as the corresponding
power of the original inclusion/projection scalar transport.

Source: derived here.
-/
theorem comparedEnd_power_chainExtAction (b : R) (j n : ℕ)
    (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution ((comparedEnd b) ^ j).asHom residue n ξ =
      chainExtAction wideResolution wideResolution
        ((End.of (transportedScalarHom b).hom) ^ j).asHom residue n ξ := by
  let q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.down ℕ)
  have h : q.mapEnd (comparedEnd b) = q.mapEnd (End.of (transportedScalarHom b).hom) := by
    apply End.ext
    exact HomotopyCategory.eq_of_homotopy _ _ (comparedEndHomotopy b)
  have hp : q.mapEnd ((comparedEnd b) ^ j) =
      q.mapEnd ((End.of (transportedScalarHom b).hom) ^ j) := by
    rw [map_pow, h, map_pow]
  exact chainExtAction_eq_of_quotient_eq wideResolution wideResolution
    (congrArg End.asHom hp) n ξ

/-- For the actual rank-two comparison over $\mathbb Z/4\mathbb Z$, every Ext
degree satisfies $(V_b^j)^*\kappa_a^*\xi=\kappa_a^*(V_b^j)^*\xi$ for the original
scalar coefficient $\tau_a$ and original scalar chain map $U_b$.

Source: derived here.
-/
theorem actual_coefficient_power_intertwining (a b : R) (j n : ℕ)
    (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution ((comparedEnd b) ^ j).asHom residue n
        (chainExtAction wideResolution wideResolution (comparedCoefficient a).hom residue n ξ) =
      chainExtAction wideResolution wideResolution (comparedCoefficient a).hom residue n
        (chainExtAction wideResolution wideResolution ((comparedEnd b) ^ j).asHom residue n ξ) := by
  simpa only [comparedCoefficient, comparedEnd] using
    coefficientConjugatePowerNaturality_chainExtAction resolution wideResolution wideResolution
      forwardComparison reverseComparison forwardComparison reverseComparison
      (scalarTransformation a) (End.of (generatedHom b).hom) j n ξ

/-- In every Ext degree of the residue module over $\mathbb Z/4\mathbb Z$,
the actual transported coefficient $\kappa_2$ acts by zero.

Source: derived here.
-/
theorem comparedCoefficient_two (n : ℕ) (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution (comparedCoefficient 2).hom residue n ξ = 0 := by
  rw [comparedCoefficient_chainExtAction, transportedScalar_two]

/-- In every Ext degree of the residue module over $\mathbb Z/4\mathbb Z$,
the actual transported coefficient $\kappa_3$ acts by identity.

Source: derived here.
-/
theorem comparedCoefficient_three (n : ℕ) (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution (comparedCoefficient 3).hom residue n ξ = ξ := by
  rw [comparedCoefficient_chainExtAction, transportedScalar_three]

/-- For the actual rank-two comparison over $\mathbb Z/4\mathbb Z$, every positive
power of the transported scalar endomorphism $V_2$ acts by zero on every Ext class.

Source: derived here.
-/
theorem comparedEnd_two_positive_power (j n : ℕ) (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution ((comparedEnd 2) ^ (j + 1)).asHom
        residue n ξ = 0 := by
  rw [comparedEnd_power_chainExtAction]
  exact MathlibExtTest.ZModFourComparisonPower.transportedScalar_two_positive_power j n ξ

/-- For the actual rank-two comparison over $\mathbb Z/4\mathbb Z$, every power of
the transported scalar endomorphism $V_3$ acts by identity on every Ext class.

Source: derived here.
-/
theorem comparedEnd_three_power (j n : ℕ) (ξ : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution ((comparedEnd 3) ^ j).asHom residue n ξ = ξ := by
  rw [comparedEnd_power_chainExtAction]
  exact MathlibExtTest.ZModFourComparisonPower.transportedScalar_three_power j n ξ

example : comparedIdentityEquiv.inv ≫ comparedIdentityEquiv.hom ≠ 𝟙 _ :=
  comparedIdentityEquiv_projection_ne_id
example : Nonempty (Homotopy (comparedIdentityEquiv.inv ≫ comparedIdentityEquiv.hom) (𝟙 _)) :=
  ⟨comparedIdentityProjectionHomotopy⟩
example : (comparedCoefficient 1).hom ≠ 𝟙 _ := by
  rw [comparedCoefficient_one_projection]
  exact comparedIdentityEquiv_projection_ne_id
example (n : ℕ) : positiveClass n 1 ≠ 0 := positiveClass_one_ne_zero n
example (n : ℕ) : chainExtAction wideResolution wideResolution (comparedCoefficient 2).hom
    residue (n + 1) (positiveClass n 1) = 0 := comparedCoefficient_two _ _
example (n : ℕ) : chainExtAction wideResolution wideResolution (comparedCoefficient 3).hom
    residue (n + 1) (positiveClass n 1) = positiveClass n 1 := comparedCoefficient_three _ _
example (j n : ℕ) : chainExtAction wideResolution wideResolution ((comparedEnd 2) ^ (j + 1)).asHom
    residue (n + 1) (positiveClass n 1) = 0 := comparedEnd_two_positive_power j _ _
example (j n : ℕ) : chainExtAction wideResolution wideResolution ((comparedEnd 3) ^ j).asHom
    residue (n + 1) (positiveClass n 1) = positiveClass n 1 := comparedEnd_three_power j _ _
example (j n : ℕ) :
    chainExtAction wideResolution wideResolution ((comparedEnd 3) ^ j).asHom residue (n + 1)
        (chainExtAction wideResolution wideResolution (comparedCoefficient 2).hom
          residue (n + 1) (positiveClass n 1)) =
      chainExtAction wideResolution wideResolution (comparedCoefficient 2).hom residue (n + 1)
        (chainExtAction wideResolution wideResolution ((comparedEnd 3) ^ j).asHom
          residue (n + 1) (positiveClass n 1)) := actual_coefficient_power_intertwining 2 3 j _ _

end MathlibExtTest.ZModFourCoefficientIntertwining
