/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonConjugation
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapExtAction
public import MathlibExtTest.Algebra.Homology.ZModFourNaturalCoefficientTests
public import Mathlib.LinearAlgebra.Prod

/-!
# A rank-two comparison over the integers modulo four

Put $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Compare the periodic resolution $P\to
k$ with terms $R$ and differential $2$ to $Q\to k$ with terms $R^2$, alternating differentials
$\operatorname{diag}(2,0)$ and $\operatorname{diag}(2,1)$, and augmentation
$(x,y)\mapsto\overline x$. The inclusion $x\mapsto(x,0)$ and projection $(x,y)\mapsto x$ are
augmented comparisons and give a homotopy equivalence. Their product on $Q$ is the nonidentity
projection onto the first coordinate, homotopic to identity. Scalar two acts by zero on every
Ext class after transport; scalar three acts by identity.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution CategoryTheory.TwoPeriodicComplexData
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourNaturalCoefficient

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourRankTwoResolutionComparison

abbrev wide : ModuleCat.{0} R := ModuleCat.of R (R × R)

instance wide_projective : Projective wide := by infer_instance

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. The even differential is
$d_e(x,y)=(2x,0)$.

Source: derived here.
-/
def wideEven : wide ⟶ wide :=
  ModuleCat.ofHom (double.hom.prodMap (0 : R →ₗ[R] R))

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. The odd differential is
$d_o(x,y)=(2x,y)$.

Source: derived here.
-/
def wideOdd : wide ⟶ wide :=
  ModuleCat.ofHom (double.hom.prodMap (LinearMap.id : R →ₗ[R] R))

@[simp] theorem wideEven_apply (x y : R) : wideEven (x, y) = ((2 : R) * x, 0) := rfl
@[simp] theorem wideOdd_apply (x y : R) : wideOdd (x, y) = ((2 : R) * x, y) := rfl

theorem wideEven_wideOdd : wideEven ≫ wideOdd = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (((2 : R) * ((2 : R) * x)), 0) = (0, 0)
  simp only [← mul_assoc, show (2 : R) * 2 = 0 by decide, zero_mul]

theorem wideOdd_wideEven : wideOdd ≫ wideEven = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (((2 : R) * ((2 : R) * x)), 0) = (0, 0)
  simp only [← mul_assoc, show (2 : R) * 2 = 0 by decide, zero_mul]

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. The maps
$d_e=\operatorname{diag}(2,0)$ and $d_o=\operatorname{diag}(2,1)$ give two-periodic data with
$d_ed_o=d_od_e=0$.

Source: derived here.
-/
def wideData : TwoPeriodicComplexData (ModuleCat.{0} R) :=
  ofEndomorphisms wide wideEven wideOdd wideEven_wideOdd wideOdd_wideEven

instance wideData_projective₀ : Projective wideData.P₀ := by
  change Projective wide
  infer_instance

instance wideData_projective₁ : Projective wideData.P₁ := by
  change Projective wide
  infer_instance

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For
$d_e=\operatorname{diag}(2,0)$ and $d_o=\operatorname{diag}(2,1)$, the alternating complex is
exact at its even term.

Source: derived here.
-/
theorem wide_even_exact : wideData.evenShortComplex.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  decide

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For
$d_e=\operatorname{diag}(2,0)$ and $d_o=\operatorname{diag}(2,1)$, the alternating complex is
exact at its odd term.

Source: derived here.
-/
theorem wide_odd_exact : wideData.oddShortComplex.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  decide

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. The comparison inclusion is
$\iota:R\to W$, $x\mapsto(x,0)$.

Source: derived here.
-/
def «include» : regular ⟶ wide := ModuleCat.ofHom (LinearMap.inl R R R)

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. The comparison projection
is $p:W\to R$, $(x,y)\mapsto x$.

Source: derived here.
-/
def project : wide ⟶ regular := ModuleCat.ofHom (LinearMap.fst R R R)

@[simp] theorem include_apply (x : R) : «include» x = (x, 0) := rfl
@[simp] theorem project_apply (x y : R) : project (x, y) = x := rfl

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. The augmentation $\pi:W\to
k$ is $\pi(x,y)=\overline x$.

Source: derived here.
-/
def wideQuotient : wide ⟶ residue := project ≫ quotient

@[simp] theorem wideQuotient_apply (x y : R) : wideQuotient (x, y) = reduction x := rfl

theorem wideQuotient_surjective : Function.Surjective wideQuotient := by
  intro x
  obtain ⟨r, hr⟩ := quotient_surjective x
  exact ⟨(r, 0), hr⟩

instance wideQuotient_epi : Epi wideQuotient :=
  (ModuleCat.epi_iff_surjective wideQuotient).2 wideQuotient_surjective

theorem wideOdd_wideQuotient : wideOdd ≫ wideQuotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change reduction ((2 : R) * x) = 0
  rw [reduction.map_mul, reduction_two, zero_mul]

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. The augmentation
$\pi(x,y)=\overline x$ satisfies $\ker\pi=\operatorname{im}d_o$ for $d_o(x,y)=(2x,y)$.

Source: derived here.
-/
theorem wideQuotient_exact :
    (ShortComplex.mk wideOdd wideQuotient wideOdd_wideQuotient).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  decide

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. Terms $W$, alternating
differentials $\operatorname{diag}(2,0)$ and $\operatorname{diag}(2,1)$, and augmentation
$(x,y)\mapsto\overline x$ give a projective resolution $Q\to k$.

Source: derived here.
-/
def wideResolution : ProjectiveResolution residue :=
  wideData.projectiveResolutionTo wide_even_exact wide_odd_exact wideQuotient
    wideOdd_wideQuotient wideQuotient_exact

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic data on
$R$ with differential $2$ and on $W$ with alternating diagonal differentials, $\iota(x)=(x,0)$
commutes with both parity maps.

Source: derived here.
-/
def inclusionData : TwoPeriodicComplexData.Hom data wideData where
  f₀ := «include»
  f₁ := «include»
  comm₀₁ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  comm₁₀ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic data on
$W$ with alternating diagonal differentials and on $R$ with differential $2$, $p(x,y)=x$
commutes with both parity maps.

Source: derived here.
-/
def projectionData : TwoPeriodicComplexData.Hom wideData data where
  f₀ := project
  f₁ := project
  comm₀₁ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rfl
  comm₁₀ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rfl

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic
resolutions $P\to k$ on $R$ and $Q\to k$ on $W$, the termwise inclusion $\iota$ is augmented
over $1_k$.

Source: derived here.
-/
def inclusionComparison : ProjectiveResolution.Hom resolution wideResolution (𝟙 residue) :=
  inclusionData.projectiveResolutionToHom even_exact odd_exact wide_even_exact wide_odd_exact
    quotient double_quotient quotient_exact wideQuotient wideOdd_wideQuotient wideQuotient_exact
    (𝟙 residue) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic
resolutions $Q\to k$ on $W$ and $P\to k$ on $R$, the termwise projection $p$ is augmented over
$1_k$.

Source: derived here.
-/
def projectionComparison : ProjectiveResolution.Hom wideResolution resolution (𝟙 residue) :=
  projectionData.projectiveResolutionToHom wide_even_exact wide_odd_exact even_exact odd_exact
    wideQuotient wideOdd_wideQuotient wideQuotient_exact quotient double_quotient quotient_exact
    (𝟙 residue) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨x, y⟩
      rfl)

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic
resolutions $P\to k$ on $R$ and $Q\to k$ on $W$, termwise inclusion $\iota$ and projection $p$
give a homotopy equivalence $e:P\simeq Q$.

Source: derived here.
-/
def actualComparison : HomotopyEquiv resolution.complex wideResolution.complex :=
  comparisonEquivOfHoms resolution wideResolution inclusionComparison projectionComparison

@[simp] theorem actualComparison_hom : actualComparison.hom = inclusionComparison.hom := rfl
@[simp] theorem actualComparison_inv : actualComparison.inv = projectionComparison.hom := rfl

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. In the degree-zero charts
$P_0\cong R$ and $Q_0\cong W$ of the periodic resolutions, the augmented inclusion is
$x\mapsto(x,0)$.

Source: derived here.
-/
theorem inclusionComparison_zero_chart :
    inclusionComparison.hom.f 0 ≫ wideData.termIsoZero.hom = data.termIsoZero.hom ≫ «include» :=
  inclusionData.complexMap_f_zero

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. In the degree-zero charts
$Q_0\cong W$ and $P_0\cong R$ of the periodic resolutions, the augmented projection is
$(x,y)\mapsto x$.

Source: derived here.
-/
theorem projectionComparison_zero_chart :
    projectionComparison.hom.f 0 ≫ data.termIsoZero.hom = wideData.termIsoZero.hom ≫ project :=
  projectionData.complexMap_f_zero

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. The degree-zero inclusion
$P_0\to Q_0$ of the periodic resolutions is not epimorphic: it misses $(0,1)\in W$.

Source: derived here.
-/
theorem inclusionComparison_zero_not_epi : ¬ Epi (inclusionComparison.hom.f 0) := by
  intro h
  letI := h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (inclusionComparison.hom.f 0)).1 h
    (wideData.termIsoZero.inv ((0, 1) : R × R))
  have hc := ConcreteCategory.congr_hom inclusionComparison_zero_chart x
  simp only [ModuleCat.comp_apply] at hc
  rw [hx] at hc
  have he := ConcreteCategory.congr_hom wideData.termIsoZero.inv_hom_id ((0, 1) : R × R)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at he
  rw [he] at hc
  have hs := congrArg Prod.snd hc
  change (1 : R) = 0 at hs
  exact (by decide : (1 : R) ≠ 0) hs

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the homotopy
equivalence $e:P\simeq Q$ of termwise inclusion and projection, $ee^{-1}$ acts in degree zero by
$(x,y)\mapsto(x,0)$.

Source: derived here.
-/
theorem actualComparison_projection_zero_chart :
    (actualComparison.inv ≫ actualComparison.hom).f 0 ≫ wideData.termIsoZero.hom =
      wideData.termIsoZero.hom ≫ project ≫ «include» := by
  rw [actualComparison_inv, actualComparison_hom, HomologicalComplex.comp_f,
    Category.assoc, inclusionComparison_zero_chart, ← Category.assoc,
    projectionComparison_zero_chart, Category.assoc]

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the homotopy
equivalence $e:P\simeq Q$ of inclusion and projection, the chain map $ee^{-1}$ differs from
identity on $Q$ because it kills the extra degree-zero coordinate.

Source: derived here.
-/
theorem actualComparison_inv_hom_ne_id :
    actualComparison.inv ≫ actualComparison.hom ≠ 𝟙 wideResolution.complex := by
  intro h
  have hc := actualComparison_projection_zero_chart
  rw [h, HomologicalComplex.id_f, Category.id_comp] at hc
  have hv := ConcreteCategory.congr_hom hc (wideData.termIsoZero.inv ((0, 1) : R × R))
  simp only [ModuleCat.comp_apply] at hv
  have he := ConcreteCategory.congr_hom wideData.termIsoZero.inv_hom_id ((0, 1) : R × R)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at he
  rw [he] at hv
  have hs := congrArg Prod.snd hv
  change (1 : R) = 0 at hs
  exact (by decide : (1 : R) ≠ 0) hs

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic
resolutions $P,Q\to k$ and their inclusion/projection equivalence $e$, the nonidentity
projection $ee^{-1}$ is chain-homotopic to $1_Q$.

Source: derived here.
-/
def actualProjectionHomotopy :
    Homotopy (actualComparison.inv ≫ actualComparison.hom) (𝟙 wideResolution.complex) :=
  actualComparison.homotopyInvHomId

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic
resolutions $P,Q\to k$, inclusion $\iota$, projection $p$ and scalar $a\in R$, the chain
transport $V_a=\iota(a1_P)p$ is augmented over multiplication by $\overline a$ on $k$.

Source: derived here.
-/
def transportedScalarHom (a : R) : ProjectiveResolution.Hom wideResolution wideResolution
    (coefficient (reduction a)) :=
  (projectionComparison.comp ((generatedHom a).comp inclusionComparison)).cast
    (by simp only [Category.id_comp, Category.comp_id])

@[simp] theorem transportedScalarHom_hom (a : R) :
    (transportedScalarHom a).hom =
      actualComparison.inv ≫ (generatedHom a).hom ≫ actualComparison.hom := rfl

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic
resolutions $P,Q\to k$, the transported scalar map $V_a=\iota(a1_P)p$ is chain-homotopic to
componentwise scalar multiplication by $a$ on $Q$. The comparison maps are $\iota(x)=(x,0)$ and
$p(x,y)=x$ in every term.

Source: derived here.
-/
def transportedScalarHomotopy (a : R) :
    Homotopy (transportedScalarHom a).hom (originalEndHom wideResolution (scalarTransformation a)).hom := by
  simpa only [transportedScalarHom_hom, actualComparison_hom, actualComparison_inv,
    generatedHom_hom] using comparisonNaturalEndBothConjugateHomotopy resolution wideResolution
      inclusionComparison projectionComparison (scalarTransformation a)

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic
resolutions $P,Q\to k$, transport $V_a=\iota(a1_P)p$ has the same source action on
$\operatorname{Ext}_R^n(k,k)$ as $a1_P$, for every natural $n$. The comparison maps are
$\iota(x)=(x,0)$ and $p(x,y)=x$ in every term.

Source: derived here.
-/
theorem transportedScalar_chainExtAction (a : R) (n : ℕ) (α : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution (transportedScalarHom a).hom residue n α =
      chainExtAction resolution resolution (generatedHom a).hom residue n α := by
  rw [chainExtAction_of_hom, generatedHom_chainExtAction]

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic resolution
$Q\to k$ on $W$, the transported scalar-two map $V_2=\iota(2\,1_P)p$ acts by zero on every
$\operatorname{Ext}_R^n(k,k)$. The comparison maps are $\iota(x)=(x,0)$ and $p(x,y)=x$ in every
term.

Source: derived here.
-/
theorem transportedScalar_two (n : ℕ) (α : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution (transportedScalarHom 2).hom residue n α = 0 := by
  rw [transportedScalar_chainExtAction, generatedHom_two_chainExtAction]

/-- Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $W=R^2$. For the periodic resolution
$Q\to k$ on $W$, the transported scalar-three map $V_3=\iota(3\,1_P)p$ acts by identity on every
$\operatorname{Ext}_R^n(k,k)$. The comparison maps are $\iota(x)=(x,0)$ and $p(x,y)=x$ in every
term.

Source: derived here.
-/
theorem transportedScalar_three (n : ℕ) (α : Ext.{0} residue residue n) :
    chainExtAction wideResolution wideResolution (transportedScalarHom 3).hom residue n α = α := by
  rw [transportedScalar_chainExtAction, generatedHom_three_chainExtAction]

example : ¬ Epi (inclusionComparison.hom.f 0) := inclusionComparison_zero_not_epi
example : actualComparison.inv ≫ actualComparison.hom ≠ 𝟙 _ := actualComparison_inv_hom_ne_id
example : Nonempty (Homotopy (actualComparison.inv ≫ actualComparison.hom) (𝟙 _)) :=
  ⟨actualProjectionHomotopy⟩
example (n : ℕ) : positiveClass n 1 ≠ 0 := positiveClass_one_ne_zero n
example (n : ℕ) : chainExtAction wideResolution wideResolution (transportedScalarHom 2).hom
    residue (n + 1) (positiveClass n 1) = 0 := transportedScalar_two _ _
example (n : ℕ) : chainExtAction wideResolution wideResolution (transportedScalarHom 3).hom
    residue (n + 1) (positiveClass n 1) = positiveClass n 1 := transportedScalar_three _ _

end MathlibExtTest.ZModFourRankTwoResolutionComparison
