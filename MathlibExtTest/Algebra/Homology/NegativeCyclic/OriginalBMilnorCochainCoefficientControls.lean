/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalBMilnorShiftReaders
public import MathlibExtTest.Algebra.Homology.NegativeCyclic.OriginalBLimitZModSixControls

/-!
# Original B classes and nonsplit cochain-induced prefix-limit coefficients

For a commutative ring $k$, use the original constant-weight two-term mixed complex
$Q^0=Q^1=k$, with zero internal differential and identity mixed map $Q^1\to Q^0$.
The original B class of an upper element $x$ maps through the native original-point Milnor
right map to a class detected by $x$ in every nonempty original prefix. Over $\mathbb Z$,
the input one therefore has the positive original connecting readout.

Over $\mathbb Z/6$, the original class of three is nonzero and is killed by scalar two.
The coefficient map is induced from the actual cochain tower map $2\,1$, followed by
homology and the native limit map. It consequently has no retraction. This concerns that
specific coefficient map, without asserting that the whole Milnor short exact sequence splits
or fails to split.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open CochainComplex.NegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open NegativeCyclicIntegerAndModSix NegativeCyclicColumnConnectingIntegerAndModSix

universe u

namespace OriginalBMilnorCochainCoefficientControls

section Ring

variable (k : Type u) [CommRing k]

local notation "G" => coefficientMixed k
local notation "T" => negativePrefixFunctor G.weight G.epsilon 1 G.closed G.square
local notation "c" => negativePrefixCone G.weight G.epsilon 1 G.closed G.square
local notation "lc" => negativePrefixConeIsLimit G.weight G.epsilon 1 G.closed G.square
local notation "s" => negativePrefixDegreeSection G.weight G.epsilon 1 G.closed G.square
local notation "sh" => negativePrefixDegreeSection_comp G.weight G.epsilon 1 G.closed G.square
local notation "H" => HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0

local instance originalBCoefficientPrefixLimit : HasLimit T :=
  negativePrefixHasLimit G.weight G.epsilon 1 G.closed G.square

local instance originalBCoefficientHomologyLimit : HasLimit (T ⋙ H) :=
  hasLimit_of_sequential_product_and_kernel (T ⋙ H)

local notation "g" => (HomologicalComplex.sequentialCochainMilnorOriginal T s sh c lc 0).g

/-- **Actual original B class in the native prefix-homology limit.**

For the original two-term mixed complex over $k$, let $\mu_x$ be the upper quotient class.
The actual class is $\Lambda_x=g\delta(\mu_x)$ in the native limit of $H^0(P_N)$ for the
original B-target prefixes. All connecting and Milnor maps are the original maps.

Source: derived here. -/
def originalBMilnorClass (x : k) : limit (T ⋙ H) :=
  g (negativeColumnConnecting G.weight 0 G.epsilon G.closed G.square (-1) 0 rfl
    (upperClass k x))

/-- **Actual finite-prefix projection of the original B/Milnor class.**

For the actual class $\Lambda_x$, its $N$-th projection is $H^0(p_N)(\lambda_x)$, where
$\lambda_x$ is the original completed leading class. The formula uses the positive original
connecting equation $\delta(\mu_x)=\lambda_x$.

Source: derived here. -/
theorem originalBMilnorClass_π (N : ℕ) (x : k) :
    limit.π (T ⋙ H) (op N) (originalBMilnorClass k x) =
      HomologicalComplex.homologyMap (c.π.app (op N)) 0 (leadingClass k x) := by
  have h := congrArg (fun f => f
    (negativeColumnConnecting G.weight 0 G.epsilon G.closed G.square (-1) 0 rfl
      (upperClass k x)))
    (HomologicalComplex.sequentialCochainMilnorOriginal_g_π T s sh c lc 0 N)
  change limit.π (T ⋙ H) (op N) (originalBMilnorClass k x) = _ at h
  rw [connecting_upperClass] at h
  exact h

/-- **Original nonempty-prefix detector of the native B/Milnor class.**

For $0<N$, the original head reader of the B-target prefix satisfies
$H^0(h_N)\operatorname{ev}_N(\Lambda_x)=q_x$, where $q_x\in H^0(Q)$ is the original
coefficient class. In particular the connecting sign and the actual column are detected.

Source: derived here. -/
theorem originalBMilnorClass_head (N : ℕ) (hN : 0 < N) (x : k) :
    HomologicalComplex.homologyMap
        (negativePrefixHeadReader G.weight G.epsilon 1 G.closed G.square N hN) 0
      (limit.π (T ⋙ H) (op N) (originalBMilnorClass k x)) = coefficientClass k x := by
  rw [originalBMilnorClass_π]
  have h := congrArg (fun f => f (leadingClass k x))
    (negativePrefixHeadReader_homology G.weight G.epsilon 1 G.closed G.square N hN 0)
  change HomologicalComplex.homologyMap
      (negativePrefixHeadReader G.weight G.epsilon 1 G.closed G.square N hN) 0
    (HomologicalComplex.homologyMap (c.π.app (op N)) 0 (leadingClass k x)) = _ at h
  exact h.trans (initialReadout_class k x)

/-- **Actual scalar-two coefficient map of the original cochain prefix tower.**

For the original finite-prefix cochain tower, the coefficient transformation is
$a_2=2\,1_T$. It is a genuine cochain tower map and retains the original bonding morphisms.

Source: derived here. -/
def originalBCoefficientTowerTwo : T ⟶ T := (2 : ℤ) • 𝟙 _

/-- **Homology of the actual cochain coefficient map.**

For the cochain map $a_2=2\,1_T$, its degree-zero homology component at every original
prefix is exactly $2\,1_{H^0(P_N)}$. This follows from native additivity of homology.

Source: derived here. -/
theorem originalBCoefficientTowerTwo_homology_app (N : ℕ) :
    (Functor.whiskerRight (originalBCoefficientTowerTwo k) H).app (op N) =
      (2 : ℤ) • 𝟙 ((T ⋙ H).obj (op N)) := by
  change H.map ((2 : ℤ) • 𝟙 (T.obj (op N))) = _
  rw [Functor.map_zsmul, Functor.map_id]

/-- **Actual native limit map induced by the cochain coefficient transformation.**

For the original prefix tower, homology of $a_2=2\,1_T$ induces the native map
$A_2=\varprojlim H^0(a_2)$ on $\varprojlim_NH^0(P_N)$. No coefficient-limit comparison is
supplied as a premise.

Source: derived here. -/
def originalBCoefficientLimitTwo : limit (T ⋙ H) ⟶ limit (T ⋙ H) :=
  limMap (Functor.whiskerRight (originalBCoefficientTowerTwo k) H)

/-- **Original finite-prefix readout of the cochain-induced limit coefficient.**

For the actual induced coefficient map $A_2$, every projection satisfies
$\operatorname{ev}_NA_2=2\operatorname{ev}_N$. Thus the limit map retains the actual
degree-zero homology maps of the original cochain coefficient transformation.

Source: derived here. -/
@[reassoc]
theorem originalBCoefficientLimitTwo_π (N : ℕ) :
    originalBCoefficientLimitTwo k ≫ limit.π (T ⋙ H) (op N) =
      (2 : ℤ) • limit.π (T ⋙ H) (op N) := by
  rw [originalBCoefficientLimitTwo, limMap_π, originalBCoefficientTowerTwo_homology_app,
    Preadditive.comp_zsmul, Category.comp_id]

/-- **Actual cochain-induced limit coefficient equals native scalar two.**

For the original tower and its native homology limit $L$, the actual induced map is
$A_2=2\,1_L$. The equality is earned from all original finite-prefix projections.

Source: derived here. -/
theorem originalBCoefficientLimitTwo_eq :
    originalBCoefficientLimitTwo k = (2 : ℤ) • 𝟙 (limit (T ⋙ H)) := by
  apply limit.hom_ext
  rintro ⟨N⟩
  rw [originalBCoefficientLimitTwo_π, Preadditive.zsmul_comp, Category.id_comp]

end Ring

/-- **Positive original integer connecting readout in prefix one.**

For the original two-term mixed complex over $\mathbb Z$, the B/Milnor class of one has
head readout $q_1$ in original prefix one. The actual identity mixed leg contributes the
positive coefficient one, rather than an unspecified unit factor.

Source: derived here. -/
theorem originalBMilnor_integer_one_head :
    HomologicalComplex.homologyMap
        (negativePrefixHeadReader (coefficientMixed ℤ).weight (coefficientMixed ℤ).epsilon 1
          (coefficientMixed ℤ).closed (coefficientMixed ℤ).square 1 (by decide)) 0
      (limit.π _ (op 1) (originalBMilnorClass ℤ 1)) = coefficientClass ℤ 1 :=
  originalBMilnorClass_head ℤ 1 (by decide) 1

section ModSix

local notation "k" => ZMod 6
local notation "G" => coefficientMixed k
local notation "T" => negativePrefixFunctor G.weight G.epsilon 1 G.closed G.square
local notation "c" => negativePrefixCone G.weight G.epsilon 1 G.closed G.square
local notation "lc" => negativePrefixConeIsLimit G.weight G.epsilon 1 G.closed G.square
local notation "s" => negativePrefixDegreeSection G.weight G.epsilon 1 G.closed G.square
local notation "sh" => negativePrefixDegreeSection_comp G.weight G.epsilon 1 G.closed G.square
local notation "H" => HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0

local instance originalBModSixPrefixLimit : HasLimit T :=
  negativePrefixHasLimit G.weight G.epsilon 1 G.closed G.square

local instance originalBModSixHomologyLimit : HasLimit (T ⋙ H) :=
  hasLimit_of_sequential_product_and_kernel (T ⋙ H)

/-- **Actual original-point Milnor right map agrees with the original prefix cone lift.**

For the constant-weight mixed complex over $\mathbb Z/6$, all starting weights use the
same literal coefficient complex and mixed map. The native original-point Milnor right map
therefore equals the original prefix-homology cone lift, as witnessed by every original leg.

Source: derived here. -/
theorem originalBNativeMilnorRight_eq_originalPrefixMap :
    (HomologicalComplex.sequentialCochainMilnorOriginal T s sh c lc 0).g =
      OriginalBLimitZModSixControls.originalPrefixHomologyMap := by
  apply limit.hom_ext
  rintro ⟨N⟩
  rw [HomologicalComplex.sequentialCochainMilnorOriginal_g_π,
    OriginalBLimitZModSixControls.originalPrefixHomologyMap_π]

/-- **Actual native B/Milnor class is the original completed coefficient class in the limit.**

For the original constant-weight mixed complex over $\mathbb Z/6$, the actual native class
$\Lambda_x=g\delta(\mu_x)$ is the same original prefix-limit image of the completed leading
class. The equality is earned from the positive connecting formula and original projections.

Source: derived here. -/
theorem originalBMilnorClass_eq_original (x : k) :
    originalBMilnorClass k x = OriginalBLimitZModSixControls.originalPrefixLimitClass x := by
  rw [originalBMilnorClass, connecting_upperClass, originalBNativeMilnorRight_eq_originalPrefixMap]
  rfl

/-- **Nonzero original native B/Milnor class of three.**

For the actual original B map over $\mathbb Z/6$, $\Lambda_3\ne0$ is detected by the
original nonempty-prefix head reader. It is a genuine class in the native homology limit.

Source: derived here. -/
theorem originalBMilnorClass_three_ne_zero : originalBMilnorClass k 3 ≠ 0 := by
  rw [originalBMilnorClass_eq_original]
  exact OriginalBLimitZModSixControls.originalPrefixLimitClass_three_ne_zero

/-- **Actual cochain-induced coefficient two kills the nonzero B/Milnor class.**

For the original coefficient map induced from $2\,1_T$ over $\mathbb Z/6$,
$A_2(\Lambda_3)=2\Lambda_3=0$. The input class and coefficient map are the actual native
Milnor class and cochain-induced limit map.

Source: derived here. -/
theorem originalBCoefficientLimitTwo_three_killed :
    originalBCoefficientLimitTwo k (originalBMilnorClass k 3) = 0 := by
  rw [originalBCoefficientLimitTwo_eq, originalBMilnorClass_eq_original]
  change (2 : ℤ) • OriginalBLimitZModSixControls.originalPrefixLimitClass 3 = 0
  exact OriginalBLimitZModSixControls.originalPrefixLimitClass_three_two_killed

/-- **Nonsplit actual cochain-induced coefficient map on the native limit.**

For the original prefix-homology limit over $\mathbb Z/6$, the cochain-induced map $A_2$
has no retraction. The nonzero actual B/Milnor class $\Lambda_3$ is killed by $A_2$, so a
retraction would send its zero image back to a nonzero class.

Source: derived here. -/
theorem originalBCoefficientLimitTwo_no_retraction :
    ¬ ∃ r : limit (T ⋙ H) ⟶ limit (T ⋙ H), originalBCoefficientLimitTwo k ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  have h := congrArg (fun f => f (originalBMilnorClass k 3)) hr
  change r (originalBCoefficientLimitTwo k (originalBMilnorClass k 3)) =
    originalBMilnorClass k 3 at h
  rw [originalBCoefficientLimitTwo_three_killed, map_zero] at h
  exact originalBMilnorClass_three_ne_zero h.symm

end ModSix

end OriginalBMilnorCochainCoefficientControls
