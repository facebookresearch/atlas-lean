/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixHeadReader
public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalBPrefixMilnor
public import MathlibExtTest.Algebra.Homology.NegativeCyclic.ColumnConnectingIntegerAndModSix
meta import Mathlib.Tactic.NormNum

/-!
# A genuine original coefficient class in the prefix homology limit

For the original two-term mixed complex over $\mathbb Z/6$, the leading
completed class of three is nonzero. Its images in all original finite
prefixes form an actual inverse-limit class, detected by the initial
cohomology reader of prefix one. Scalar two kills this nonzero limit
class, so the original scalar-two coefficient endomorphism has no
retraction. The native B connecting class supplies the same original
completed class.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open CochainComplex.NegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open NegativeCyclicIntegerAndModSix NegativeCyclicColumnConnectingIntegerAndModSix

namespace OriginalBLimitZModSixControls

local notation "k" => ZMod 6
local notation "G" => coefficientMixed k
local notation "N" => negativeCyclicComplex G 0
local notation "T" => negativePrefixFunctor G.weight G.epsilon 0 G.closed G.square
local notation "c" => negativePrefixCone G.weight G.epsilon 0 G.closed G.square
local notation "H" => HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0

local instance originalPrefixHomologyLimit : HasLimit (T ⋙ H) :=
  hasLimit_of_sequential_product_and_kernel (T ⋙ H)

/-- **Actual original completed-to-prefix homology limit map.**

For the original two-term mixed complex over $\mathbb Z/6$, the original
prefix maps $p_N:N_0\to P_N$ induce an actual cone on $H^0(P_N)$.
Its limit lift is $g:H^0(N_0)\to\lim_NH^0(P_N)$, with the same original maps.

Source: derived here. -/
def originalPrefixHomologyMap : N.homology 0 ⟶ limit (T ⋙ H) :=
  limit.lift (T ⋙ H) (H.mapCone c)

/-- **Actual original finite-prefix projection of the limit map.**

For the original map $g:H^0(N_0)\to\lim_NH^0(P_N)$, every coordinate
satisfies $\operatorname{ev}_Ng=H^0(p_N)$.
No homology-limit isomorphism is assumed.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalPrefixHomologyMap_π (n : ℕ) :
    originalPrefixHomologyMap ≫ limit.π (T ⋙ H) (op n) =
      HomologicalComplex.homologyMap (c.π.app (op n)) 0 :=
  limit.lift_π _ _ _

/-- **Actual original leading coefficient class in the prefix limit.**

For the original two-term mixed complex over $\mathbb Z/6$, let
$\lambda_x\in H^0(N_0)$ be the original leading class.
Its actual prefix-limit class is $\Lambda_x=g(\lambda_x)$.

Source: derived here. -/
def originalPrefixLimitClass (x : k) : limit (T ⋙ H) :=
  originalPrefixHomologyMap (leadingClass k x)

/-- **Original nonempty-prefix detector of a limit class.**

For $0<N$, the actual finite-prefix head reader $h_N:P_N\to Q$ satisfies
$H^0(h_N)\operatorname{ev}_N(\Lambda_x)=q_x$, where $q_x$ is the original
degree-zero coefficient class in $H^0(Q)$.

Source: derived here. -/
theorem originalPrefixLimitClass_head (n : ℕ) (hn : 0 < n) (x : k) :
    HomologicalComplex.homologyMap
        (negativePrefixHeadReader G.weight G.epsilon 0 G.closed G.square n hn) 0
      (limit.π (T ⋙ H) (op n) (originalPrefixLimitClass x)) =
        coefficientClass k x := by
  have h := congrArg (fun f => f (leadingClass k x))
    (negativePrefixHeadReader_homology G.weight G.epsilon 0 G.closed G.square n hn 0)
  change HomologicalComplex.homologyMap
      (negativePrefixHeadReader G.weight G.epsilon 0 G.closed G.square n hn) 0
      (HomologicalComplex.homologyMap (c.π.app (op n)) 0 (leadingClass k x)) = _ at h
  have hp := congrArg (fun f => f (leadingClass k x)) (originalPrefixHomologyMap_π n)
  change limit.π (T ⋙ H) (op n) (originalPrefixLimitClass x) =
    HomologicalComplex.homologyMap (c.π.app (op n)) 0 (leadingClass k x) at hp
  rw [hp]
  exact h.trans (initialReadout_class k x)

/-- **Nonzero original prefix-limit class of three.**

For the original completed mixed complex over $\mathbb Z/6$,
$\Lambda_3\ne0$ is detected by the actual head reader of prefix one and
the original nonzero degree-zero coefficient class $q_3$.

Source: derived here. -/
theorem originalPrefixLimitClass_three_ne_zero : originalPrefixLimitClass 3 ≠ 0 := by
  intro hzero
  have h := originalPrefixLimitClass_head 1 (by decide) 3
  rw [hzero, map_zero, map_zero] at h
  exact coefficientClass_ne_zero k 3 (by decide) h.symm

/-- **Original prefix-limit class killed by the zero divisor two.**

For the same actual original prefix-limit class over $\mathbb Z/6$,
$2\Lambda_3=\Lambda_{2\cdot3}=\Lambda_0=0$.
The map is the actual native module scalar action on the homology limit.

Source: derived here. -/
theorem originalPrefixLimitClass_three_two_killed :
    (2 : ℤ) • originalPrefixLimitClass 3 = 0 := by
  change (2 : ℤ) • originalPrefixHomologyMap (leadingClass k 3) = 0
  rw [← map_zsmul]
  have hcycle : (2 : ℤ) • leadingCycle k 3 = leadingCycle k ((2 : ℤ) • (3 : k)) := by
    apply N.moduleCat_iCycles_injective
    rw [map_zsmul, HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact (leadingElement_zsmul k 2 3).symm
  have h : (2 : ℤ) • leadingClass k 3 = leadingClass k ((2 : ℤ) • (3 : k)) := by
    change (2 : ℤ) • N.homologyπ 0 (leadingCycle k 3) = _
    rw [← map_zsmul, hcycle]
    rfl
  have hz : (2 : ℤ) • (3 : k) = 0 := by norm_num
  rw [h, hz, leadingClass_zero, map_zero]

/-- **Actual scalar-two coefficient endomorphism of the prefix homology limit.**

For the original inverse-limit module $L=\lim_NH^0(P_N)$ over
$\mathbb Z/6$, the original coefficient endomorphism is $a_2=2\,1_L$.
It acts on the actual original class $\Lambda_3$ by zero.

Source: derived here. -/
def originalPrefixLimitDoubling : limit (T ⋙ H) ⟶ limit (T ⋙ H) :=
  (2 : ℤ) • 𝟙 _

/-- **Nonsplit original coefficient action detected by a genuine limit class.**

For the actual original prefix-homology limit over $\mathbb Z/6$,
$a_2$ has no retraction: $\Lambda_3\ne0$ but $a_2(\Lambda_3)=0$.
This is a concrete nonsplit coefficient endomorphism, not a claim that
the entire native Milnor short exact sequence is nonsplit.

Source: derived here. -/
theorem originalPrefixLimitDoubling_no_retraction :
    ¬ ∃ r : limit (T ⋙ H) ⟶ limit (T ⋙ H), originalPrefixLimitDoubling ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  have h := congrArg (fun f => f (originalPrefixLimitClass 3)) hr
  change r ((2 : ℤ) • originalPrefixLimitClass 3) = originalPrefixLimitClass 3 at h
  rw [originalPrefixLimitClass_three_two_killed, map_zero] at h
  exact originalPrefixLimitClass_three_ne_zero h.symm

/-- **Original B connecting class maps to the same nonzero prefix-limit class.**

For the original upper quotient class $\mu_3$ over $\mathbb Z/6$,
the actual B connecting map satisfies $\delta(\mu_3)=\lambda_3$.
The original completed-to-prefix limit map sends it to $\Lambda_3\ne0$.

Source: derived here. -/
theorem originalB_three_prefixLimit :
    originalPrefixHomologyMap
      (negativeColumnConnecting G.weight 0 G.epsilon G.closed G.square (-1) 0 rfl
        (upperClass k 3)) = originalPrefixLimitClass 3 := by
  rw [connecting_upperClass]
  rfl

end OriginalBLimitZModSixControls
