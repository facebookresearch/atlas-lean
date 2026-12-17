/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NegativeCyclic.ColumnConnectingIntegerAndModSix
public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnOrdinaryNaturality

/-!
# Noninvertible coefficient controls for the original connecting map

The original two-term mixed complex has nonzero connecting values over
$\mathbb Z$ and $\mathbb Z/6$. Its actual scalar-two coefficient maps on
the quotient and completed product commute with the same native
connecting map. The original upper class of three over $\mathbb Z/6$
has a nonzero connecting image, while coefficient doubling kills that
image. Both orders of the original connecting square give zero.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open CochainComplex.NegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open NegativeCyclicIntegerAndModSix NegativeCyclicColumnConnectingIntegerAndModSix

universe u

namespace NegativeCyclicColumnConnectingCoefficientControls

variable (k : Type u) [CommRing k]

local notation "G" => coefficientMixed k
local notation "S" => negativeColumnSequence G.weight 0 G.epsilon G.closed G.square
/-- **Original concrete connecting map of the coefficient model.**

For the original two-term mixed complex over a commutative ring $k$,
let $N_1$ be the actual completed product and $Q[2]$ its shifted quotient.
The map $\delta_k:H^{-1}(Q[2])\to H^0(N_1)$ is the original native
connecting morphism of their earned column short exact sequence.

Source: derived here. -/
def coefficientConnecting : S.X₃.homology (-1) ⟶ S.X₁.homology 0 :=
  negativeColumnConnecting G.weight 0 G.epsilon G.closed G.square (-1) 0 rfl

local notation "δ" => coefficientConnecting k

/-- **Original scalar-two quotient cochain map.**

For the original two-term mixed complex over a commutative ring $k$,
let $Q[2]$ be the actual shifted quotient of its column sequence.
The coefficient map $a_2:Q[2]\to Q[2]$ is the native shift of $2\,1_Q$.

Source: derived here. -/
def quotientDoubling : S.X₃ ⟶ S.X₃ :=
  (CochainComplex.shiftFunctor (ModuleCat.{u} k) (2 : ℤ)).map
    ((2 : ℤ) • 𝟙 (coefficientComplex k))

/-- **Original scalar-two action on the upper quotient class.**

For the original two-term mixed complex over $k$, let
$\mu_x\in H^{-1}(Q[2])$ be its original upper class.
The actual quotient coefficient map satisfies $H^{-1}(a_2)(\mu_x)=\mu_{2x}$.

Source: derived here. -/
theorem quotientDoubling_upperClass (x : k) :
    HomologicalComplex.homologyMap (quotientDoubling k) (-1) (upperClass k x) =
      upperClass k ((2 : ℤ) • x) := by
  have hmap : (quotientDoubling k).f (-1) x = (2 : ℤ) • x := by
    simp [quotientDoubling, CochainComplex.shiftFunctor_map_f,
      HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]
  simpa only [upperClass, upperCycle, hmap] using
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (quotientDoubling k)
      (n := -1) x 0
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 rfl)) (by
        simp [negativeColumnSequence, CochainComplex.shiftFunctor_obj_d, coefficientComplex_d])

/-- **Actual scalar-two connecting square on the original classes.**

For the original two-term mixed complex over $k$, let $a_2$ be quotient
doubling, $m_2:N_1\to N_1$ the original completed doubling map and
$\delta:H^{-1}(Q[2])\to H^0(N_1)$ the native connecting map.
Then $\delta H^{-1}(a_2)(\mu_x)=H^0(m_2)\delta(\mu_x)$.

Source: derived here. -/
theorem connecting_doubling_upperClass (x : k) :
    δ (HomologicalComplex.homologyMap (quotientDoubling k) (-1) (upperClass k x)) =
      HomologicalComplex.homologyMap (doublingMap k) 0 (δ (upperClass k x)) := by
  rw [quotientDoubling_upperClass, connecting_upperClass, connecting_upperClass, doublingMap_class]

/-- **Nonzero integral value in both orders of the connecting coefficient square.**

For the original two-term mixed complex over $\mathbb Z$, the two actual
orders of quotient doubling and connecting send $\mu_1$ to
$\lambda_2\ne0$. The completed doubling map gives the same value.

Source: derived here. -/
theorem integralDoublingConnectingControl :
    coefficientConnecting ℤ
      (HomologicalComplex.homologyMap (quotientDoubling ℤ) (-1) (upperClass ℤ 1)) =
        leadingClass ℤ 2 ∧ leadingClass ℤ 2 ≠ 0 := by
  constructor
  · rw [quotientDoubling_upperClass, connecting_upperClass]
    congr 1
    norm_num
  · exact leadingClass_ne_zero ℤ 2 (by decide)

/-- **Nonzero residue-class value in the connecting coefficient square.**

For the original two-term mixed complex over $\mathbb Z/6$, quotient
doubling followed by the actual connecting map sends $\mu_1$ to
$\lambda_2\ne0$, with the same value in the reverse order.

Source: derived here. -/
theorem modSixDoublingConnectingControl :
    coefficientConnecting (ZMod 6)
      (HomologicalComplex.homologyMap (quotientDoubling (ZMod 6)) (-1)
        (upperClass (ZMod 6) 1)) = leadingClass (ZMod 6) 2 ∧ leadingClass (ZMod 6) 2 ≠ 0 := by
  constructor
  · rw [quotientDoubling_upperClass, connecting_upperClass]
    congr 1
    norm_num
  · exact leadingClass_ne_zero (ZMod 6) 2 (by decide)

/-- **Original nonzero connecting image killed by a noninvertible coefficient map.**

For the original two-term mixed complex over $\mathbb Z/6$,
$\delta(\mu_3)=\lambda_3\ne0$, while both original orders of the scalar-two
connecting square send $\mu_3$ to zero. This detects the actual zero divisor.

Source: derived here. -/
theorem modSixThreeBothOrdersKilled :
    leadingClass (ZMod 6) 3 ≠ 0 ∧
      coefficientConnecting (ZMod 6)
        (HomologicalComplex.homologyMap (quotientDoubling (ZMod 6)) (-1)
          (upperClass (ZMod 6) 3)) = 0 ∧
      HomologicalComplex.homologyMap (doublingMap (ZMod 6)) 0
        (coefficientConnecting (ZMod 6) (upperClass (ZMod 6) 3)) = 0 := by
  refine ⟨leadingClass_ne_zero (ZMod 6) 3 (by decide), ?_, ?_⟩
  · rw [quotientDoubling_upperClass, connecting_upperClass]
    have hz : (2 : ℤ) • (3 : ZMod 6) = 0 := by norm_num
    rw [hz, leadingClass_zero]
  · rw [connecting_upperClass, doublingMap_class]
    have hz : (2 : ℤ) • (3 : ZMod 6) = 0 := by norm_num
    rw [hz, leadingClass_zero]

end NegativeCyclicColumnConnectingCoefficientControls
