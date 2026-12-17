/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnOrdinarySBI
public import MathlibExtTest.Algebra.Homology.NegativeCyclic.CompletionAndColumnClasses

/-!
# A nonzero original completed-column connecting map

For the original constant-weight mixed complex with $Q^0=Q^1=k$,
$d=0$ and $B:Q^1\to Q^0$ equal to identity, its actual column sequence
has connecting map $H^{-1}(Q[2])\to H^0(N_1)$. The original degree-one
class maps to the nonzero original leading negative-cyclic class.

The proof uses the actual original mixed input, its mixed differential,
and the native connecting-map computation. Over $\mathbb Z$ and
$\mathbb Z/6$, the resulting connecting map is nonzero. The class of
three over $\mathbb Z/6$ gives a second nonzero control.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open CochainComplex.NegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open NegativeCyclicIntegerAndModSix NegativeCyclicCompletionAndColumnClasses

universe u

namespace NegativeCyclicColumnConnectingIntegerAndModSix

variable (k : Type u) [CommRing k]

local notation "G" => coefficientMixed k
local notation "S" => negativeColumnSequence G.weight 0 G.epsilon G.closed G.square
local notation "hS" => negativeColumnSequence_shortExact G.weight 0 G.epsilon G.closed G.square

/-- **Original upper cycle in the shifted quotient complex.**

Let $k$ be a commutative ring and let $Q^0=Q^1=k$, $d=0$, with original
identity mixed map $Q^1\to Q^0$. In the quotient $Q[2]$, the element
$x\in Q^1$ is a degree-$-1$ cycle, denoted $z_x$.

Source: derived here. -/
def upperCycle (x : k) : S.X₃.cycles (-1) :=
  S.X₃.moduleCatCyclesMk (n := -1) x 0
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 rfl)) (by
    simp [negativeColumnSequence, CochainComplex.shiftFunctor_obj_d, coefficientComplex_d])

/-- **Original upper homology class of the shifted quotient.**

For the original two-term mixed complex over a commutative ring $k$,
let $z_x\in Z^{-1}(Q[2])$ be the original cycle represented by $x$.
Its actual class is $\mu_x=[z_x]\in H^{-1}(Q[2])$.

Source: derived here. -/
def upperClass (x : k) : S.X₃.homology (-1) :=
  S.X₃.homologyπ (-1) (upperCycle k x)

/-- **Original quotient readout of the mixed input.**

For the original two-term mixed complex over $k$, let $m_x\in N_0^1$
put $x$ in column zero. Under the actual quotient of the shifted column
sequence, $\pi[2]^{-1}(m_x)=x$ in $Q[2]^{-1}=Q^1$.

Source: derived here. -/
theorem mixedInput_quotient (x : k) :
    (S.g.f (-1)).hom (mixedInputElement k x) = x := by
  change (weightedFirstProjection G.weight 0 1).hom (mixedInputElement k x) = x
  have h := (canonicalNegativeCyclicModel_readout G 0 1 (mixedInputElement k x) 0).symm
  change Pi.π (weightedFamily G.weight 0 1) 0 (mixedInputElement k x) =
    (negativeCyclicTermIso G 0 1).hom (mixedInputElement k x) 0 at h
  rw [mixedInputElement_term] at h
  simpa [weightedFirstProjection, weightedFamily, mixedInputCoefficients] using h

/-- **Actual mixed boundary of the original leading cycle.**

For the original two-term mixed complex over $k$, let $\ell_x\in N_1^0$
be the leading element and $m_x\in N_0[2]^{-1}$ the original mixed input.
The original maps satisfy $u^0(\ell_x)=d^{-1,0}_{N_0[2]}(m_x)$.

Source: derived here. -/
theorem leadingCycle_boundary (x : k) :
    (S.f.f 0).hom ((S.X₁.iCycles 0).hom (leadingCycle k x)) =
      (S.X₂.d (-1) 0).hom (mixedInputElement k x) := by
  change (originalColumn k).f 0 ((S.X₁.iCycles 0).hom (leadingCycle k x)) = _
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [originalColumn_leading, shiftedMixedInput_d]

/-- **Original connecting map on the upper class.**

For the original two-term mixed complex over $k$, let
$\mu_x\in H^{-1}(Q[2])$ be its upper class and
$\lambda_x\in H^0(N_1)$ the original leading class.
The actual native connecting map satisfies $\delta^{-1,0}(\mu_x)=\lambda_x$.

Source: derived here. -/
theorem connecting_upperClass (x : k) :
    negativeColumnConnecting G.weight 0 G.epsilon G.closed G.square (-1) 0 rfl
      (upperClass k x) = leadingClass k x := by
  exact hS.moduleCat_δ_homologyπ (-1) 0 rfl (upperCycle k x) (mixedInputElement k x)
    (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk, mixedInput_quotient])
    (leadingCycle k x) (leadingCycle_boundary k x)

/-- **Nonzero original connecting map detected by a coefficient.**

For the original two-term mixed complex over $k$ and $x\ne0$, the actual
connecting map is nonzero because $\delta^{-1,0}(\mu_x)=\lambda_x\ne0$
in the original completed negative-cyclic complex.

Source: derived here. -/
theorem connecting_ne_zero (x : k) (hx : x ≠ 0) :
    negativeColumnConnecting G.weight 0 G.epsilon G.closed G.square (-1) 0 rfl ≠ 0 := by
  intro h0
  have h := congrArg (fun f => f (upperClass k x)) h0
  rw [connecting_upperClass] at h
  exact leadingClass_ne_zero k x hx h

/-- **Nonzero original upper class of the quotient.**

For $x\ne0$ in the original two-term mixed complex over $k$,
the upper quotient class satisfies $\mu_x\ne0$, since the actual
connecting map sends it to the nonzero original class $\lambda_x$.

Source: derived here. -/
theorem upperClass_ne_zero (x : k) (hx : x ≠ 0) : upperClass k x ≠ 0 := by
  intro h0
  have h := connecting_upperClass k x
  rw [h0, map_zero] at h
  exact leadingClass_ne_zero k x hx h.symm

/-- **Integral nonzero connecting-map control.**

For the original two-term mixed complex over $\mathbb Z$, the actual
connecting map satisfies $\delta^{-1,0}(\mu_1)=\lambda_1\ne0$,
and the original quotient class satisfies $\mu_1\ne0$.

Source: derived here. -/
theorem integralConnectingControl :
    negativeColumnConnecting (coefficientMixed ℤ).weight 0 (coefficientMixed ℤ).epsilon
        (coefficientMixed ℤ).closed (coefficientMixed ℤ).square (-1) 0 rfl
        (upperClass ℤ 1) = leadingClass ℤ 1 ∧
      leadingClass ℤ 1 ≠ 0 ∧ upperClass ℤ 1 ≠ 0 := by
  exact ⟨connecting_upperClass ℤ 1, leadingClass_ne_zero ℤ 1 (by decide),
    upperClass_ne_zero ℤ 1 (by decide)⟩

/-- **Residue-class nonzero connecting-map control.**

For the original two-term mixed complex over $\mathbb Z/6$, the actual
connecting map satisfies $\delta^{-1,0}(\mu_1)=\lambda_1\ne0$,
and the original quotient class satisfies $\mu_1\ne0$.

Source: derived here. -/
theorem modSixConnectingControl :
    negativeColumnConnecting (coefficientMixed (ZMod 6)).weight 0
        (coefficientMixed (ZMod 6)).epsilon (coefficientMixed (ZMod 6)).closed
        (coefficientMixed (ZMod 6)).square (-1) 0 rfl (upperClass (ZMod 6) 1) =
      leadingClass (ZMod 6) 1 ∧ leadingClass (ZMod 6) 1 ≠ 0 ∧ upperClass (ZMod 6) 1 ≠ 0 := by
  exact ⟨connecting_upperClass (ZMod 6) 1, leadingClass_ne_zero (ZMod 6) 1 (by decide),
    upperClass_ne_zero (ZMod 6) 1 (by decide)⟩

/-- **Original nonzero connecting image of the class of three.**

For the original two-term mixed complex over $\mathbb Z/6$, the actual
connecting map has the further nonzero value
$\delta^{-1,0}(\mu_3)=\lambda_3\ne0$.

Source: derived here. -/
theorem modSixThreeConnectingControl :
    negativeColumnConnecting (coefficientMixed (ZMod 6)).weight 0
        (coefficientMixed (ZMod 6)).epsilon (coefficientMixed (ZMod 6)).closed
        (coefficientMixed (ZMod 6)).square (-1) 0 rfl (upperClass (ZMod 6) 3) =
      leadingClass (ZMod 6) 3 ∧ leadingClass (ZMod 6) 3 ≠ 0 := by
  exact ⟨connecting_upperClass (ZMod 6) 3, leadingClass_ne_zero (ZMod 6) 3 (by decide)⟩

end NegativeCyclicColumnConnectingIntegerAndModSix
