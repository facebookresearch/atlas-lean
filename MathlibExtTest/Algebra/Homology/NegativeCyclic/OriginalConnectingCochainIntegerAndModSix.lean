/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConnectingHomology
public import MathlibExtTest.Algebra.Homology.NegativeCyclic.ColumnConnectingIntegerAndModSix

/-!
# Nonzero original cochain B controls

For the original constant-weight two-term mixed complex over $\mathbb Z$
or $\mathbb Z/6$, the actual shifted B morphism is nonzero already on
cochains. Its upper degree-one element maps, through the original native
shift chart, to the leading completed negative-cyclic element. The same
element represents the actual nonzero SBI connecting class.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open CochainComplex.NegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open NegativeCyclicIntegerAndModSix NegativeCyclicColumnConnectingIntegerAndModSix

universe u

namespace OriginalConnectingCochainIntegerAndModSix

variable (k : Type u) [CommRing k]

local notation "G" => coefficientMixed k
local notation "S" => negativeColumnSequence G.weight 0 G.epsilon G.closed G.square
local notation "B" => originalConnectingMorphism G.weight 0 G.epsilon G.closed G.square

/-- **Original actual shifted B morphism in the nonzero coefficient model.**

For the original two-term mixed complex over a commutative ring $k$,
let $N_1$ be its completed product and $Q[2]$ the original quotient.
The actual cochain morphism is $B_k:Q[2]\to N_1[1]$, constructed from
the original graded splitting and degree-one connecting cocycle.

Source: derived here. -/
def coefficientBMorphism : S.X₃ ⟶
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)).obj S.X₁ :=
  B

/-- **Original initial-coordinate readout of the graded B component.**

For the original two-term mixed complex over $k$, the quotient element
$x\in Q[2]^{-1}=Q^1$ is lifted into its original mixed input. The graded
component satisfies $B_{-1}(x)=\ell_x\in N_1^0$, the original leading element.

Source: derived here. -/
theorem coefficientBComponent_upper (x : k) :
    originalConnectingComponent G.weight 0 G.epsilon G.closed G.square (-1) x =
      leadingElement k x := by
  change (negativeColumnSequence_degreeSplitting G.weight 0 G.epsilon G.closed G.square 0).r
    (S.X₂.d (-1) 0
      ((negativeColumnSequence_degreeSplitting G.weight 0 G.epsilon G.closed
        G.square (-1)).s x)) = _
  have hhead : (negativeColumnSequence_degreeSplitting G.weight 0 G.epsilon G.closed
      G.square (-1)).s x = mixedInputElement k x := by
    apply (ModuleCat.mono_iff_injective (negativeCyclicTermIso G 0 1).hom).1 inferInstance
    funext i
    cases i with
    | zero =>
        simp [negativeColumnSequence_degreeSplitting, weightedColumnTermSplitting,
          weightedHeadSection, negativeCyclicTermIso, mixedInputElement_term,
          mixedInputCoefficients, weightedHeadCoordinateIso]
    | succ i =>
        simp [negativeColumnSequence_degreeSplitting, weightedColumnTermSplitting,
          weightedHeadSection, negativeCyclicTermIso, mixedInputElement_term,
          mixedInputCoefficients]
  rw [hhead, NegativeCyclicCompletionAndColumnClasses.shiftedMixedInput_d]
  have h := congrArg (fun f => f (leadingElement k x))
    (weightedColumnShiftMap_retraction G.weight 0 0 2 rfl)
  change (negativeColumnSequence_degreeSplitting G.weight 0 G.epsilon G.closed G.square 0).r
    ((NegativeCyclicCompletionAndColumnClasses.originalColumn k).f 0 (leadingElement k x)) = _ at h
  rw [NegativeCyclicCompletionAndColumnClasses.originalColumn_leading] at h
  exact h

/-- **Actual native-shift readout of the original B cochain morphism.**

For the original two-term mixed complex over $k$, let
$e:N_1[1]^{-1}\cong N_1^0$ be the native shift chart.
The actual cochain morphism satisfies $eB_k^{-1}(x)=\ell_x$.

Source: derived here. -/
theorem coefficientBMorphism_upper (x : k) :
    (S.X₁.shiftFunctorObjXIso 1 (-1) 0 (by omega)).hom
      ((coefficientBMorphism k).f (-1) x) = leadingElement k x := by
  have h := congrArg (fun f => f x)
    (originalConnectingMorphism_component G.weight 0 G.epsilon G.closed G.square (-1))
  simpa only [coefficientBMorphism, coefficientBComponent_upper] using h

/-- **Nonzero actual original shifted B morphism.**

For the original two-term mixed complex over $k$ and $x\ne0$,
the native chart reads $eB_k^{-1}(x)=\ell_x\ne0$.
Thus the actual cochain morphism satisfies $B_k\ne0$.

Source: derived here. -/
theorem coefficientBMorphism_ne_zero (x : k) (hx : x ≠ 0) : coefficientBMorphism k ≠ 0 := by
  intro h0
  have h := congrArg (fun f =>
    (S.X₁.shiftFunctorObjXIso 1 (-1) 0 (by omega)).hom (f.f (-1) x)) h0
  rw [coefficientBMorphism_upper] at h
  have hterm := congrArg (fun y => (negativeCyclicTermIso G 0 0).hom y 0) h
  rw [leadingElement_term, map_zero] at hterm
  apply hx
  simpa [leadingCoefficients] using hterm

/-- **Integral nonzero actual B cochain control.**

For the original mixed complex over $\mathbb Z$, the actual shifted B map
satisfies $B_{\mathbb Z}\ne0$ and its native degree-$-1$ chart sends
the original coefficient $1$ to $\ell_1$, whose class is nonzero.

Source: derived here. -/
theorem integralBMorphismControl : coefficientBMorphism ℤ ≠ 0 :=
  coefficientBMorphism_ne_zero ℤ 1 (by decide)

/-- **Residue-class nonzero actual B cochain control.**

For the original mixed complex over $\mathbb Z/6$, the actual shifted B
map satisfies $B_{\mathbb Z/6}\ne0$, detected by the original upper
coefficient $1$ and its nonzero leading completed class.

Source: derived here. -/
theorem modSixBMorphismControl : coefficientBMorphism (ZMod 6) ≠ 0 :=
  coefficientBMorphism_ne_zero (ZMod 6) 1 (by decide)

end OriginalConnectingCochainIntegerAndModSix
