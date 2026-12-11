/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP.Revenue
import all MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesisLP

/-!
# Tests for the canonical finite-revenue certificate bridge

Reuse the existing compiler test's accepted price-three certificate; do not recreate its LP.
Additional cases exercise two agents, signed charges, zero-weight profiles and degenerate types.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesisLP.Revenue

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP.Revenue
open MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesisLP
open Matrix

/-- The main compiler's existing certificate produces a revenue-program mechanism attaining
`3/2`, and bounds every real ex-post feasible competitor, not just rational menus. -/
example : ∃ m : FiniteRevenueProgram.Mechanism T1 (Fin 2),
    FiniteRevenueProgram.ExPostFeasible (fun _ θ o => (buyerValue θ o : ℝ))
      (FiniteRevenueProgram.ofMechanism m) ∧
    FiniteRevenueProgram.expectedRevenue (fun _ => (1 / 2 : ℝ)) m = 3 / 2 ∧
    ∀ m' : FiniteRevenueProgram.Mechanism T1 (Fin 2),
      FiniteRevenueProgram.ExPostFeasible (fun _ θ o => (buyerValue θ o : ℝ))
        (FiniteRevenueProgram.ofMechanism m') →
      FiniteRevenueProgram.expectedRevenue (fun _ => (1 / 2 : ℝ)) m' ≤
        FiniteRevenueProgram.expectedRevenue (fun _ => (1 / 2 : ℝ)) m := by
  obtain ⟨m, hm, -, -, hrev, hopt⟩ := exists_optimal_of_checks_zero
    (fun _ θ o => buyerValue θ o) (fun _ => 1 / 2) eR eC
    (xFin priceThreeQ priceThreeT) (yFin yDSIC) accepts_priceThree
  have hd : finRhs requirements (data (fun _ θ o => buyerValue θ o) (fun _ => 1 / 2)) eR ⬝ᵥ
      yFin yDSIC = (3 / 2 : ℚ) := by
    decide +kernel
  rw [hd] at hrev
  norm_num at hrev hopt
  exact ⟨m, hm, hrev, hopt⟩

/-- A nonzero gap still gives a dual bound for every real ex-post feasible mechanism. -/
example (m : FiniteRevenueProgram.Mechanism T1 (Fin 2))
    (hm : FiniteRevenueProgram.ExPostFeasible (fun _ θ o => (buyerValue θ o : ℝ))
      (FiniteRevenueProgram.ofMechanism m)) :
    FiniteRevenueProgram.expectedRevenue (fun _ => (1 / 2 : ℝ)) m ≤ 3 / 2 := by
  have hb := revenue_le_dual_of_checks (fun _ θ o => buyerValue θ o) (fun _ => 1 / 2)
    eR eC (xFin priceOneQ priceOneT) (yFin yDSIC) (1 / 2) accepts_priceOne_gap m hm
  have hd : finRhs requirements (data (fun _ θ o => buyerValue θ o) (fun _ => 1 / 2)) eR ⬝ᵥ
      yFin yDSIC = (3 / 2 : ℚ) := by
    decide +kernel
  rw [hd] at hb
  norm_num at hb
  exact hb

/-- Two agents with one declared type each and a singleton whole-outcome space. -/
private abbrev SingletonTypes (_ : Fin 2) := Unit

private abbrev NullCols := Col SingletonTypes Unit
private abbrev NullRows := Row SingletonTypes Unit

private def nullValues : ∀ i : Fin 2, SingletonTypes i → Unit → ℚ := fun _ _ _ => 0
private def nullWeights : Profile SingletonTypes → ℚ := fun _ => 0
private def nullQ : Profile SingletonTypes → Unit → ℚ := fun _ _ => 1
private def subsidy : Profile SingletonTypes → Fin 2 → ℚ := fun _ i => if i = 0 then -2 else 0

private def nullER : NullRows ≃ Fin (FinEnum.card NullRows) := FinEnum.equiv
private def nullEC : NullCols ≃ Fin (FinEnum.card NullCols) := FinEnum.equiv
private def nullX : Fin (FinEnum.card NullCols) → ℚ := encode nullQ subsidy ∘ nullEC.symm

/-- Zero profile weights do not prevent primal realization of a signed subsidy. The objective
is zero but the reconstructed payments are not; all ex-post constraints are still checked. -/
private theorem null_accepts :
    MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap _ _
      (finMatrix requirements (data nullValues nullWeights) nullER nullEC)
      (finRhs requirements (data nullValues nullWeights) nullER)
      (finObjective (data nullValues nullWeights) nullEC) nullX 0 0 = true := by
  decide +kernel

example : ∃ m : FiniteRevenueProgram.Mechanism SingletonTypes Unit,
    FiniteRevenueProgram.ExPostFeasible (fun _ _ _ => 0) (FiniteRevenueProgram.ofMechanism m) ∧
    (m (fun _ => ())).2 0 = -2 ∧
    FiniteRevenueProgram.expectedRevenue (fun _ => 0) m = 0 := by
  obtain ⟨m, hm, -, ht, -, -⟩ := exists_optimal_of_checks_zero nullValues nullWeights
    nullER nullEC nullX 0 null_accepts
  have hsub : decodeT (realPoint nullEC nullX) (fun _ => ()) 0 = (-2 : ℝ) := by
    norm_num [decodeT, realPoint, nullX, subsidy, encode]
  norm_num [nullValues] at hm
  refine ⟨m, hm, (ht _ _).trans hsub, ?_⟩
  simp [FiniteRevenueProgram.expectedRevenue]

/-- Even with zero objective weights, a positive charge at a null profile fails ex-post IR.
The compiler must not drop that report's constraint merely because it contributes no revenue. -/
example : ¬ IsLPFeasible requirements (data nullValues nullWeights)
    (encode nullQ (fun _ _ => (1 : ℚ))) := by
  decide +kernel

/-- Zero objective weights likewise do not excuse an invalid lottery whose mass is two. -/
example : ¬ IsLPFeasible requirements (data nullValues nullWeights)
    (encode (fun _ _ => (2 : ℚ)) subsidy) := by
  decide +kernel

/-- Transport the arbitrary-weight dual bound to an exactly matching normalized law by
congruence, without adding another compiler or solver theorem. -/
example (pLaw : Convexity.StdSimplex ℝ (Profile T1))
    (hp : ∀ r, pLaw.weights r = ((1 / 2 : ℚ) : ℝ))
    (m : FiniteRevenueProgram.Mechanism T1 (Fin 2))
    (hm : FiniteRevenueProgram.ExPostFeasible (fun _ θ o => (buyerValue θ o : ℝ))
      (FiniteRevenueProgram.ofMechanism m)) :
    FiniteRevenueProgram.expectedRevenue pLaw.weights m ≤ 3 / 2 := by
  have hb := revenue_le_dual_of_checks (fun _ θ o => buyerValue θ o) (fun _ => 1 / 2)
    eR eC (xFin priceOneQ priceOneT) (yFin yDSIC) (1 / 2) accepts_priceOne_gap m hm
  have hweights : (fun _ : Profile T1 => ((1 / 2 : ℚ) : ℝ)) = pLaw.weights :=
    funext fun r => (hp r).symm
  rw [hweights] at hb
  have hd : finRhs requirements (data (fun _ θ o => buyerValue θ o) (fun _ => 1 / 2)) eR ⬝ᵥ
      yFin yDSIC = (3 / 2 : ℚ) := by
    decide +kernel
  rw [hd] at hb
  norm_num at hb
  exact hb

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesisLP.Revenue
