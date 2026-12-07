/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.RochetLottery
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
/-! # Check the conditioning law and the cost of repeating a type

The first example uses the actual joint mass table. The second evaluates the two orientations
of a three-type lottery cycle and shows why revisiting a type is not a zero-cost operation.
-/

namespace AtlasTeaching.Auctions.FiniteExpectations

open MathlibExt.GameTheory.MechanismDesign.RochetLottery

private noncomputable def mass (own rival : Bool) : ℝ := if own = rival then 2/5 else 1/10
private noncomputable def win (rival : Bool) : ℝ := if rival then 1/2 else 1

-- The own report is high. An equal high report by the rival splits the item. Normalizing
-- the high row is essential; taking the rival's unconditional marginal gives a different answer.
example : (∑ i : Bool, ∑ j : Bool, mass i j) = 1 ∧
    (∑ j : Bool, mass true j * win j) / (∑ j : Bool, mass true j) = 3/5 ∧
    (∑ j : Bool, (∑ i : Bool, mass i j) * win j) = 3/4 := by
  norm_num [Fintype.sum_bool, mass, win]

private noncomputable def prob (v : Fin 3) : ℝ := ![0,1/2,1] v

-- Types value only the sale alternative. The two coordinates are the probabilities of
-- no sale and sale, so the gross utility below is expected value before subtracting a price.
private noncomputable def gross (v w : Fin 3) : ℝ :=
  dotProduct (![0, (v.val : ℝ)] : Fin 2 → ℝ) ![1 - prob w, prob w]

private lemma gross_eq (v w : Fin 3) : gross v w = (v.val : ℝ) * prob w := by
  simp [gross, dotProduct, Fin.sum_univ_two]

-- All three-types cycles up to rotation (two orientations) and the three unordered pairs.
example : walkGain gross ![(0 : Fin 3),1,2,0] = 3/2 ∧
    walkGain gross ![(0 : Fin 3),2,1,0] = 3/2 ∧
    walkGain gross ![(0 : Fin 3),1,0] = 1/2 ∧
    walkGain gross ![(1 : Fin 3),2,1] = 1/2 ∧
    walkGain gross ![(0 : Fin 3),2,0] = 2 := by
  norm_num [walkGain, Fin.sum_univ_three, Fin.sum_univ_two, gain, gross_eq, prob]

-- Consecutive repetition contributes zero, but returning to a node after leaving it can add
-- a nonzero subcycle. Both examples use the same allocation rule and the same endpoints.
example : walkGain gross ![(0 : Fin 3),0,1,0] = 1/2 ∧
    walkGain gross ![(0 : Fin 3),1,0,1,0] = 1 := by
  norm_num [walkGain, Fin.sum_univ_three, Fin.sum_univ_four, gain, gross_eq, prob]

end AtlasTeaching.Auctions.FiniteExpectations

namespace AtlasTeaching.Auctions.FixedOpponents

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.RochetLottery

variable {ι A : Type*} [DecidableEq ι] [Fintype A] {V : ι → Set (A → ℝ)}

/-- Regard the outcome selected after agent `i` reports `w` as a lottery concentrated on
that outcome. All the other agents keep their reports in `v`. -/
noncomputable def sliceLottery (f : (∀ j, V j) → A) (i : ι) (v : ∀ j, V j) (w : V i) :
    Convexity.StdSimplex ℝ A := Convexity.StdSimplex.single (f (Function.update v i w))

/-- The expected value of this lottery to a true type `x` equals its valuation of the
deterministic outcome, even when its report `w` differs from `x`. -/
theorem sliceUtility_eq (f : (∀ j, V j) → A) (i : ι) (v : ∀ j, V j) (x w : V i) :
    lotteryUtility (sliceLottery f i v) x w = x.val (f (Function.update v i w)) := by
  classical
  change (∑ a, x.val a * (sliceLottery f i v w).weights a) = _
  simp [sliceLottery, Convexity.StdSimplex.single, Finsupp.single_apply, mul_ite]

/-- Applying the one-agent price theorem to *every* fixed-opponents slice is equivalent
to the existence of one payment rule that implements the deterministic social choice rule
in dominant strategies. No finiteness of the agents' valuation domains is assumed. -/
theorem slicePrices_iff_dominantPayments (f : (∀ j, V j) → A) :
    (∀ i (v : ∀ j, V j), ∃ p : V i → ℝ,
      IsImplementedBy (lotteryUtility (sliceLottery f i v)) p) ↔
    ∃ P : (∀ j, V j) → ι → ℝ, IsDominantStrategyIncentiveCompatible
      (Taxation.quasilinearUtility (fun _ r ↦ r.val)) (fun v ↦ (f v, P v)) := by
  rw [← SocialChoiceMonotonicity.isCyclicallyMonotone_iff_exists_dsic]
  simp only [exists_price_iff_isCyclicallyMonotone, IsCyclicallyMonotone, walkGain, gain,
    sliceUtility_eq, SocialChoiceMonotonicity.IsCyclicallyMonotone]

end AtlasTeaching.Auctions.FixedOpponents
