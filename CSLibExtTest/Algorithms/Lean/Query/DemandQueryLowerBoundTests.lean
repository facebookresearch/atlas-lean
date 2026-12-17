/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Query.DemandQueryLowerBound
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-! # Tests for value and demand queries and the demand-query lower bound -/

namespace Cslib.Query.BundleQuery.Tests

open Cslib Cslib.Query.BundleQuery MathlibExt.GameTheory.MechanismDesign

/-! ### Value and demand queries on a small table -/

/-- Two goods: singletons worth `3`, the pair worth `3`. -/
def v2 : Bundle 2 → ℤ := fun S => if S = ∅ then 0 else 3

def p11 : Fin 2 → ℤ := fun _ => 1

example : (ask ({0} : Bundle 2)).eval (valueOracle v2) = 3 := rfl
example : (ask ({0, 1} : Bundle 2)).eval (valueOracle v2) = 3 := rfl

/-- An adaptive program: the second question depends on the first answer. -/
def adaptive : FreeM (ValueQuery 2 ℤ) ℤ := do
  let a ← ask {0}
  if 3 ≤ a then ask {0, 1} else ask {1}

example : queries v2 adaptive = [{0}, {0, 1}] := by decide
example : queries (fun _ => 0) adaptive = [{0}, {1}] := by decide
example : adaptive.countQueries (valueOracle v2) = 2 := by decide

/-- Demand at unit prices ties between the two singletons: certify membership in the argmax. -/
example : demandSet v2 p11 = {{0}, {1}} := by decide
example : IsDemand v2 p11 {0} ∧ IsDemand v2 p11 {1} ∧ ¬ IsDemand v2 p11 {0, 1} := by decide

example : (exhaustive p11).eval (valueOracle v2) ∈ demandSet v2 p11 :=
  mem_demandSet.mpr (isDemand_exhaustive v2 p11)

/-- Every demand oracle answers inside the argmax, whatever its tie policy. -/
example (o : {ι : Type} → DemandQuery 2 ℤ ι → ι) (ho : IsDemandOracle v2 o) :
    o (.demand p11) = {0} ∨ o (.demand p11) = {1} := by
  have := ho.mem_demandSet p11
  rw [show demandSet v2 p11 = {{0}, {1}} by decide] at this
  simpa using this

example : (exhaustive p11).countQueries (valueOracle v2) = 4 := countQueries_exhaustive v2 p11

/-- A succinct single-minded type `({0, 1}, 5)` answers the demand query directly. -/
example : singleMindedDemand ({0, 1} : Bundle 2) 5 (fun _ => 1) = {0, 1} := by
  simp [singleMindedDemand]; norm_num
example : singleMindedDemand ({0, 1} : Bundle 2) 5 (fun _ => 3) = ∅ := by
  simp [singleMindedDemand]; norm_num
example : IsDemand (SingleMinded.value ({0, 1} : Bundle 2) 5) (fun _ => 3)
    (singleMindedDemand {0, 1} 5 fun _ => 3) :=
  isDemand_singleMindedDemand (by decide) 5 fun _ => by norm_num

/-! ### Simulating a demand query by value queries: four goods, six candidate pairs -/

example : demandSet (baseVal (m := 2 * 2) (V := ℤ)) twoPrices = Finset.univ := by decide
example : demandSet (hiddenVal (V := ℤ) ({2, 3} : Bundle (2 * 2))) twoPrices = {{2, 3}} := by
  decide
example : (Finset.univ.powersetCard 2 : Finset (Bundle (2 * 2))).card = 6 := by decide

/-- A five-query algorithm: ask five of the six pairs, return the one showing the bump, else
`{0, 1}`. -/
def fivePairs : List (Bundle (2 * 2)) := [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}]

def guess : FreeM (ValueQuery (2 * 2) ℤ) (Bundle (2 * 2)) := do
  let vals ← fivePairs.mapM fun S => (S, ·) <$> ask S
  pure (((vals.find? fun a => a.2 = 5).map Prod.fst).getD {0, 1})

example : (queries baseVal guess).toFinset.card = 5 := by decide

/-- It finds every hidden pair it asks about. -/
example : ∀ T ∈ fivePairs, guess.eval (valueOracle (hiddenVal T)) = T := by decide

/-- The unasked pair `{2, 3}` agrees with the base on the whole transcript, so the output is the
same, and wrong for the hidden valuation. -/
example : ∀ S ∈ queries baseVal guess, (baseVal S : ℤ) = hiddenVal {2, 3} S := by decide
example : guess.eval (valueOracle (hiddenVal {2, 3})) = guess.eval (valueOracle baseVal) := by
  decide
example : ¬ CorrectOn guess twoPrices := fun h => by
  have := h _ (isNormalizedMonotone_hiddenVal (T := ({2, 3} : Bundle (2 * 2))) (by decide))
  revert this
  decide

/-- The class hypothesis is satisfiable: the exhaustive algorithm is correct, and meets the
bound. -/
theorem correctOn_exhaustive : CorrectOn (exhaustive (m := 2 * 2) (V := ℤ) twoPrices) twoPrices :=
  fun v _ => isDemand_exhaustive v _

example : 5 ≤ (queries baseVal (exhaustive (m := 2 * 2) (V := ℤ) twoPrices)).toFinset.card :=
  five_le_card_queries_four correctOn_exhaustive

example : (queries baseVal (exhaustive (m := 2 * 2) (V := ℤ) twoPrices)).toFinset.card = 16 := by
  decide

example : 2 ^ (2 * 2) - 2 ≤
    (queries baseVal (exhaustive (m := 2 * 2) (V := ℤ) twoPrices)).toFinset.card :=
  two_pow_sub_two_le_card_queries correctOn_exhaustive

/-- The same bound holds over the rationals. -/
example (A : FreeM (ValueQuery (2 * 3) ℚ) (Bundle (2 * 3))) (hA : CorrectOn A twoPrices) :
    19 ≤ (queries baseVal A).toFinset.card := by
  have := choose_sub_one_le_card_queries (k := 3) (by norm_num) hA
  simpa [Nat.choose] using this

/-- The exported exponential form at `k = 3`. -/
example (A : FreeM (ValueQuery (2 * 3) ℚ) (Bundle (2 * 3))) (hA : CorrectOn A twoPrices) :
    7 ≤ (queries baseVal A).toFinset.card := by
  simpa using two_pow_sub_one_le_card_queries (k := 3) (by norm_num) hA

/-! ### Boundaries of the construction -/

/-- A subsidized extra good breaks the succinct demand rule: adding it raises utility from
`1` to `2`, although the rule returns the request alone. -/
example : let T : Bundle 2 := {0}
    let p : Fin 2 → ℝ := fun i => if i = 0 then 0 else -1
    singleMindedDemand T 1 p = T ∧ utility (SingleMinded.value T 1) p T = 1 ∧
      utility (SingleMinded.value T 1) p {0, 1} = 2 ∧ ¬ IsDemand (SingleMinded.value T 1) p T := by
  dsimp only
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h := (show ({0} : Bundle 2) ⊆ {0, 1} by decide)
  have hu : utility (SingleMinded.value ({0} : Bundle 2) 1)
      (fun i => if i = 0 then 0 else -1) {0, 1} = 2 := by
    norm_num [utility, SingleMinded.value_of_subset h, h01, Ne.symm h01]
  have ht : utility (SingleMinded.value ({0} : Bundle 2) 1)
      (fun i => if i = 0 then 0 else -1) {0} = 1 := by
    norm_num [utility, SingleMinded.value_of_subset le_rfl]
  refine ⟨by norm_num [singleMindedDemand], ht, hu, fun hd => ?_⟩
  have hle := hd {0, 1}
  rw [hu, ht] at hle
  norm_num at hle

/-- At zero prices on two goods, only the full bundle is demanded even if a singleton is hidden.
The base tie and the unique hidden demand both used the all-2 price vector. -/
example : demandSet (baseVal (m := 2) (V := ℤ)) (fun _ => 0) = {{0, 1}} ∧
    demandSet (hiddenVal (V := ℤ) ({0} : Bundle 2)) (fun _ => 0) = {{0, 1}} := by decide

/-- An algorithm can be correct at zero prices without any queries: by monotonicity, the full
bundle maximizes utility for every valuation in the class. -/
example : let A : FreeM (ValueQuery 2 ℤ) (Bundle 2) := pure Finset.univ
    CorrectOn A (fun _ => 0) ∧ queries baseVal A = [] := by
  constructor
  · intro v hv T
    change utility v (fun _ => 0) T ≤ utility v (fun _ => 0) Finset.univ
    simpa [utility] using hv.2 (Finset.subset_univ T)
  · rfl

/-- Without class-wide correctness, the all-2 lower bound fails: returning `∅` asks nothing
and is wrong on the valuation hiding `{0}`. -/
example : let A : FreeM (ValueQuery 2 ℤ) (Bundle 2) := pure ∅
    queries baseVal A = [] ∧ ¬ CorrectOn A twoPrices := by
  refine ⟨rfl, fun h => ?_⟩
  have hd := h _ (isNormalizedMonotone_hiddenVal (T := ({0} : Bundle 2)) (by decide))
  revert hd
  decide

/-- The hidden bundle must be nonempty: a bump at `∅` breaks normalization. -/
example : ¬ IsNormalizedMonotone (hiddenVal (V := ℤ) (∅ : Bundle 2)) := fun h => by
  have := h.1
  simp [hiddenVal] at this

/-- A bump of `3` instead of `1` breaks monotonicity: `{0}` would be worth more than `{0, 1}`. -/
example : ¬ Monotone (fun S : Bundle 2 => 2 * (S.card : ℤ) + if S = {0} then 3 else 0) :=
  fun h => absurd (h (show ({0} : Bundle 2) ≤ {0, 1} by decide)) (by decide)

end Cslib.Query.BundleQuery.Tests
