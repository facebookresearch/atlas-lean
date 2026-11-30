/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.BinaryIndependence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the binary independence model
-/

set_option autoImplicit false

open Cslib.InformationRetrieval

namespace CSLibExtTest.InformationRetrieval.BinaryIndependence

/-- For every model, the retrieval status value for the query `{0}` reads only the query
term: two documents that differ only on the nonquery term `1` have equal values. This holds
by the definition of `rsv`, with no neutrality hypothesis. -/
example (M : BinaryIndependenceModel (Fin 2)) :
    M.rsv {0} ![true, true] = M.rsv {0} ![true, false] := by
  have hx : ({0} : Finset (Fin 2)).filter
      (fun t => (![true, true] : Fin 2 → Bool) t = true) = {0} := by
    decide
  have hy : ({0} : Finset (Fin 2)).filter
      (fun t => (![true, false] : Fin 2 → Bool) t = true) = {0} := by
    decide
  unfold BinaryIndependenceModel.rsv
  rw [hx, hy]

/-- A two-term model with an informative query term `0` and a neutral nonquery term `1`
(`p 1 = u 1 = 1 / 2`), with prior `1 / 2`. -/
noncomputable def bimTwo : BinaryIndependenceModel (Fin 2) where
  p := ![3 / 4, 1 / 2]
  u := ![1 / 4, 1 / 2]
  prior := 1 / 2

theorem bimTwo_hp : ∀ t, 0 < bimTwo.p t ∧ bimTwo.p t < 1 := by
  intro t
  fin_cases t <;> norm_num [bimTwo]

theorem bimTwo_hu : ∀ t, 0 < bimTwo.u t ∧ bimTwo.u t < 1 := by
  intro t
  fin_cases t <;> norm_num [bimTwo]

theorem bimTwo_hQ : ∀ t ∉ ({0} : Finset (Fin 2)), bimTwo.p t = bimTwo.u t := by
  intro t ht
  fin_cases t
  · simp at ht
  · simp [bimTwo]

/-- Documents that agree on the query term have the same posterior, `3 / 4`, whatever the
neutral term; a document without the query term has posterior `1 / 4`. -/
example : bimTwo.posterior ![true, true] = 3 / 4 ∧ bimTwo.posterior ![true, false] = 3 / 4 ∧
    bimTwo.posterior ![false, false] = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [BinaryIndependenceModel.posterior, BinaryIndependenceModel.relLik,
      BinaryIndependenceModel.nonrelLik, bimTwo, Fin.prod_univ_two]

/-- The posterior tie, in both directions, through the rank equivalence with the retrieval
status value. -/
example : RankedAtLeast bimTwo.posterior ![true, true] ![true, false] ∧
    RankedAtLeast bimTwo.posterior ![true, false] ![true, true] := by
  rw [BinaryIndependenceModel.rankedAtLeast_posterior_eq bimTwo {0} bimTwo_hp bimTwo_hu
    (by norm_num [bimTwo]) bimTwo_hQ]
  have hx : ({0} : Finset (Fin 2)).filter
      (fun t => (![true, true] : Fin 2 → Bool) t = true) = {0} := by
    decide
  have hy : ({0} : Finset (Fin 2)).filter
      (fun t => (![true, false] : Fin 2 → Bool) t = true) = {0} := by
    decide
  simp only [RankedAtLeast, BinaryIndependenceModel.rsv, hx, hy]
  exact ⟨le_rfl, le_rfl⟩

/-- A one-term model with `p = 1`, `u = 0` and prior `1 / 2`. -/
noncomputable def bimEdge : BinaryIndependenceModel (Fin 1) where
  p := fun _ => 1
  u := fun _ => 0
  prior := 1 / 2

/-- Zero nonrelevant mass: the document containing the term has posterior `1`, while the
total `odds` formula returns `0` instead of infinite odds. -/
example : bimEdge.odds ![true] = 0 ∧ bimEdge.posterior ![true] = 1 := by
  constructor <;>
    norm_num [BinaryIndependenceModel.odds, BinaryIndependenceModel.posterior,
      BinaryIndependenceModel.relLik, BinaryIndependenceModel.nonrelLik, bimEdge]

/-- At exactly half the corpus the half-smoothed weight is zero. -/
example : rsj 2 1 = 0 :=
  (rsj_eq_zero_iff (N := 2) (n := 1) (by norm_num)).mpr (by norm_num)

/-- Above half the corpus the half-smoothed weight is negative. -/
example : rsj 3 2 < 0 :=
  (rsj_neg_iff (N := 3) (n := 2) (by norm_num)).mpr (by norm_num)

/-- A term more likely under nonrelevance has a negative log-odds coefficient. -/
example : bimWeight (1 / 2) (3 / 4) < 0 := by
  have harg : (1 / 2 : ℝ) * (1 - 3 / 4) / ((3 / 4) * (1 - 1 / 2)) = 1 / 3 := by
    norm_num
  have hpos : (0 : ℝ) < 1 / 3 := by norm_num
  unfold bimWeight
  rw [harg, Real.log_neg_iff hpos]
  norm_num

end CSLibExtTest.InformationRetrieval.BinaryIndependence
