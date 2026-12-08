/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.OnlineClassification
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Winnow (WINNOW1) for monotone disjunctions (wanted definition)

Instances are `x ∈ {0, 1}ⁿ` (`Fin n → Bool`) and targets are monotone
disjunctions `x ↦ ⋁_{i ∈ R} xᵢ` (`monotoneDisjunction R`). WINNOW1 with
promotion factor `α > 1` and threshold `θ > 0` keeps nonnegative weights, all
initially `1` (`System.init`, `System.nonneg`); predicts `1` when the active
weight sum (`activeSum`) exceeds `θ`, `0` when it is below `θ`, and a fixed
tie bit at equality (`System.predict_eq`); and updates weights only on
mistakes and only on active variables, promoting after a false negative and
eliminating after a false positive (`System.update`). The learner
`System.predict` matches the online classification protocol, so its mistakes
are counted by `OnlineClassification.mistakes`.

Source: Nick Littlestone, *Learning quickly when irrelevant attributes
abound: a new linear-threshold algorithm*, Machine Learning 2(4) (1988).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Winnow1

/-- **Monotone disjunction.** The target concept for a set `R` of relevant
variables (`Fin n` for `{1, …, n}`): `x ↦ ⋁_{i ∈ R} xᵢ`, true exactly when
some relevant variable is active in `x`. -/
def monotoneDisjunction {n : ℕ} (R : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∃ i ∈ R, x i = true)

/-- **Active weight sum.** The total weight of the active variables of `x`:
`∑_{i : xᵢ = 1} wᵢ`. -/
def activeSum {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => x i = true), w i

/-- **WINNOW1 system.**
For a dimension `n`, real parameters `α` and `θ`, and a Boolean `tie`, the system assigns real
coordinate weights after each history of labelled Boolean vectors of length `n` and predicts a
Boolean label for the next vector. The weights start at 1 and are nonnegative after every history.
The prediction is true when the active weight sum exceeds θ, false when it is below θ, and tie when
it equals θ. A correct prediction leaves every weight unchanged. After a false negative, multiply
each active weight by α; after a false positive, set each active weight to 0. Inactive weights do
not change. -/
structure System (n : ℕ) (α θ : ℝ) (tie : Bool) where
  weights : List ((Fin n → Bool) × Bool) → Fin n → ℝ
  predict : List ((Fin n → Bool) × Bool) → (Fin n → Bool) → Bool
  init : weights [] = fun _ => 1
  nonneg : ∀ S i, 0 ≤ weights S i
  predict_eq : ∀ S x,
    predict S x =
      if θ < activeSum (weights S) x then true
      else if activeSum (weights S) x < θ then false
      else tie
  update : ∀ S x b,
    weights (S ++ [(x, b)]) =
      if predict S x = b then weights S
      else if b = true then
        fun i => if x i = true then α * weights S i else weights S i
      else
        fun i => if x i = true then 0 else weights S i

/-- **Winnow (WINNOW1) for monotone disjunctions.** Instances are
`x ∈ {0, 1}ⁿ` and targets are monotone disjunctions
`x ↦ ⋁_{i ∈ R} xᵢ` (`monotoneDisjunction R`). WINNOW1 with promotion factor
`α > 1` and threshold `θ > 0` keeps weights `wᵢ ≥ 0`, all initially `1`;
predicts `1` when the active weight sum exceeds `θ`, `0` when it is below
`θ`, and the fixed bit `tie` at equality; and, only on mistakes and only on
active variables, promotes (multiplies by `α`) after a false negative and
eliminates (sets to `0`) after a false positive.

Source: Nick Littlestone, *Learning quickly when irrelevant attributes
abound: a new linear-threshold algorithm*, Machine Learning 2(4) (1988). -/
def_wanted winnow1 {n : ℕ} (α θ : ℝ) (tie : Bool) (hα : 1 < α) (hθ : 0 < θ) :
    System n α θ tie

end Cslib.MachineLearning.Winnow1
