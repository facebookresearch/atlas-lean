/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import MathlibExt.GameTheory.StrategicGame

@[expose] public section

/-!
# Unilateral deviation paths and their path integral

A finite path records its profiles and the unique deviator at each step. Its integral in a
strategic game sums the deviators' signed payoff changes, without requiring improvement.
For a cost game encoded by `G.payoff i s = -c i s` at every player and profile, the
negative of the payoff integral is the cost integral, with each cost change taken as
post-deviation minus pre-deviation.
Closed paths return to the initial profile, and simple closed paths have no repetitions
before the terminal profile. Only the path is finite; the player and strategy types need
not be finite.

## References

* Dov Monderer and Lloyd S. Shapley, "Potential Games", *Games and Economic Behavior*
  14 (1996), 124–143, §2: paths before Lemma 2.3 (p. 128), the path integral (p. 130),
  and closed and simple closed paths before Theorem 2.8 (p. 131).
-/

namespace MathlibExt.GameTheory

variable {ι : Type*} {S : ι → Type*}

/-- **Unilateral deviation step.** The step from `s` to `t` changes player `i`'s strategy
and leaves every other player's strategy unchanged (Monderer–Shapley, §2, p. 128). -/
def IsUnilateralStep (i : ι) (s t : ∀ j, S j) : Prop :=
  t i ≠ s i ∧ ∀ j, j ≠ i → t j = s j

/-- **Unilateral steps as strategy-changing updates.** With decidable equality on players, a step
from `s` to `t` is a unilateral deviation by `i` exactly when `i` changes strategy and updating `s`
at `i` to `t i` yields `t`. -/
theorem isUnilateralStep_iff_ne_and_eq_update [DecidableEq ι] {i : ι} {s t : ∀ j, S j} :
    IsUnilateralStep i s t ↔ t i ≠ s i ∧ t = Function.update s i (t i) := by
  constructor
  · rintro ⟨hne, heq⟩
    refine ⟨hne, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact heq j hj
  · rintro ⟨hne, hupdate⟩
    exact ⟨hne, fun j hj => (congrFun hupdate j).trans (Function.update_of_ne hj _ _)⟩

/-- **Finite unilateral deviation path.** A path of `m` steps on strategy types `S` has
profiles $s^0,\ldots,s^m$ and a player label at each step. The two profiles of each step
must differ at that player and agree elsewhere. For `m = 0` the path has one profile
and no steps (Monderer–Shapley, §2, p. 128, finite case). -/
structure UnilateralPath (S : ι → Type*) (m : ℕ) where
  /-- The `m + 1` profiles along the path, in order. -/
  profile : Fin (m + 1) → ∀ i, S i
  /-- The deviating player at each of the `m` steps. -/
  mover : Fin m → ι
  /-- At step `k` only `mover k` changes strategy, from profile `k.castSucc` to `k.succ`. -/
  step : ∀ k, IsUnilateralStep (mover k) (profile k.castSucc) (profile k.succ)

namespace UnilateralPath

variable {m : ℕ} (γ : UnilateralPath S m)

/-- **Path integral.** In the strategic game `G`, sum the deviator's payoff at the end
of each step minus their payoff at its start. The empty sum is zero for a path of zero
steps (Monderer–Shapley, §2, p. 130, with the payoff vector of `G`). If
`G.payoff i s = -c i s` for all `i` and `s`, then by
`UnilateralPath.neg_pathIntegral_eq_sum_cost_of_payoff_eq_neg_cost` the signed cost sum with the
same end-minus-start convention is `-γ.pathIntegral G`. -/
noncomputable def pathIntegral (G : StrategicGame ι S) : ℝ :=
  ∑ k : Fin m, (G.payoff (γ.mover k) (γ.profile k.succ) -
    G.payoff (γ.mover k) (γ.profile k.castSucc))

/-- **Path-integral formula.** The integral in `G` is the sum of the signed payoff changes
of the movers, indexed by the steps. -/
theorem pathIntegral_eq_sum (G : StrategicGame ι S) :
    γ.pathIntegral G = ∑ k : Fin m, (G.payoff (γ.mover k) (γ.profile k.succ) -
      G.payoff (γ.mover k) (γ.profile k.castSucc)) := rfl

/-- **Cost path integral when payoffs equal negative costs.** If `G.payoff i s = -c i s` for every
player `i` and profile `s`, then the negative of the payoff integral in `G` is the sum of the
movers' cost changes, each taken as the cost after the step minus the cost before it. -/
theorem neg_pathIntegral_eq_sum_cost_of_payoff_eq_neg_cost
    (G : StrategicGame ι S) (c : ι → (∀ i, S i) → ℝ)
    (hpayoff : ∀ i s, G.payoff i s = -c i s) :
    -γ.pathIntegral G = ∑ k : Fin m, (c (γ.mover k) (γ.profile k.succ) -
      c (γ.mover k) (γ.profile k.castSucc)) := by
  rw [γ.pathIntegral_eq_sum G, ← Finset.sum_neg_distrib]
  simp only [hpayoff, neg_sub_neg, neg_sub]

/-- **Closed unilateral path.** The terminal profile equals the initial profile. A
zero-step path is closed (Monderer–Shapley, §2, p. 131). -/
def IsClosed : Prop :=
  γ.profile (Fin.last m) = γ.profile 0

/-- **Endpoint criterion for closed paths.** Closure is equivalent to equality of the
terminal and initial profiles. -/
theorem isClosed_iff : γ.IsClosed ↔ γ.profile (Fin.last m) = γ.profile 0 := Iff.rfl

/-- **Simple closed unilateral path.** The path is closed and the profiles at indices
$0,\ldots,m-1$ are pairwise distinct. Only the terminal index is left out of the
injectivity condition; for `m = 0` this condition is vacuous (Monderer–Shapley, §2, p. 131). -/
def IsSimpleClosed : Prop :=
  γ.IsClosed ∧ Function.Injective (fun k : Fin m => γ.profile k.castSucc)

/-- **Criterion for simple closed paths.** A path is simple closed exactly when it is
closed and the profile map restricted to its first `m` indices is injective. -/
theorem isSimpleClosed_iff :
    γ.IsSimpleClosed ↔ γ.IsClosed ∧ Function.Injective (fun k : Fin m => γ.profile k.castSucc) :=
  Iff.rfl

end UnilateralPath

end MathlibExt.GameTheory
