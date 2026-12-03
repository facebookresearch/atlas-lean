/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import MathlibExt.GameTheory.StrategicGame
public import MathlibExt.GameTheory.UnilateralPath

/-!
# Wanted: unilateral deviation paths, their path integral, and closed paths

A unilateral path in a game is a finite sequence of profiles
`γ = (s^0, s^1, …, s^m)` in which consecutive profiles differ in the strategy
of exactly one player `i_k` (`MathlibExt.GameTheory.UnilateralPath`). Its path
integral is `I(γ) = ∑_{k=1}^m (c_{i_k}(s^k) − c_{i_k}(s^{k−1}))`, where `c_i` is
player `i`'s payoff (`StrategicGame.payoff`). The path is closed when its
terminal profile equals its initial profile (`UnilateralPath.IsClosed`), and
simple closed when it is closed and its first `m` profiles are pairwise
distinct (`UnilateralPath.IsSimpleClosed`). Only the path is finite; no
finiteness is assumed on players or strategies.

## References

* Dov Monderer and Lloyd S. Shapley, "Potential Games", *Games and Economic
  Behavior* 14 (1996), 124--143, §2.
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.GameTheory

/-- **Path integral of a unilateral deviation path, with closed-path criteria.**
Let `G` be a strategic-form game and `γ` a unilateral deviation path of `m`
steps (profiles `γ.profile`, deviating players `γ.mover`, one-player steps
`γ.step`). The path integral of `γ` in `G` is the real number `I` with
`I = ∑_{k=1}^m (c_{i_k}(s^k) − c_{i_k}(s^{k−1}))`, where `i_k = γ.mover k`,
`s^k = γ.profile k.succ`, `s^{k−1} = γ.profile k.castSucc` and
`c_i = G.payoff i`. Moreover `γ` is closed exactly when its terminal profile
equals its initial profile, and simple closed exactly when it is closed and
its first `m` profiles are pairwise distinct. For cost games with
`G.payoff i s = -c i s`, the negated integral is the cost sum by
`UnilateralPath.neg_pathIntegral_eq_sum_cost_of_payoff_eq_neg_cost`. The same
sum is also packaged by `UnilateralPath.pathIntegral G`
(`UnilateralPath.pathIntegral_eq_sum`).

Source: Dov Monderer and Lloyd S. Shapley, "Potential Games", *Games and
Economic Behavior* 14 (1996), 124--143, §2 (path p. 128, integral p. 130,
closed and simple closed paths p. 131). -/
public def_wanted unilateralPathIntegral {ι : Type*} {S : ι → Type*}
    (G : StrategicGame ι S) {m : ℕ} (γ : UnilateralPath S m) :
    { I : ℝ //
      I = ∑ k : Fin m, (G.payoff (γ.mover k) (γ.profile k.succ) -
        G.payoff (γ.mover k) (γ.profile k.castSucc)) ∧
      (γ.IsClosed ↔ γ.profile (Fin.last m) = γ.profile 0) ∧
      (γ.IsSimpleClosed ↔
        γ.IsClosed ∧ Function.Injective (fun k : Fin m => γ.profile k.castSucc)) }

end

end MetaMathlibExt
