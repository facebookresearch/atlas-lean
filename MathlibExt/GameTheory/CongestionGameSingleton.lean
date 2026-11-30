/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CongestionPoA
public import MathlibExt.GameTheory.NoRegretDynamics
public import MathlibExt.GameTheory.PotentialGame

@[expose] public section

/-! # Singleton congestion games

In a *singleton* congestion game every strategy of a player is a single resource.
`MathlibExt.GameTheory.CongestionPoA` treats these games on their own terms: `n` players each
choose a resource `s i : R`, `loadOf s r` counts the players on `r`, and with affine delays
`a r k + b r` the social cost of `s` is `socialCost a b s`.

This module embeds that model in the congestion games of `MathlibExt.GameTheory.PotentialGame`
(Rosenthal 1973), in which a strategy uses an arbitrary set of resources:
`CongestionGame.singleton d` is the symmetric singleton game in which every player chooses a
resource `r` and uses exactly `{r}`, a resource used by `k` players costing each of them `d r k`.
Its loads and costs are those of the singleton model, its social cost with affine delays is
`CongestionPoA`'s `socialCost`, and the deviation hypothesis of `congestion_poa` says that no
player of the embedded game lowers its cost by switching to its resource in the profile it is
compared with. Results on general congestion games with finitely many players (and, where
the statement needs it, finitely many resources), such as Rosenthal's theorem
(`CongestionGame.isExactPotential_potential`) and, for nonnegative affine coefficients, the
upper bound `5/2` on the price of anarchy of `MathlibExt.GameTheory.AffineCongestionGame`,
therefore apply to singleton games. The bound is not tight for the symmetric singleton games,
whose worst-case price of anarchy of pure Nash equilibria with nonnegative affine delays is
precisely `4/3` (Roughgarden, Example 2.10).

## Main results

* `CongestionGame.singleton`: the singleton congestion game with delays `d`.
* `CongestionGame.load_singleton`, `CongestionGame.cost_singleton`: the load of a resource is the
  number of players on it, and a player pays the delay of its resource at that load.
* `CongestionGame.isPureNash_singleton_iff`: the pure Nash equilibria of a singleton game.
* `CongestionGame.load_singleton_eq_loadOf`, `CongestionGame.socialCost_singleton`,
  `CongestionGame.cost_le_cost_update_singleton_iff`: agreement with `CongestionPoA`.

## References

* R. W. Rosenthal, "A class of games possessing pure-strategy Nash equilibria",
  Int. J. Game Theory 2 (1973), 65–67.
* T. Roughgarden, "Intrinsic robustness of the price of anarchy", J. ACM 62(5) (2015),
  Article 32, Examples 2.5 and 2.10.
-/

namespace MathlibExt.GameTheory.PotentialGame.CongestionGame

open Finset

variable {ι R : Type*}

/-- The singleton congestion game with delays `d`: the strategies of every player are the
resources, the strategy `r` uses exactly `{r}`, and a resource `e` used by `k` players costs each
of them `d e k`. -/
def singleton (d : R → ℕ → ℝ) : CongestionGame ι R (fun _ => R) where
  uses _ r := {r}
  delay := d

@[simp]
theorem uses_singleton (d : R → ℕ → ℝ) (i : ι) (r : R) :
    (singleton (ι := ι) d).uses i r = {r} :=
  rfl

@[simp]
theorem delay_singleton (d : R → ℕ → ℝ) : (singleton (ι := ι) d).delay = d :=
  rfl

variable [Fintype ι] [DecidableEq R]

/-- In a singleton game the load of a resource is the number of players who chose it. -/
theorem load_singleton (d : R → ℕ → ℝ) (s : ι → R) (e : R) :
    (singleton d).load s e = #{i | s i = e} := by
  simp only [load, uses_singleton, Finset.mem_singleton]
  congr 1
  ext i
  simp [eq_comm]

/-- In a singleton game a player pays the delay of its resource at that resource's load. -/
theorem cost_singleton (d : R → ℕ → ℝ) (s : ι → R) (i : ι) :
    (singleton d).cost i s = d (s i) #{j | s j = s i} := by
  simp only [cost, uses_singleton, delay_singleton, Finset.sum_singleton]
  rw [load_singleton]

/-- A profile of a singleton game is a pure Nash equilibrium exactly when no player lowers its
cost by switching to another resource. -/
theorem isPureNash_singleton_iff [DecidableEq ι] (d : R → ℕ → ℝ) (s : ι → R) :
    IsPureNash (singleton d).cost s ↔
      ∀ i r, d (s i) #{j | s j = s i} ≤ d r #{j | Function.update s i r j = r} := by
  unfold IsPureNash
  simp only [cost_singleton, Function.update_self]

variable [Fintype R]

/-- The loads of the singleton game are those of `CongestionPoA`. -/
theorem load_singleton_eq_loadOf {n : ℕ} (d : R → ℕ → ℝ) (s : Fin n → R) (e : R) :
    (singleton d).load s e = MathlibExt.GameTheory.CongestionGame.loadOf s e := by
  rw [load_singleton]
  rfl

/-- With affine delays `a e k + b e`, the social cost of the singleton game is the social cost
`socialCost a b` of `CongestionPoA`. -/
theorem socialCost_singleton {n : ℕ} (a b : R → ℝ) (s : Fin n → R) :
    NoRegretDynamics.socialCost (singleton fun e k => a e * k + b e).cost s =
      MathlibExt.GameTheory.CongestionGame.socialCost a b s := by
  simp only [NoRegretDynamics.socialCost, cost_singleton,
    MathlibExt.GameTheory.CongestionGame.socialCost]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- In the singleton game with affine delays `a e * k + b e`, player `i` does not lower
its cost by switching to `r` exactly when `a (s i) * loadOf s (s i) + b (s i) ≤ a r *
loadOf (Function.update s i r) r + b r`, the deviation hypothesis of `congestion_poa` for `i`
at `r = opt i`. -/
theorem cost_le_cost_update_singleton_iff {n : ℕ} (a b : R → ℝ) (s : Fin n → R)
    (i : Fin n) (r : R) :
    (singleton fun e k => a e * k + b e).cost i s ≤
        (singleton fun e k => a e * k + b e).cost i (Function.update s i r) ↔
      a (s i) * (MathlibExt.GameTheory.CongestionGame.loadOf s (s i) : ℝ) + b (s i) ≤
        a r * (MathlibExt.GameTheory.CongestionGame.loadOf
          (Function.update s i r) r : ℝ) + b r := by
  simp only [cost_singleton, Function.update_self]
  rfl

end MathlibExt.GameTheory.PotentialGame.CongestionGame
