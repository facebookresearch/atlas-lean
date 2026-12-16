/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Order.Hom.Bounded
public import Mathlib.Topology.UnitInterval

/-!
# Pure subgame perfection in the continuous ultimatum game

A demand $x$ is the **proposer's** share, not the responder's. A pure response plan specifies
acceptance or rejection at every demand in $[0,1]$. The normalization of both utility functions
at $0$ and $1$ is expressed by bounded order homomorphisms on the unit interval. The result
concerns pure strategies only; it does not need the book's continuity or concavity assumptions.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §5.8, Figure 5.8 and pp. 148–150; utility normalization in §5.7.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ContinuousUltimatum

open scoped unitInterval

/-- **Pure strategies.** The proposer (`false`) chooses a demand in $[0,1]$. The responder
(`true`) chooses a function on the entire interval, with `true` meaning acceptance.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §5.8, p. 148, Figure 5.8. -/
abbrev Strategy : Bool → Type
  | false => I
  | true => I → Bool

/-- **Demand and response plan.** The pure profile in which the proposer demands $x$ and the
responder uses the complete plan $f$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §5.8, p. 148. -/
def profile (x : I) (f : I → Bool) : (i : Bool) → Strategy i
  | false => x
  | true => f

variable (u v : BoundedOrderHom I I)

/-- **Ultimatum payoffs.** Accepting demand $x$ pays the proposer $u(x)$ and the responder
$v(1-x)$; rejecting it pays both zero. Both utilities are nondecreasing maps of $[0,1]$ to
itself, normalized at zero and one.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §5.8, Figure 5.8. -/
def payoffs (x : I) (accept : Bool) : I × I :=
  if accept then (u x, v (unitInterval.symm x)) else (0, 0)

/-- **Strategic form of the continuous ultimatum game.** A demand $x$ and a complete response
plan $f$ give the payoffs of the response $f(x)$ to $x$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §5.8, pp. 148–149. -/
def strategicForm : StrategicGame Bool Strategy where
  payoff
    | false, s => ((payoffs u v (s false) (s true (s false))).1 : ℝ)
    | true, s => ((payoffs u v (s false) (s true (s false))).2 : ℝ)
  strategy_nonempty i := by cases i <;> infer_instance

/-- **Pure subgame perfection.** A profile must be Nash in the whole game and must maximize the
responder's payoff in every continuation after a demand $y$, whether reached or not. Either
response is allowed if it maximizes that continuation payoff.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §5.8, pp. 148–149. -/
def IsSubgamePerfect (s : (i : Bool) → Strategy i) : Prop :=
  (strategicForm u v).IsNash s ∧
    ∀ (y : I) (r : Bool), (payoffs u v y r).2 ≤ (payoffs u v y (s true y)).2

private theorem proposer_optimal {s : (i : Bool) → Strategy i}
    (h : IsSubgamePerfect u v s) (y : I) :
    (payoffs u v y (s true y)).1 ≤ (payoffs u v (s false) (s true (s false))).1 := by
  have h' := ((strategicForm u v).isNash_iff_update_le s).1 h.1 false y
  simpa [strategicForm] using h'

private theorem fullDemand_isSubgamePerfect :
    IsSubgamePerfect u v (profile 1 (fun _ => true)) := by
  constructor
  · apply ((strategicForm u v).isNash_iff_update_le _).2
    intro i t
    cases i with
    | false =>
      simpa [strategicForm, profile, payoffs] using
        (show (u t : ℝ) ≤ u 1 from u.monotone (@unitInterval.le_one' t))
    | true =>
      have hv0 : v 0 = 0 := map_bot v
      cases h : t 1 <;> simp [strategicForm, profile, payoffs, h, hv0]
  · intro y r
    cases r
    · exact unitInterval.nonneg'
    · exact le_rfl

/-- **Unique pure subgame-perfect equilibrium of the continuous ultimatum game.** For strictly
increasing normalized utilities $u,v:[0,1]\to[0,1]$, a pure profile is subgame perfect if and
only if the proposer demands $1$ and the responder's entire plan accepts every demand, including
$1$. There is no tie-breaking assumption at $1$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §5.8, pp. 148–150, Figure 5.8 and the claim on p. 149. -/
theorem isSubgamePerfect_iff (hu : StrictMono u) (hv : StrictMono v)
    (s : (i : Bool) → Strategy i) :
    IsSubgamePerfect u v s ↔ s = profile 1 (fun _ => true) := by
  refine ⟨fun h ↦ ?_, fun he ↦ he ▸ fullDemand_isSubgamePerfect u v⟩
  have accepts {y : I} (hy : y < 1) : s true y = true := by
    cases hr : s true y with
    | true => rfl
    | false =>
      have hp : 0 < unitInterval.symm y := by
        simpa using unitInterval.strictAnti_symm hy
      have hv0 : v 0 = 0 := map_bot v
      have hpos : 0 < v (unitInterval.symm y) := hv0 ▸ hv hp
      have hle := h.2 y true
      rw [hr] at hle
      exact (not_le_of_gt hpos hle).elim
  have hd : s false = 1 := by
    by_contra hn
    have hx := lt_of_le_of_ne (@unitInterval.le_one' (s false)) hn
    obtain ⟨y, hxy, hy⟩ := exists_between hx
    have hle := proposer_optimal u v h y
    rw [accepts hy, accepts hx] at hle
    exact (hu hxy).not_ge hle
  have acceptsOne : s true 1 = true := by
    cases hr : s true 1 with
    | true => rfl
    | false =>
      obtain ⟨y, hy0, hy1⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
      have hu0 : u 0 = 0 := map_bot u
      have hpos : 0 < u y := hu0 ▸ hu hy0
      have hle := proposer_optimal u v h y
      rw [hd, hr, accepts hy1] at hle
      exact (not_le_of_gt hpos hle).elim
  funext i
  cases i with
  | false => exact hd
  | true =>
    funext y
    rcases (@unitInterval.le_one' y).lt_or_eq with hy | rfl
    · exact accepts hy
    · exact acceptsOne

end MathlibExt.GameTheory.ContinuousUltimatum
