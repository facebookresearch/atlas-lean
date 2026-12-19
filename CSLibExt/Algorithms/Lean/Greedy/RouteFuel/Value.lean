/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Model
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A suffix value certificate for fixed-route purchasing

The credit for arriving with fuel is a prefix area under the running minimum of
station prices. A local decision's excess over the suffix value splits into two
nonnegative terms: buying beyond the cheap horizon, and missing savings before it.
The usual first-cheaper-station rule makes both terms zero, even when the initial tank
already contains more than the desired departure amount.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.RouteFuel
open RunningMinimum
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Desired departure level before accounting for fuel already on board.** Leave
with enough to reach the next strictly cheaper station if it is within range; otherwise
fill to capacity or to the remaining demand, whichever comes first. `d` is the demand
of the immediate leg, so an equal-price next station is not mistaken for a price drop.

Source: greedy target for the fixed-route model defined here. -/
def target (C p d : K) (tail : List (K × K)) := d + min (C-d) (horizon p tail)

/-- **Base term of the value formula.** It is defined by the recursion `base H C [] = 0`
and `base H C ((p, d) :: l) = base H C l + p * d - spread H p l (C - d)`, where
`spread H p l x = area H l x - area p l x`.

Source: defined here. -/
def base (H C : K) : List (K × K) → K
  | [] => 0
  | (p,d)::l => base H C l + p*d - spread H p l (C-d)

/-- **Value formula for a route and an arrival stock.** It is defined by
`value H C l f = base H C l - area H l f`: the base term minus the prefix area of width
`f` under the running minimum of the station prices, starting from the ceiling `H`.

Source: defined here. -/
def value (H C : K) (l : List (K × K)) (f : K) := base H C l - area H l f

/-- **Exact one-step Bellman gap for an arbitrary departure level.** If `p ≤ H`, then for
all `C`, `d`, `f`, `y` and every list `l`,
`p * (y - f) + value H C l (y - d) - value H C ((p, d) :: l) f`
`= (deficit p l (y - d) - deficit p l (max (f - d) 0))`
`+ (spread H p l (C - d) - spread H p l (y - d))`.
The first term compares deficits over two lengths of the tail; the second compares the
extra area available with a higher price ceiling.

Source: proved here. -/
theorem gap_identity (H C p d f y : K) (l) (ph : p ≤ H) :
    p*(y-f) + value H C l (y-d) - value H C ((p,d)::l) f =
      (deficit p l (y-d) - deficit p l (max (f-d) 0)) +
      (spread H p l (C-d) - spread H p l (y-d)) := by
  have split : min f d + max (f-d) 0 = f := by
    rcases le_total f d with le|le
    · rw [min_eq_left le,max_eq_right (sub_nonpos.mpr le),add_zero]
    · rw [min_eq_right le,max_eq_left (sub_nonneg.mpr le)]; ring
  simp only [value,base,area,min_eq_right ph,deficit,spread]
  linear_combination p * split

/-- **Every feasible purchase pays at least the decrease of the suffix value.** If
`p ≤ H`, `0 ≤ p`, every row of `l` has nonnegative price and consumption, and the
departure level `y` satisfies `f ≤ y`, `d ≤ y` and `y ≤ C`, then
`value H C ((p, d) :: l) f ≤ p * (y - f) + value H C l (y - d)`.

Source: proved here. -/
theorem step_lower (H C p d f y : K) (l) (ph : p ≤ H) (pp : 0 ≤ p) (ok : Regular l)
    (fy : f ≤ y) (dy : d ≤ y) (yc : y ≤ C) :
    value H C ((p,d)::l) f ≤ p*(y-f) + value H C l (y-d) := by
  have a := deficit_mono p l pp ok (max_le (sub_le_sub_right fy d) (sub_nonneg.mpr dy))
  have b := spread_mono ph l (sub_le_sub_right yc d)
  have id := gap_identity H C p d f y l ph; linarith

/-- **The greedy departure meets the one-step bounds and attains equality.** If `p ≤ H`,
every row of `l` has nonnegative price and consumption, `d ≤ C` and `f ≤ C`, then the
departure level `y = max f (target C p d l)` satisfies `f ≤ y`, `d ≤ y`, `y ≤ C` and
`value H C ((p, d) :: l) f = p * (y - f) + value H C l (y - d)`.

Source: proved here. -/
theorem step_tight (H C p d f : K) (l) (ph : p ≤ H) (reg : Regular l) (dc : d ≤ C) (fc : f ≤ C) :
    let y := max f (target C p d l)
    f ≤ y ∧ d ≤ y ∧ y ≤ C ∧ value H C ((p,d)::l) f = p*(y-f) + value H C l (y-d) := by
  let a := min (C-d) (horizon p l); let y := max f (d+a)
  have an : 0 ≤ a := le_min (sub_nonneg.mpr dc) (horizon_nonneg p l reg)
  have ac : a ≤ C-d := min_le_left ..; have ah : a ≤ horizon p l := min_le_right ..
  have fy : f ≤ y := le_max_left ..; have yy : d+a ≤ y := le_max_right ..
  have yc : y ≤ C := max_le fc (by linarith)
  change f ≤ y ∧ d ≤ y ∧ y ≤ C ∧ _; refine ⟨fy,by linarith,yc,?_⟩
  have sameD : deficit p l (y-d) = deficit p l (max (f-d) 0) := by
    rcases le_total f (d+a) with small|big
    · have delta : y-d = a := by dsimp [y]; rw [max_eq_right small]; ring
      rw [delta,deficit_until p l reg an ah,
        deficit_until p l reg (le_max_right ..) (max_le (by linarith) (horizon_nonneg p l reg))]
    · have delta : y = f := max_eq_left big; rw [delta,max_eq_left (by linarith : 0 ≤ f-d)]
  have sameS : spread H p l (C-d) = spread H p l (y-d) := by
    rcases le_total (C-d) (horizon p l) with limited|near
    · have eq : a = C-d := min_eq_left limited
      have : y = C := by linarith
      rw [this]
    · have eq : a = horizon p l := min_eq_right near
      exact spread_after ph l reg near (by linarith)
  have id := gap_identity H C p d f y l ph; rw [sameD,sameS] at id
  change value H C ((p,d)::l) f = p*(y-f) + value H C l (y-d); linarith

end Cslib.Algorithms.Lean.RouteFuel
