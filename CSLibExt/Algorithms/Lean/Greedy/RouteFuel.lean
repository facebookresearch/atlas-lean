/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Value
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith

/-!
# Minimum-cost refuelling on a fixed route

At each station, buy just the shortfall between the arriving stock and the capped
consumption to the first strictly cheaper future station (or the end). Replay keeps
leftover fuel rather than selling it back. The optimality statement compares with all
feasible quantities in a linearly ordered field, not just integral purchases.
-/

public section
namespace Cslib.Algorithms.Lean.RouteFuel
open RunningMinimum
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Station-by-station greedy purchases, in original route order.** On the empty route
the list is empty. At a station `(p, d)` followed by `l`, arriving with stock `f`, the
departure level is `y = max f (target C p d l)`, where
`target C p d l = d + min (C - d) (horizon p l)`; the entry for this station is `y - f`
(zero when `f` is already at least the target), and the next arrival is `y - d`.

Source: defined here. -/
@[expose] def purchases (C f : K) : List (K × K) → List K
  | [] => []
  | (p,d)::l =>
    let y := max f (target C p d l)
    (y-f) :: purchases C (y-d) l

/-- **Upper bound on every station price for the proof-side value formula.** It is the
maximum of `0` and all station prices: `ceiling [] = 0` and
`ceiling ((p, d) :: l) = max p (ceiling l)`. It does not affect the purchasing decisions.

Source: defined here. -/
@[expose] def ceiling : List (K × K) → K
  | [] => 0
  | (p,_)::l => max p (ceiling l)

omit [IsStrictOrderedRing K] in
private theorem le_ceiling (r : List (K × K)) (s : K × K) (m : s ∈ r) : s.1 ≤ ceiling r := by
  induction r with
  | nil => cases m
  | cons a l ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact le_max_left ..
    · exact (ih m).trans (le_max_right ..)

omit [IsStrictOrderedRing K] in
private theorem regular_of_valid {C f : K} {l} (v : Valid C f l) : Regular l :=
  fun s m => ⟨(v.2.2 s m).1,(v.2.2 s m).2.1⟩

/-- **Every feasible competitor pays at least the suffix value when the ceiling bounds all prices.**
This is a lower
bound on arbitrary purchases, including schedules that deliberately overbuy at earlier
stations or finish with unused inventory. No maximum-stop or positive-purchase count
is built into the comparison.

Source: telescoping the Bellman inequality proved here. -/
theorem value_le_bill {C f t H : K} {r qs} (ok : Trip C f r qs t)
    (bound : ∀ s ∈ r, s.1 ≤ H) : value H C r f ≤ bill r qs := by
  induction r generalizing f qs with
  | nil => cases qs with
           | nil => simp [value,base,area,bill]
           | cons => contradiction
  | cons a r ih =>
    obtain ⟨p,d⟩ := a; cases qs with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨_,_,hp,_,hq,cap,en,tail⟩ := ok
      have low := ih tail (fun s m => bound s (.tail _ m))
      have step := step_lower H C p d f (f+q) r (bound _ (.head _)) hp
        (regular_of_valid (trip_spec tail).1) (by linarith) en cap
      rw [show f+q-f = q by linarith] at step
      exact step.trans (add_le_add_right low _)

/-- **Greedy attains the value formula with a feasible tank trajectory.** If `Valid C f r`
and `H` is at least every station price of `r`, then there is a terminal stock `t` with
`Trip C f r (purchases C f r) t` and `bill r (purchases C f r) = value H C r f`.

Source: proved here. -/
theorem purchases_attain {C f H : K} {r} (ok : Valid C f r) (bound : ∀ s ∈ r, s.1 ≤ H) :
    ∃ t, Trip C f r (purchases C f r) t ∧ bill r (purchases C f r) = value H C r f := by
  induction r generalizing f with
  | nil => exact ⟨f,⟨ok.1,ok.2.1,rfl⟩,by simp [bill,value,base,area]⟩
  | cons s r ih =>
    obtain ⟨p,d⟩ := s; obtain ⟨hp,hd,dc⟩ := ok.2.2 (p,d) (.head _)
    let y := max f (target C p d r)
    have reg : Regular r := fun a m => regular_of_valid ok a (.tail _ m)
    obtain ⟨fy,dy,yc,tight⟩ := step_tight H C p d f r (bound _ (.head _)) reg dc ok.2.1
    change f ≤ y at fy; change d ≤ y at dy; change y ≤ C at yc
    have next : Valid C (y-d) r := ⟨sub_nonneg.mpr dy,by linarith,fun a m => ok.2.2 a (.tail _ m)⟩
    obtain ⟨t,tail,cost⟩ := ih next (fun a m => bound a (.tail _ m))
    refine ⟨t,?_,?_⟩
    · change 0 ≤ f ∧ f ≤ C ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ y-f ∧ f+(y-f) ≤ C ∧ d ≤ f+(y-f) ∧ _
      rw [show f+(y-f) = y by linarith]; exact ⟨ok.1,ok.2.1,hp,hd,sub_nonneg.mpr fy,yc,dy,tail⟩
    · change p*(y-f) + bill r (purchases C (y-d) r) = _; rw [cost]; exact tight.symm

private instance (C f : K) (l : List (K × K)) : Decidable (Valid C f l) := by
  unfold Valid; infer_instance

/-- **Exact minimum monetary bill plus purchases at every original station.** When
`Valid C f r` holds (the initial stock lies in `[0, C]`, and every row `(p, d)` has
`0 ≤ p`, `0 ≤ d` and `d ≤ C`), `solve C f r` returns `some (bill r qs, qs)` with
`qs = purchases C f r`; otherwise it returns `none`.

Source: defined here. -/
def solve (C f : K) (r : List (K × K)) : Option (K × List K) :=
  if Valid C f r then let qs := purchases C f r; some (bill r qs,qs) else none

omit [IsStrictOrderedRing K] in
/-- **On a valid route the reported quantities are exactly the first-cheaper purchases.**

Source: explicit successful branch of the solver here. -/
theorem solve_of_valid {C f : K} {r} (ok : Valid C f r) :
    solve C f r = some (bill r (purchases C f r),purchases C f r) := by rw [solve,ite_eq_left ok]

/-- **Acceptance, original-station replay and global optimality.** `solve C f r` returns a
result exactly when `Valid C f r`. For any returned `(v, qs)`, there is a terminal stock
`t` with `replay C f r qs = some (t, v)`, `bill r qs = v` holds, and `v` is the least
value of `bill r as` over all purchase lists `as` satisfying `Trip C f r as z` for some
terminal stock `z`.

Source: proved here. -/
theorem solve_spec (C f : K) (r : List (K × K)) :
    ((solve C f r).isSome ↔ Valid C f r) ∧ ∀ v qs, solve C f r = some (v,qs) →
      (∃ t, replay C f r qs = some (t,v)) ∧ bill r qs = v ∧
      IsLeast {c | ∃ as t, Trip C f r as t ∧ bill r as = c} v := by
  by_cases ok : Valid C f r
  · rw [solve,ite_eq_left ok]; refine ⟨⟨fun _ => ok,fun _ => rfl⟩,?_⟩
    rintro _ _ eq; cases eq
    obtain ⟨t,trip,cost⟩ := purchases_attain ok (le_ceiling r)
    refine ⟨⟨t,replay_iff.mpr ⟨trip,rfl⟩⟩,rfl,⟨_,t,trip,rfl⟩,?_⟩
    rintro _ ⟨as,z,h,rfl⟩; rw [cost]; exact value_le_bill h (le_ceiling r)
  · simp [solve,ok]

/-- **A monetary budget is feasible precisely when the computed bill is within it.**

Source: direct decision form of the attained optimum here. -/
theorem budget_iff (C f : K) (r : List (K × K)) (B : K) :
    (∃ v qs, solve C f r = some (v,qs) ∧ v ≤ B) ↔ ∃ qs t, Trip C f r qs t ∧ bill r qs ≤ B := by
  obtain ⟨accept,spec⟩ := solve_spec C f r; constructor
  · rintro ⟨v,qs,ret,le⟩; obtain ⟨⟨t,done_⟩,cost,_⟩ := spec _ _ ret
    exact ⟨qs,t,(replay_iff.mp done_).1,cost.trans_le le⟩
  · rintro ⟨qs,t,ok,le⟩
    obtain ⟨⟨v,as⟩,ret⟩ := Option.isSome_iff_exists.mp (accept.mpr (trip_spec ok).1)
    exact ⟨_,_,ret,((spec _ _ ret).2.2.2 ⟨_,_,ok,rfl⟩).trans le⟩

end Cslib.Algorithms.Lean.RouteFuel
