/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Arcs
public import Mathlib.Algebra.Order.Ring.NNRat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange

/-!
# Minimum-cost chain across a gap in the cut circle

At the current uncovered grid point choose a nonwrapping arc covering its right
neighborhood. Advance to the arc's right endpoint, a strictly increasing coordinate.
The catalog stays indexed: equal intervals can have different IDs and prices. Only the
right endpoints are needed as suffix states, regardless of the coordinates' denominators.
-/

public section
namespace Cslib.Algorithms.Lean.CircularCover
open Finset
variable {n : ℕ}

/-- **Pay once per distinct purchased arc ID.** Tolls are exact nonnegative rationals;
a zero toll is not a reason to drop its arc from a feasibility test.

Source: additive purchase-cost objective used here. -/
@[expose] def price (w : Fin n → ℚ≥0) (S : Finset (Fin n)) := ∑ i ∈ S, w i

/-- **Right-neighborhood obligations on grid points in `[x,y)`.** Only probes in the catalog
grid are tested. If the interval contains no grid point, the predicate is vacuously true,
even if `x < y`; an arbitrary off-grid start does not certify coverage of the real gap.

Source: gap subproblem of the circular-cover reduction proved here. -/
@[expose] def Across (A : Fin n → Arc) (x y : ℚ) (S : Finset (Fin n)) :=
  ∀ p ∈ grid A, x ≤ p → p < y → ∃ i ∈ S,
    (A i).seam = false ∧ (A i).start ≤ p ∧ p < (A i).stop

private def offer (A : Fin n → Arc) (next : Fin n → Option (Finset (Fin n))) (x : ℚ) (i : Fin n) :=
  if (A i).seam = false ∧ (A i).start ≤ x ∧ x < (A i).stop then
    (next i).map (insert i) else none

private def update (A : Fin n → Arc) (w : Fin n → ℚ≥0) (next : Fin n → Option (Finset (Fin n)))
    (x y : ℚ) := if y ≤ x then some ∅ else
    ((List.finRange n).filterMap (offer A next x)).minOn? (price w)

/-- **Tabulate all suffix frontiers for a fixed goal.** Layer zero covers only an
already-finished gap. The next layer tries one advancing interval and reads its end
coordinate's saved solution from the previous vector. It never enumerates purchase
subsets; witness sets keep original IDs. No constant-time set-cost claim is needed.

Source: finite endpoint-chain dynamic program developed here. -/
def layer (A : Fin n → Arc) (w : Fin n → ℚ≥0) (y : ℚ) : ℕ → Vector (Option (Finset (Fin n))) n
  | 0 => Vector.ofFn fun i => if y ≤ (A i).stop then some ∅ else none
  | t+1 => let prev := layer A w y t
           Vector.ofFn fun i => update A w (fun j => prev[j.val]) (A i).stop y

private def Good (A : Fin n → Arc) (x y : ℚ) (S : Finset (Fin n)) := Across A x y S ∧
  ∀ i ∈ S, (A i).seam = false ∧ x < (A i).stop
private def Correct (A : Fin n → Arc) (w : Fin n → ℚ≥0) (t : ℕ) (x y : ℚ)
    (ret : Option (Finset (Fin n))) :=
  (∀ S, ret = some S → Good A x y S) ∧ ∀ F, F.card ≤ t → Across A x y F →
    ∃ S, ret = some S ∧ price w S ≤ price w F

private theorem done (A : Fin n → Arc) (w : Fin n → ℚ≥0) (t) {x y : ℚ} (le : y ≤ x) :
    Correct A w t x y (some ∅) := by
  refine ⟨?_,fun _ _ _ => ⟨_,rfl,by simp [price]⟩⟩; rintro _ eq; cases eq
  exact ⟨fun _ _ lo hi => (hi.not_ge (le.trans lo)).elim,by simp⟩

private theorem tick (A : Fin n → Arc) (w : Fin n → ℚ≥0) (t) (x y : ℚ) (mark : x ∈ grid A)
    (next : Fin n → Option (Finset (Fin n))) (ih : ∀ i, Correct A w t (A i).stop y (next i)) :
    Correct A w (t+1) x y (update A w next x y) := by
  rw [update]; split
  next le => exact done A w _ le
  next unfinished =>
    let ls := (List.finRange n).filterMap (offer A next x)
    have member {S} (m : S ∈ ls) : Good A x y S := by
      obtain ⟨i,_,o⟩ := List.mem_filterMap.mp m; unfold offer at o; split at o
      next yes =>
        obtain ⟨Q,ret,rfl⟩ := Option.map_eq_some_iff.mp o
        obtain ⟨cover,chain⟩ := (ih i).1 Q ret
        constructor
        · intro p mp xp py; by_cases stop : p < (A i).stop
          · exact ⟨i,mem_insert_self ..,yes.1,yes.2.1.trans xp,stop⟩
          · obtain ⟨j,mj,h⟩ := cover p mp (le_of_not_gt stop) py; exact ⟨j,mem_insert_of_mem mj,h⟩
        · intro j mj; rcases mem_insert.mp mj with rfl|m
          · exact ⟨yes.1,yes.2.2⟩
          · exact ⟨(chain j m).1,yes.2.2.trans (chain j m).2⟩
      next => contradiction
    change Correct A w (t+1) x y (ls.minOn? (price w))
    constructor
    · intro S eq; by_cases empty : ls = []
      · simp [empty] at eq
      · rw [List.minOn?_eq_some_minOn empty,Option.some.injEq] at eq
        exact member (eq ▸ List.minOn_mem)
    · intro F bound cover
      obtain ⟨i,mi,step⟩ := cover x mark le_rfl (lt_of_not_ge unfinished)
      have rest : Across A (A i).stop y (F.erase i) := by
        intro p mp lo hi; obtain ⟨j,mj,ok⟩ := cover p mp (step.2.2.le.trans lo) hi
        have ne : j ≠ i := by rintro rfl; exact ok.2.2.not_ge lo
        exact ⟨j,mem_erase.mpr ⟨ne,mj⟩,ok⟩
      obtain ⟨Q,ret,cheap⟩ := (ih i).2 (F.erase i) (by rw [card_erase_of_mem mi]; omega) rest
      have fresh : i ∉ Q := fun m => (lt_irrefl _ ((ih i).1 Q ret |>.2 i m).2)
      have m : insert i Q ∈ ls :=
        List.mem_filterMap.mpr ⟨i,List.mem_finRange _,by simp [offer,step,ret]⟩
      have ne := List.ne_nil_of_mem m
      refine ⟨_,List.minOn?_eq_some_minOn ne,(List.apply_minOn_le_of_mem (f := price w) m).trans ?_⟩
      have eq := add_sum_erase F w mi; change w i + price w (F.erase i) = price w F at eq
      change (∑ j ∈ insert i Q, w j) ≤ _; rw [sum_insert fresh,← eq]; exact add_le_add_right cheap _

private theorem layers_ok (A : Fin n → Arc) (w : Fin n → ℚ≥0) (y : ℚ) (t) (i : Fin n) :
    Correct A w t (A i).stop y (layer A w y t)[i.val] := by
  induction t generalizing i with
  | zero =>
    simp only [layer,Vector.getElem_ofFn]; split
    next le => exact done A w _ le
    next no =>
      constructor
      · intro S h; cases h
      intro F size cover
      obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
      have := cover (A i).stop (by simp [grid]) le_rfl (lt_of_not_ge no); simp at this
  | succ t ih =>
    simp only [layer,Vector.getElem_ofFn]
    exact tick A w t (A i).stop y (by simp [grid]) _ ih

/-- **Cheapest ordinary gap cover with original IDs**, for a start that is a grid point.
A chain cannot require more purchases than the catalog size because it strictly advances
past each selected right endpoint.

Source: endpoint dynamic program proved here. -/
def line (A : Fin n → Arc) (w : Fin n → ℚ≥0) (x y : ℚ) :=
  let T := layer A w y n
  update A w (fun j => T[j.val]) x y

/-- **Optimality for a gap whose start is on the catalog grid.** The guarantee against every
purchase set satisfying `Across` uses this grid-start hypothesis. Returned intervals are all
nonwrapping and end strictly after the starting frontier.

Source: completeness by deleting the interval covering the current frontier, proved here. -/
theorem line_spec (A : Fin n → Arc) (w : Fin n → ℚ≥0) (x y : ℚ) (hx : x ∈ grid A) :
    (∀ S, line A w x y = some S → Across A x y S ∧ ∀ i ∈ S, (A i).seam = false ∧ x < (A i).stop) ∧
    ∀ F, Across A x y F → ∃ S, line A w x y = some S ∧ price w S ≤ price w F := by
  have spec := tick A w n x y hx _ (layers_ok A w y n)
  refine ⟨spec.1,fun F cover => spec.2 F ?_ cover⟩
  have le : F.card ≤ n := by simpa using F.card_le_univ
  omega


/-- **Shared suffix tables for multiple queries.** Build the last interval layer once
per distinct goal coordinate, so two seam pairs with the same uncovered suffix boundary
can reuse it. Each table stores one cell per original right endpoint.

Source: reuse of endpoint states in the anchored solver here. -/
def bank (A : Fin n → Arc) (w : Fin n → ℚ≥0) (goals : List ℚ) :=
  goals.dedup.map (fun y => (y,layer A w y n))

/-- **Query a saved gap table at an arbitrary starting coordinate.** A goal not in the
bank has no table; the seam solver supplies every goal it will query.

Source: endpoint table lookup defined here. -/
def fromBank (A : Fin n → Arc) (w : Fin n → ℚ≥0)
    (B : List (ℚ × Vector (Option (Finset (Fin n))) n)) (x y : ℚ) :=
  (B.lookup y).bind fun T => update A w (fun j => T[j.val]) x y

/-- **A shared read gives the same witness as a fresh interval query.** Repeated goal
coordinates never change the selected IDs or purchase cost.

Source: table-sharing correctness proved here. -/
theorem fromBank_eq (A : Fin n → Arc) (w : Fin n → ℚ≥0) (goals : List ℚ) (x y : ℚ) (h : y ∈ goals) :
    fromBank A w (bank A w goals) x y = line A w x y := by
  suffices ok : ((bank A w goals).lookup y) = some (layer A w y n) by rw [fromBank,ok]; rfl
  unfold bank; have aux (l : List ℚ) (m : y ∈ l) :
      (l.map (fun q => (q,layer A w q n))).lookup y = some (layer A w y n) := by
    induction l with
    | nil => cases m
    | cons a l ih =>
      by_cases eq : a = y
      · subst a; simp
      · have neq : (y == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
        simpa [List.lookup_cons,neq] using ih (List.mem_cons.mp m |>.resolve_left (Ne.symm eq))
  exact aux _ (List.mem_dedup.mpr h)

end Cslib.Algorithms.Lean.CircularCover
