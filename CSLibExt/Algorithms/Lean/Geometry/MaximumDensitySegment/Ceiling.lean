/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Linarith

/-!
# Checking a claimed optimal density without the geometric solver

At test slope `t`, subtract `t` times cumulative width from cumulative profit. A segment
beats `t` exactly when this adjusted height rises from its start to its end. It suffices
to find a lowest adjusted eligible start at every end. This independent test uses no hull,
no width division, and no assumption about which optimum was selected on ties.
-/

public section

namespace Cslib.Algorithms.Lean.MaximumDensitySegment

private def adjusted (t : ℚ) (p : Point) := p.y-t*p.x
private instance instDecidableEligible (L U : ℚ) (r p : Point) : Decidable (Eligible L U r p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **Check a global upper density bound with adjusted prefix heights.** For every right
endpoint, compare its adjusted height with the smallest adjusted height of any legal
start. This checks an upper bound, not input validity: strictly positive item widths are
needed to identify geometric starts with earlier indices. On valid inputs with no legal
slices every threshold passes. No lower-chain pruning or tie selection is used.

Source: threshold reformulation proved here for Chung and Lu's width-bounded density, [§1, p.
1](https://arxiv.org/pdf/cs/0311020v1#page=1). Reference: K.-M. Chung and H.-I. Lu, *An Optimal
Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003). -/
def ceiling (xs : List (ℚ × ℚ)) (L U t : ℚ) : Bool :=
  let pts := prefixes xs
  pts.all fun r =>
    let starts := pts.filter (fun p => decide (Eligible L U r p))
    match starts.minOn? (adjusted t) with
    | none => true
    | some p => decide (adjusted t r ≤ adjusted t p)

private theorem cap {p r : Point} {t : ℚ} (w : 0 < r.x - p.x) :
    slope p r ≤ t ↔ adjusted t r ≤ adjusted t p := by
  rw [slope,div_le_iff₀ w]; unfold adjusted; constructor <;> intro h <;> linarith

private theorem atEnd (pts : List Point) (L U t : ℚ) (r : Point) :
    let l := pts.filter (fun p => decide (Eligible L U r p))
    (match l.minOn? (adjusted t) with
     | none => true | some q => decide (adjusted t r ≤ adjusted t q)) = true ↔
      ∀ p ∈ pts, Eligible L U r p → slope p r ≤ t := by
  let l := pts.filter (fun p => decide (Eligible L U r p))
  by_cases h : l = []
  · change (match l.minOn? _ with | none => true | some q => decide _) = _ ↔ _
    rw [h]; refine ⟨fun _ p m e => ?_,fun _ => by simp⟩
    have inL : p ∈ l := List.mem_filter.mpr ⟨m,decide_eq_true e⟩; rw [h] at inL; cases inL
  · let q := l.minOn (adjusted t) h
    have m : q ∈ l := List.minOn_mem
    have spec (p) (hp : p ∈ l) : adjusted t q ≤ adjusted t p := List.apply_minOn_le_of_mem hp
    change (match l.minOn? _ with | none => true | some q => decide _) = _ ↔ _
    rw [List.minOn?_eq_some_minOn h]; change decide (adjusted t r ≤ adjusted t q) = true ↔ _
    rw [decide_eq_true_eq]; constructor
    · intro bound p mp e
      exact (cap e.1).mpr (bound.trans (spec p (List.mem_filter.mpr ⟨mp,decide_eq_true e⟩)))
    · intro all; obtain ⟨m,e⟩ := List.mem_filter.mp m; have ok := of_decide_eq_true e
      exact (cap ok.1).mp (all q m ok)

/-- **The independent checker recognizes exactly the valid upper bounds.** On strictly
positive item widths it accepts a rational threshold exactly when the density of every
legal original slice is at most that threshold. With no legal slices any threshold passes.

Source: proved here from the ratio objective in K.-M. Chung and H.-I. Lu, *An Optimal Algorithm
for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
theorem ceiling_iff (xs : List (ℚ × ℚ)) (pos : ∀ u ∈ xs, 0 < u.2) (L U t : ℚ) :
    ceiling xs L U t = true ↔ ∀ i j, Legal xs L U i j → density xs i j ≤ t := by
  unfold ceiling; rw [List.all_eq_true]; constructor
  · intro all i j leg; have nj := leg.2.1; have ni := leg.1.le.trans nj
    have endOk := all (pointAt xs j) ((mem_prefixes _ xs).mpr ⟨j,nj,rfl⟩)
    have base := (atEnd ..).mp endOk (pointAt xs i) ((mem_prefixes _ xs).mpr ⟨i,ni,rfl⟩)
      ((eligible_iff_legal xs pos L U ni nj).mpr leg)
    exact (slope_eq_density xs leg.1.le).symm.trans_le base
  · intro all r rm; apply (atEnd ..).mpr; intro p pm ok
    obtain ⟨i,ni,rfl⟩ := (mem_prefixes _ xs).mp pm; obtain ⟨j,nj,rfl⟩ := (mem_prefixes _ xs).mp rm
    have leg := (eligible_iff_legal xs pos L U ni nj).mp ok
    exact (slope_eq_density xs leg.1.le).trans_le (all i j leg)

/-- **The returned density is the least passing ceiling.** Thus a candidate's audited
slice and a passing upper-bound check at that slice's density certify global optimality
without reproducing the range queries. Any strictly smaller ceiling fails.

Source: consequence proved here for the maximum-density segment of K.-M. Chung and H.-I. Lu, *An
Optimal Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003), [§1, p.
1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
theorem least_ceiling {xs : List (ℚ × ℚ)} {L U v : ℚ} {i j : ℕ}
    (ret : solve xs L U = some (i, j, v)) : IsLeast {t | ceiling xs L U t = true} v := by
  obtain ⟨valid,spec⟩ := solve_spec xs L U
  have pos := (valid.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)).1
  obtain ⟨leg,att,top⟩ := spec _ _ _ ret
  exact ⟨(ceiling_iff xs pos L U v).mpr top,
    fun t pass => att ▸ (ceiling_iff xs pos L U t).mp pass i j leg⟩

end Cslib.Algorithms.Lean.MaximumDensitySegment
