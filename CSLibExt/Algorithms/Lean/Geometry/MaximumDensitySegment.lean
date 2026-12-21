/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.RangeIndex
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Exact maximum-density segment with inclusive width bounds

For each right boundary ask the same index for legal starts. Choose its best segment by
cross multiplication; retain only that winner for the final comparison. The output gives
original zero-based half-open endpoints and the exact rational density. No segment and a
segment of negative density are different results.
-/

public section

namespace Cslib.Algorithms.Lean.MaximumDensitySegment

private abbrev Edge := Point × Point
private def width (e : Edge) := e.2.x-e.1.x
private def rise (e : Edge) := e.2.y-e.1.y
private def value (e : Edge) := slope e.1 e.2

private def best : List Edge → Option Edge
  | [] => none
  | e::l => match best l with
    | none => some e
    | some f => if rise e * width f ≤ rise f * width e then some f else some e

private theorem selection (l : List Edge) (pos : ∀ e ∈ l, 0 < width e) :
    (best l = none ↔ l = []) ∧ ∀ e, best l = some e → e ∈ l ∧ ∀ f ∈ l, value f ≤ value e := by
  induction l with
  | nil => simp [best]
  | cons a l ih =>
    obtain ⟨empty,spec⟩ := ih (fun e m => pos e (.tail _ m))
    have wa := pos a (.head _); cases eq : best l with
    | none => obtain rfl := empty.mp eq; simp [best]
    | some b =>
      obtain ⟨bl,top⟩ := spec _ eq; have wb := pos b (.tail _ bl)
      have cmp : value a ≤ value b ↔ rise a * width b ≤ rise b * width a := div_le_div_iff₀ wa wb
      rw [best,eq]; dsimp only; split
      next le =>
        refine ⟨by simp,?_⟩; rintro _ h; cases h; refine ⟨.tail _ bl,?_⟩
        intro f mf; rcases List.mem_cons.mp mf with rfl|m
        · exact cmp.mpr le
        · exact top _ m
      next no =>
        refine ⟨by simp,?_⟩; rintro _ h; cases h; refine ⟨.head _,?_⟩
        intro f mf; rcases List.mem_cons.mp mf with rfl|m
        · exact le_rfl
        · exact (top _ m).trans (le_of_not_ge (fun h => no (cmp.mp h)))

private def endBest (T : Index) (L U : ℚ) (r : Point) :=
  best ((T.query L U r).map (fun p => (p,r)))

private theorem end_spec (xs : List Point) (L U : ℚ) (d) (r : Point) :
    let ret := endBest (prepare d xs) L U r
    (∀ e, ret = some e → e.1 ∈ xs ∧ e.2 = r ∧ Eligible L U r e.1) ∧
    ∀ p ∈ xs, Eligible L U r p → ∃ e, ret = some e ∧ slope p r ≤ value e := by
  let T := prepare d xs; let l := (T.query L U r).map (fun p => (p,r))
  obtain ⟨safe,dom⟩ := query_spec L U r d xs
  have pos : ∀ e ∈ l, 0 < width e := by
    rintro _ m; obtain ⟨q,h,rfl⟩ := List.mem_map.mp m; exact (safe _ h).2.1
  obtain ⟨empty,top⟩ := selection l pos
  constructor
  · intro e ret; obtain ⟨q,h,eq⟩ := List.mem_map.mp (top e ret).1; subst e
    exact ⟨(safe q h).1,rfl,(safe q h).2⟩
  · intro p mp ep; obtain ⟨q,mq,cmp⟩ := dom p mp ep
    have member : (q,r) ∈ l := List.mem_map_of_mem mq
    cases ret : best l with
    | none => rw [empty.mp ret] at member; cases member
    | some e => exact ⟨e,ret,cmp.trans ((top e ret).2 _ member)⟩

private theorem strict_prefix (xs : List (ℚ × ℚ)) (pos : ∀ u ∈ xs, 0 < u.2)
    {i j : ℕ} (ij : i < j) (endOk : j ≤ xs.length) : (pointAt xs i).x < (pointAt xs j).x := by
  have eq := (Prod.mk.inj (displacement xs ij.le)).1
  have len : 0 < (segment xs i j).length := by simp [segment]; omega
  have good : ∀ z ∈ segment xs i j, 0 < z.2 := fun z m =>
    pos z ((List.drop_subset ..) ((List.take_subset ..) m))
  have sumPos : 0 < ((segment xs i j).map Prod.snd).sum := by
    cases h : segment xs i j with
    | nil => simp [h] at len
    | cons u l =>
      rw [h] at good; simp only [List.map_cons,List.sum_cons]
      apply add_pos_of_pos_of_nonneg (good u (.head _)); apply List.sum_nonneg
      rintro _ m; obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact (good q (.tail _ mq)).le
  exact sub_pos.mp (eq.trans_gt sumPos)

/-- **Eligible prefix pairs are exactly legal original slices.** Positive item widths
make later indices have strictly larger horizontal coordinates, excluding empty slices.

Source: prefix representation of K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the
Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
theorem eligible_iff_legal (xs : List (ℚ × ℚ)) (pos : ∀ u ∈ xs, 0 < u.2) (L U : ℚ)
    {i j : ℕ} (ni : i ≤ xs.length) (nj : j ≤ xs.length) :
    Eligible L U (pointAt xs j) (pointAt xs i) ↔ Legal xs L U i j := by
  constructor
  · rintro ⟨x,lo,hi⟩; have ord : i < j := by
      rcases lt_trichotomy i j with yes|e|no
      · exact yes
      · subst i; simp at x
      · exact ((strict_prefix xs pos no ni).asymm (sub_pos.mp x)).elim
    have eq := (Prod.mk.inj (displacement xs ord.le)).1
    exact ⟨ord,nj,lo.trans_eq eq,eq.symm.trans_le hi⟩
  · rintro ⟨ij,_,lo,hi⟩; have eq := (Prod.mk.inj (displacement xs ij.le)).1
    exact ⟨sub_pos.mpr (strict_prefix xs pos ij nj),lo.trans_eq eq.symm,eq.trans_le hi⟩

/-- **The prefix chord has the literal slice density.** Its rise and width are precisely
the corresponding sums of the input items between the two boundaries.

Source: K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the Maximum-Density Segment
Problem*, arXiv:cs/0311020v1 (2003), [§1, p. 1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
theorem slope_eq_density (xs : List (ℚ × ℚ)) {i j} (ij : i ≤ j) :
    slope (pointAt xs i) (pointAt xs j) = density xs i j := by
  obtain ⟨w,v⟩ := Prod.mk.inj (displacement xs ij); unfold slope density; rw [w,v]

/-- **Exact best original segment under two width bounds.** Inputs are `(profit, width)`
rational pairs, with signed profits and strictly positive widths. Reject a nonpositive
item width. Otherwise return `none` precisely when no nonempty segment meets both bounds;
the option distinguishes infeasibility from a legitimate zero or negative optimum.

Source: the optimization problem in K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the
Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003), [§1, pp.
1–2](https://arxiv.org/pdf/cs/0311020v1#page=1). The balanced range-index solver here does not
assert their linear time bound. -/
def solve (xs : List (ℚ × ℚ)) (L U : ℚ) : Option (ℕ × ℕ × ℚ) :=
  if ∀ u ∈ xs, 0 < u.2 then
    let pts := prefixes xs; let T := prepare (Nat.log2 pts.length+1) pts
    (best (pts.filterMap (endBest T L U))).map fun e => (e.1.index,e.2.index,value e)
  else none

/-- **An attaining witness and a bound against all literal input slices.** On valid
widths, acceptance is equivalent to existence of a feasible pair of original endpoints.
Every returned triple names a legal segment, gives its exact density, and dominates
every legal segment, without assuming any particular rule for breaking ties.

Source: exact specification of the width-bounded maximum-density problem in K.-M. Chung and
H.-I. Lu, *An Optimal Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1
(2003), [§1, p. 1](https://arxiv.org/pdf/cs/0311020v1#page=1); range-query proof given here. -/
theorem solve_spec (xs : List (ℚ × ℚ)) (L U : ℚ) :
    ((solve xs L U).isSome ↔ (∀ u ∈ xs, 0 < u.2) ∧ ∃ i j, Legal xs L U i j) ∧
    ∀ i j v, solve xs L U = some (i,j,v) → Legal xs L U i j ∧ density xs i j = v ∧
      ∀ s t, Legal xs L U s t → density xs s t ≤ v := by
  by_cases pos : ∀ u ∈ xs, 0 < u.2
  · let pts := prefixes xs; let d := Nat.log2 pts.length+1; let T := prepare d pts
    let winners := pts.filterMap (endBest T L U)
    have safe {e : Edge} (h : e ∈ winners) :
        ∃ i j, Legal xs L U i j ∧ e = (pointAt xs i,pointAt xs j) := by
      obtain ⟨r,rm,ret⟩ := List.mem_filterMap.mp h
      obtain ⟨start,stop,ok⟩ := (end_spec pts L U d r).1 _ ret
      obtain ⟨i,ni,ei⟩ := (mem_prefixes _ xs).mp start
      obtain ⟨j,nj,ej⟩ := (mem_prefixes _ xs).mp rm
      refine ⟨i,j,(eligible_iff_legal xs pos L U ni nj).mp (ei ▸ ej ▸ ok),
        Prod.ext ei (stop.trans ej)⟩
    have cover {i j} (leg : Legal xs L U i j) : ∃ e ∈ winners, density xs i j ≤ value e := by
      have nj := leg.2.1; have ni := leg.1.le.trans nj
      have rp := (mem_prefixes _ xs).mpr ⟨j,nj,rfl⟩; have lp := (mem_prefixes _ xs).mpr ⟨i,ni,rfl⟩
      obtain ⟨e,ret,up⟩ := (end_spec pts L U d _).2 _ lp
        ((eligible_iff_legal xs pos L U ni nj).mpr leg)
      exact ⟨e,List.mem_filterMap.mpr ⟨_,rp,ret⟩,(slope_eq_density xs leg.1.le).symm.trans_le up⟩
    obtain ⟨empty,top⟩ := selection winners (by
      intro e m; obtain ⟨i,j,ok,rfl⟩ := safe m
      exact sub_pos.mpr (strict_prefix xs pos ok.1 ok.2.1))
    rw [solve,ite_eq_left pos]; change (((best winners).map _).isSome ↔ _) ∧ _
    let emit := fun e : Edge => (e.1.index,e.2.index,value e)
    change (((best winners).map emit).isSome ↔ _) ∧
      ∀ i j v, (best winners).map emit = some (i,j,v) → _
    cases ret : best winners with
    | none =>
      have no {i j} (ok : Legal xs L U i j) : False := by
        obtain ⟨e,m,_⟩ := cover ok; rw [empty.mp ret] at m; cases m
      exact ⟨⟨fun h => Bool.noConfusion h,fun ⟨_,_,_,h⟩ => (no h).elim⟩,fun _ _ _ h => by cases h⟩
    | some e =>
      obtain ⟨mem,greatest⟩ := top e ret; obtain ⟨i,j,ok,eq⟩ := safe mem; subst e
      refine ⟨⟨fun _ => ⟨pos,i,j,ok⟩,fun _ => rfl⟩,?_⟩
      rintro _ _ _ h; cases h; refine ⟨ok,(slope_eq_density xs ok.1.le).symm,?_⟩
      intro s t legal; obtain ⟨q,m,up⟩ := cover legal; exact up.trans (greatest q m)
  · have miss : solve xs L U = none := by rw [solve,ite_eq_right pos]
    simp only [miss,Option.isSome_none,Bool.false_eq_true,pos,false_and,iff_self,reduceCtorEq,
      IsEmpty.forall_iff,forall_const,and_self]

end Cslib.Algorithms.Lean.MaximumDensitySegment
