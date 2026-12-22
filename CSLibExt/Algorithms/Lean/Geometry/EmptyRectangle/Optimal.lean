/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle
public import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Supports
public import MathlibExt.Geometry.AxisRectangle.Region

/-!
# Geometric certificates for a largest empty rectangle

A nondegenerate outer box always contains a positive-area empty rectangle, even when
some rows or columns have many points. On such inputs every maximizing real rectangle
has a finite rational description; all four of its sides have actual supports.
-/

public section
namespace Cslib.Algorithms.Lean.EmptyRectangle
open Finset AxisRectangle MeasureTheory

/-- **Positive optimal area whenever both outer side lengths are positive.** Even in
the full-width strip the two distinct horizontal walls leave at least one positive
consecutive gap in the finite set of active heights.

Source: finite gap argument proved here. -/
theorem positive_optimum {B P R} (x : B.1.1 < B.1.2) (y : B.2.1 < B.2.2)
    (ret : largest B P = some R) : 0 < area R := by
  let E := levels B P B.1.1 B.1.2
  have bot : B.2.1 ∈ E := mem_levels.mpr (.inl rfl)
  have top : B.2.2 ∈ E := mem_levels.mpr (.inr (.inl rfl))
  have size := one_lt_card.mpr ⟨_,bot,_,top,y.ne⟩
  have len := length_consecutiveGaps E
  have npos : 0 < E.consecutiveGaps.length := by omega
  obtain ⟨⟨b,t⟩,m⟩ := List.length_pos_iff_exists_mem.mp npos
  let Q : Frame ℚ := (B.1,(b,t))
  have mQ : Q ∈ strip B P B.1.1 B.1.2 := List.mem_map.mpr ⟨_,m,rfl⟩
  have feas := strip_sound (show Ordered B from ⟨x.le,y.le⟩) (by simp [columns])
    (by simp [columns]) x mQ
  have pos := mul_pos (sub_pos.mpr x) (sub_pos.mpr (mem_consecutiveGaps.mp m).2.2.1)
  have bound := ((largest_spec B P).2 R ret).2.2 ⟨lift Q,feas,rfl⟩
  rw [area_lift,area_lift,Rat.cast_le] at bound; exact lt_of_lt_of_le pos bound

/-- **A largest rectangle in a nondegenerate outer box has four support witnesses.**
Each nonwall side contains an input obstacle strictly between its two corners. This is
a necessary optimality certificate, not a sufficient test of maximum area.

Source: consequence of positive-area strict monotonicity and the support criterion here. -/
theorem largest_supported {B P R} (x : B.1.1 < B.1.2) (y : B.2.1 < B.2.2)
    (ret : largest B P = some R) : Horizontal B P (lift R) ∧
      Horizontal B.swap (P.image Prod.swap) (lift R).swap := by
  obtain ⟨ok,best⟩ := (largest_spec B P).2 R ret
  have pos : 0 < area (lift R) := by rw [area_lift]; exact_mod_cast positive_optimum x y ret
  obtain ⟨w,h⟩ | ⟨w,_⟩ := mul_pos_iff.mp pos
  case inr => exact (w.not_ge (sub_nonneg.mpr ok.1.1)).elim
  apply (maximal_iff_supported ok (sub_pos.mp w) (sub_pos.mp h)).mp
  intro T t inc; exact (eq_of_area_eq (sub_pos.mp w) (sub_pos.mp h) inc
    (le_antisymm (area_mono ok.1 inc) (best.2 ⟨T,t,rfl⟩))).symm

/-- **The chosen closed rectangle attains greatest planar Lebesgue area.** Obstacles
are excluded only from the actual topological interior; boundary points do not count.
Competitor sides range over all reals, including irrational coordinates.

Source: geometric form of the optimization theorem proved here via product volume. -/
theorem largest_volume {B P R} (h : largest B P = some R) :
    IsGreatest {v | ∃ T, Feasible B P T ∧ volume.real (region T) = v}
      (volume.real (region (lift R))) := by
  obtain ⟨f,best⟩ := (largest_spec B P).2 R h
  refine ⟨⟨_,f,rfl⟩,?_⟩; rintro _ ⟨T,t,rfl⟩
  rw [volume_region f.1,volume_region t.1]; exact best.2 ⟨T,t,rfl⟩

/-- **Return all positive-area maximizing rational rectangles**, retaining ties across
and within strips. For a flat bounding box this enumeration is empty: it returns no zero-area
rectangle, even for a point box. A nontrivial segment box has infinitely many maximizing
subsegments of area zero.

Source: equality case of the continuum optimization proved here. -/
def maximizers (B : Frame ℚ) (P : Finset (ℚ × ℚ)) : Finset (Frame ℚ) :=
  match largest B P with
  | none => ∅
  | some win => (((slabs B P).flatMap (fun s => strip B P s.1 s.2)).filter
      (fun T => area T = area win)).toFinset

/-- **The list is exhaustive even against real competitors.** A real rectangle of
positive width and height attains maximum area exactly when it is the lift of a member
of the rational output family. Distinct rectangles with the same area are not conflated.

Source: completeness and positive-area equality case proved here. -/
theorem maximizers_spec (B P) (R : Frame ℝ) (x : R.1.1 < R.1.2) (y : R.2.1 < R.2.2) :
    (∃ T ∈ maximizers B P, R = lift T) ↔ Feasible B P R ∧
      ∀ U, Feasible B P U → area U ≤ area R := by
  constructor
  · rintro ⟨T,m,rfl⟩; unfold maximizers at m
    split at m
    next => simp at m
    next win eq =>
      obtain ⟨ok,best⟩ := (largest_spec B P).2 win eq
      obtain ⟨mem,cost⟩ := List.mem_filter.mp (List.mem_toFinset.mp m)
      obtain ⟨⟨l,r⟩,ms,mT⟩ := List.mem_flatMap.mp mem
      obtain ⟨ml,mr,lt⟩ := mem_slabs.mp ms
      have valid := (largest_spec B P).1.mp (Option.isSome_iff_exists.mpr ⟨_,eq⟩)
      refine ⟨strip_sound valid ml mr lt mT,?_⟩; intro U f
      rw [area_lift,of_decide_eq_true cost,← area_lift]; exact best.2 ⟨U,f,rfl⟩
  · rintro ⟨f,best⟩
    have valid : Ordered B := ⟨Rat.cast_le.mp (f.2.1.1.trans (x.le.trans f.2.1.2.1)),
      Rat.cast_le.mp (f.2.1.2.2.1.trans (y.le.trans f.2.1.2.2.2))⟩
    obtain ⟨win,eq⟩ := Option.isSome_iff_exists.mp ((largest_spec B P).1.mpr valid)
    obtain ⟨l,ml,r,mr,lt,T,m,rfl⟩ := rational_maximizer valid f x y best
    obtain ⟨fw,bw⟩ := (largest_spec B P).2 win eq
    have same := le_antisymm (bw.2 ⟨_,f,rfl⟩) (best _ fw)
    rw [area_lift,area_lift,Rat.cast_inj] at same
    refine ⟨T,?_,rfl⟩; simp only [maximizers,eq,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨List.mem_flatMap.mpr ⟨(l,r),mem_slabs.mpr ⟨ml,mr,lt⟩,m⟩,same⟩

end Cslib.Algorithms.Lean.EmptyRectangle
