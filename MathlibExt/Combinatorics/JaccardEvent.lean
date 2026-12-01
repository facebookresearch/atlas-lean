/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.JaccardLattice
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Weighted Jaccard metric on nonempty clopen events

For a finite measure positive on nonempty open sets, unequal clopen events differ on
an open set of positive mass. Thus weighted Jaccard distance separates actual events,
not merely their almost-everywhere equivalence classes.
-/

@[expose] public section

open Set TopologicalSpace MeasureTheory

namespace JaccardLattice

/-- The Jaccard triangle inequality still holds for a nonnegative monotone modular valuation
when the three unions in the denominators have positive mass. In particular no positive
mass is required at the bottom element. -/
theorem jaccardDist_triangle_of_pos_unions {L : Type*} [Lattice L] {f : L → ℝ}
    (hm : IsModularValuation f) (hmono : Monotone f) (hn : ∀ x, 0 ≤ f x)
    (x y z : L) (hxy : 0 < f (x ⊔ y)) (hyz : 0 < f (y ⊔ z)) (hxz : 0 < f (x ⊔ z)) :
    jaccardDist f x z ≤ jaccardDist f x y + jaccardDist f y z := by
  let d := fun (u v : L) (e : ℝ) => jaccardDist (fun a => f a + e) u v
  have hd (u v : L) (h : 0 < f (u ⊔ v)) : ContinuousAt (d u v) 0 := by
    unfold d jaccardDist
    fun_prop (disch := simpa using h.ne')
  have hlim (u v : L) (h : 0 < f (u ⊔ v)) :
      Filter.Tendsto (d u v) (nhdsWithin 0 (Ioi 0)) (nhds (jaccardDist f u v)) := by
    simpa [d] using (hd u v h).continuousWithinAt (s := Ioi 0) |>.tendsto
  apply le_of_tendsto_of_tendsto (hlim x z hxz) ((hlim x y hxy).add (hlim y z hyz))
  filter_upwards [self_mem_nhdsWithin] with e he
  exact jaccardDist_triangle (f := fun a => f a + e)
    (fun a b => by linarith [hm a b]) (fun a b hab => add_le_add_left (hmono hab) _)
    (fun a => add_pos_of_nonneg_of_pos (hn a) he) x z y

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A nonempty clopen event, with the measure recorded in the type to select its metric. -/
def Event (_μ : Measure X) := {s : Clopens X // (s : Set X).Nonempty}

namespace Event

variable {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- The underlying event in the sample space. -/
def carrier (s : Event μ) : Set X := s.val

private theorem pos (s : Event μ) : 0 < μ.real s.carrier :=
  ENNReal.toReal_pos (s.val.isOpen.measure_pos μ s.property).ne' (measure_ne_top _ _)

private theorem union_pos (s t : Event μ) : 0 < μ.real (s.carrier ∪ t.carrier) :=
  s.pos.trans_le (measureReal_mono subset_union_left)

variable [OpensMeasurableSpace X]

private theorem triangle (s t u : Event μ) :
    jaccardDist (fun a : Clopens X => μ.real a) s.val u.val ≤
      jaccardDist (fun a : Clopens X => μ.real a) s.val t.val +
      jaccardDist (fun a : Clopens X => μ.real a) t.val u.val := by
  apply jaccardDist_triangle_of_pos_unions (f := fun a : Clopens X => μ.real a) _
    (fun _ _ h => measureReal_mono h) (fun _ => measureReal_nonneg) s.val t.val u.val
    (s.union_pos t) (t.union_pos u) (s.union_pos u)
  exact fun a b => (measureReal_union_add_inter (μ := μ) (s := (a : Set X))
    b.isOpen.measurableSet).symm

private theorem eq_of_mass (s t : Event μ)
    (h : μ.real (s.carrier ∩ t.carrier) = μ.real (s.carrier ∪ t.carrier)) : s = t := by
  let a := s.carrier ∪ t.carrier
  let b := s.carrier ∩ t.carrier
  have hb : IsClopen b := s.val.isClopen.inter t.val.isClopen
  have ha : IsClopen a := s.val.isClopen.union t.val.isClopen
  have hba : b ⊆ a := inter_subset_left.trans subset_union_left
  have hz : μ.real (a \ b) = 0 := by rw [measureReal_sdiff hba hb.isOpen.measurableSet, h, sub_self]
  have he := (ha.diff hb).isOpen.eq_empty_of_measure_zero (μ := μ)
    ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top _ _))
  apply Subtype.ext
  apply Clopens.ext
  have hab := sdiff_eq_empty.mp he
  exact Subset.antisymm (subset_union_left.trans (hab.trans inter_subset_right))
    (subset_union_right.trans (hab.trans inter_subset_left))

noncomputable instance : MetricSpace (Event μ) where
  dist s t := jaccardDist (fun a : Clopens X => μ.real a) s.val t.val
  dist_self s := by
    simp only [jaccardDist, inf_idem, sup_idem]
    exact sub_eq_zero.mpr (div_self s.pos.ne').symm
  dist_comm s t := by simp only [jaccardDist, inf_comm s.val t.val, sup_comm s.val t.val]
  dist_triangle s t u := by exact triangle s t u
  eq_of_dist_eq_zero {s t} h := by
    apply eq_of_mass
    change 1 - μ.real (s.carrier ∩ t.carrier) / μ.real (s.carrier ∪ t.carrier) = 0 at h
    exact (div_eq_one_iff_eq (s.union_pos t).ne').mp (sub_eq_zero.mp h).symm

/-- For nonempty clopen events under a finite measure positive on nonempty open sets,
distance is one minus the mass of intersection divided by the positive mass of union. -/
theorem dist_eq (s t : Event μ) : dist s t =
    1 - μ.real (s.carrier ∩ t.carrier) / μ.real (s.carrier ∪ t.carrier) := rfl

end Event
end JaccardLattice
