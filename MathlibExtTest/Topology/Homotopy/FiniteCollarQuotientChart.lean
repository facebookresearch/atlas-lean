/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.Topology.Homotopy.FiniteCollarScalar
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Order.Lattice

/-! A reduced orbit collar has an inside chart and a ray chart. A ray of
coordinate zero represents its foot, not a choice of normal direction there. -/

noncomputable section

open Topology

namespace FiniteCollarQuotientChart

open FiniteCollarScalar

abbrev UnitI := Set.Icc (0 : ℝ) 1

def zero : UnitI := ⟨0, le_rfl, zero_le_one⟩
def one : UnitI := ⟨1, zero_le_one, le_rfl⟩

def update (p : UnitI × UnitI) : UnitI × UnitI :=
  let h := unit_square_bounds p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2
  (⟨sOut p.1.1 p.2.1, h.1⟩, ⟨tOut p.1.1 p.2.1, h.2⟩)

private theorem continuous_update : Continuous update := by
  have hs : Continuous (fun p : UnitI × UnitI => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : UnitI × UnitI => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hone : Continuous (fun _ : UnitI × UnitI => (1 : ℝ)) := continuous_const
  have hspace : Continuous (fun p : UnitI × UnitI => sOut p.1.1 p.2.1) :=
    hs.sub (hs.min (ht.min (hone.sub hs)))
  have htime : Continuous (fun p : UnitI × UnitI => tOut p.1.1 p.2.1) :=
    continuous_const.max (ht.sub (continuous_const.mul hs))
  exact (hspace.subtype_mk _).prodMk (htime.subtype_mk _)

private theorem update_inside (t : UnitI) : update (zero, t) = (zero, t) := by
  have h := fixes_inside_face t.2.1
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private theorem update_time_zero (s : UnitI) : update (s, zero) = (s, zero) := by
  have h := fixes_time_zero s.2.1 s.2.2
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private theorem update_exterior (t : UnitI) : update (one, t) = (one, zero) := by
  have h := agrees_with_exterior t.2.1 t.2.2
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private theorem update_lands (p : UnitI × UnitI) :
    (update p).2 = zero ∨ (update p).1 = zero := by
  by_cases h : (update p).2 = zero
  · exact Or.inl h
  · have ht : 0 < tOut p.1.1 p.2.1 := by
      refine lt_of_le_of_ne (le_max_left _ _) ?_
      exact fun he => h (Subtype.ext he.symm)
    exact Or.inr (Subtype.ext (sOut_eq_zero_of_tOut_pos p.1.2.1 p.2.2.2 ht))

abbrev Raw (S D : Type*) := (S × UnitI) ⊕ (D × (UnitI × UnitI))

def inside {S D : Type*} (x : S) (t : UnitI) : Raw S D := Sum.inl (x, t)
def ray {S D : Type*} (z : D) (s t : UnitI) : Raw S D := Sum.inr (z, (s, t))

/-- The identifications are the feet of rays, the actual swap, and the
entire basepoint line. The seam does not identify different feet. -/
inductive Step {S D : Type*} (foot : D → S) (swapS : S ≃ S) (swapD : D ≃ D) (base : S) :
    Raw S D → Raw S D → Prop where
  | seam (z : D) (t : UnitI) : Step foot swapS swapD base (ray z zero t) (inside (foot z) t)
  | swap_inside (x : S) (t : UnitI) :
      Step foot swapS swapD base (inside x t) (inside (swapS x) t)
  | swap_ray (z : D) (s t : UnitI) :
      Step foot swapS swapD base (ray z s t) (ray (swapD z) s t)
  | base_line (t : UnitI) : Step foot swapS swapD base (inside base t) (inside base zero)

/-- A chosen quotient of the collar prism, including time. Away from the
basepoint line, the seam and swap keep the time coordinate. At positive collar
coordinate the ray label is retained up to swap; at coordinate zero only the
foot is retained. Exactly the basepoint line, including its seam copies, has
all times identified. -/
structure Chart (S D Y : Type*) [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y] where
  foot : D → S
  swapS : S ≃ S
  swapD : D ≃ D
  involutiveS : Function.Involutive swapS
  involutiveD : Function.Involutive swapD
  foot_swap : ∀ z, foot (swapD z) = swapS (foot z)
  base : S
  base_fixed : swapS base = base
  project : Raw S D → Y
  quotient : IsQuotientMap project
  fibres : ∀ x y, project x = project y ↔ Relation.EqvGen (Step foot swapS swapD base) x y

private def rawMap {S D : Type*} : Raw S D → Raw S D
  | .inl p => .inl p
  | .inr (z, p) => .inr (z, update p)

private theorem continuous_rawMap {S D : Type*} [TopologicalSpace S] [TopologicalSpace D] :
    Continuous (rawMap : Raw S D → Raw S D) := by
  apply continuous_sum_dom.mpr
  exact ⟨continuous_inl,
    continuous_inr.comp (continuous_fst.prodMk (continuous_update.comp continuous_snd))⟩

private theorem eq_of_generated {X W : Type*} {rel : X → X → Prop} (f : X → W)
    (preserve : ∀ {x y}, rel x y → f x = f y) {x y : X} (h : Relation.EqvGen rel x y) :
    f x = f y := by
  induction h with
  | rel _ _ h => exact preserve h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

namespace Chart

variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  (chart : Chart S D Y)

private theorem respects_step {x y : Raw S D}
    (h : Step chart.foot chart.swapS chart.swapD chart.base x y) :
    chart.project (rawMap x) = chart.project (rawMap y) := by
  cases h with
  | seam z t =>
      simpa only [ray, inside, rawMap, update_inside] using
        (chart.fibres _ _).mpr (Relation.EqvGen.rel _ _
          (Step.seam (foot := chart.foot) (swapS := chart.swapS) (swapD := chart.swapD)
            (base := chart.base) z t))
  | swap_inside x t =>
      exact (chart.fibres _ _).mpr (Relation.EqvGen.rel _ _ (Step.swap_inside x t))
  | swap_ray z s t =>
      exact (chart.fibres _ _).mpr (Relation.EqvGen.rel _ _
        (Step.swap_ray z (update (s, t)).1 (update (s, t)).2))
  | base_line t =>
      exact (chart.fibres _ _).mpr (Relation.EqvGen.rel _ _ (Step.base_line t))

/-- Descend without a continuous choice of ray or orbit representative. -/
def retract (y : Y) : Y :=
  chart.project (rawMap (Classical.choose (chart.quotient.surjective y)))

theorem retract_project (x : Raw S D) :
    chart.retract (chart.project x) = chart.project (rawMap x) := by
  let x' := Classical.choose (chart.quotient.surjective (chart.project x))
  have hx : chart.project x' = chart.project x :=
    Classical.choose_spec (chart.quotient.surjective (chart.project x))
  exact eq_of_generated (chart.project ∘ rawMap) chart.respects_step ((chart.fibres _ _).mp hx)

theorem continuous_retract : Continuous chart.retract := by
  have h : chart.retract ∘ chart.project = chart.project ∘ rawMap :=
    funext chart.retract_project
  apply chart.quotient.continuous_iff.mpr
  rw [h]
  exact chart.quotient.continuous.comp continuous_rawMap

theorem retract_inside (x : S) (t : UnitI) :
    chart.retract (chart.project (inside x t)) = chart.project (inside x t) :=
  chart.retract_project _

theorem retract_time_zero (z : D) (s : UnitI) :
    chart.retract (chart.project (ray z s zero)) = chart.project (ray z s zero) := by
  rw [chart.retract_project]
  simp only [ray, rawMap, update_time_zero]

theorem retract_outer_face (z : D) (t : UnitI) :
    chart.retract (chart.project (ray z one t)) = chart.project (ray z one zero) := by
  rw [chart.retract_project]
  simp only [ray, rawMap, update_exterior]

/-- Every output lies on the inside cylinder or on literal time zero. -/
theorem retract_lands (y : Y) :
    (∃ x t, chart.retract y = chart.project (inside x t)) ∨
      ∃ z s, chart.retract y = chart.project (ray z s zero) := by
  obtain ⟨x, rfl⟩ := chart.quotient.surjective y
  rw [chart.retract_project]
  rcases x with ⟨x, t⟩ | ⟨z, p⟩
  · exact Or.inl ⟨x, t, rfl⟩
  · rcases update_lands p with ht | hs
    · exact Or.inr ⟨z, (update p).1, congrArg (fun t => chart.project (ray z (update p).1 t)) ht⟩
    · refine Or.inl ⟨chart.foot z, (update p).2, ?_⟩
      change chart.project (ray z (update p).1 (update p).2) = _
      rw [hs]
      exact (chart.fibres _ _).mpr (Relation.EqvGen.rel _ _ (Step.seam z (update p).2))

def relativeFace : Set Y :=
  {y | (∃ x t, y = chart.project (inside x t)) ∨ ∃ z s, y = chart.project (ray z s zero)}

/-- The same map with codomain the relative cylinder. -/
def retractToFace (y : Y) : chart.relativeFace := ⟨chart.retract y, chart.retract_lands y⟩

theorem continuous_retractToFace : Continuous chart.retractToFace :=
  chart.continuous_retract.subtype_mk _

theorem retractToFace_fixes (y : chart.relativeFace) : chart.retractToFace y.1 = y := by
  apply Subtype.ext
  change chart.retract y.1 = y.1
  rcases y.2 with ⟨x, t, h⟩ | ⟨z, s, h⟩
  · rw [h, chart.retract_inside]
  · rw [h, chart.retract_time_zero]

/-- Form the actual point-set latch using only the specified lower identifications. -/
def LowerPair {B L R : Type*} (dL : B → L) (dR : B → R) (x y : L ⊕ R) : Prop :=
  ∃ b, x = Sum.inl (dL b) ∧ y = Sum.inr (dR b)

/-- A left point outside the chosen root has a distinct tagged copy in the latch. -/
theorem latch_copies_ne {B L R : Type*} (dL : B → L) (dR : B → R) {x : L} {y : R}
    (outside : ∀ b, dL b ≠ x) :
    (Quot.mk (LowerPair dL dR) (Sum.inl x)) ≠ Quot.mk (LowerPair dL dR) (Sum.inr y) := by
  classical
  let mark (z : L ⊕ R) : Bool := if z = Sum.inl x then true else false
  let descend : Quot (LowerPair dL dR) → Bool := Quot.lift mark (by
    intro u v h
    obtain ⟨b, rfl, rfl⟩ := h
    have hn : Sum.inl (dL b) ≠ (Sum.inl x : L ⊕ R) :=
      fun he => outside b (Sum.inl.inj he)
    simp [mark, hn])
  intro h
  have he := congrArg descend h
  change mark (Sum.inl x) = mark (Sum.inr y) at he
  simp [mark] at he

/-- Read both labelled upper legs over the full time interval. -/
theorem rail_readbacks {L R : Type*} (uL : L → S) (uR : R → S) :
    (∀ x t, chart.retract (chart.project (inside (uL x) t)) = chart.project (inside (uL x) t)) ∧
    (∀ y t, chart.retract (chart.project (inside (uR y) t)) = chart.project (inside (uR y) t)) :=
  ⟨fun x t => chart.retract_inside (uL x) t, fun y t => chart.retract_inside (uR y) t⟩

/-- The two chosen lower legs have the same restriction on the inside cylinder. -/
theorem root_readback {B L R : Type*} (dL : B → L) (dR : B → R) (uL : L → S) (uR : R → S)
    (root : ∀ b, uL (dL b) = uR (dR b)) (b : B) (t : UnitI) :
    chart.retract (chart.project (inside (uL (dL b)) t)) = chart.project (inside (uR (dR b)) t) :=
  (chart.retract_inside (uL (dL b)) t).trans
    (congrArg (fun x => chart.project (inside x t)) (root b))

/-- The two tagged latch points can be distinct even though their two ray
inputs at the fixed crossing give the same output under the collar. -/
theorem fixed_crossing {B L R : Type*} (dL : B → L) (dR : B → R) (uL : L → S) (uR : R → S)
    (x : L) (exchange : L ≃ R) (z : D) (t : UnitI) (outside : ∀ b, dL b ≠ x)
    (leftFoot : chart.foot z = uL x)
    (crossed : uR (exchange x) = chart.swapS (uL x))
    (fixed : chart.swapS (chart.foot z) = chart.foot z) :
    Quot.mk (LowerPair dL dR) (Sum.inl x) ≠ Quot.mk (LowerPair dL dR) (Sum.inr (exchange x)) ∧
    chart.retract (chart.project (ray z zero t)) = chart.project (inside (uL x) t) ∧
    chart.retract (chart.project (ray (chart.swapD z) zero t)) =
      chart.project (inside (uR (exchange x)) t) ∧
    chart.project (inside (uL x) t) = chart.project (inside (uR (exchange x)) t) := by
  have seam (w : D) : chart.project (ray w zero t) = chart.project (inside (chart.foot w) t) :=
    (chart.fibres _ _).mpr (Relation.EqvGen.rel _ _ (Step.seam w t))
  refine ⟨latch_copies_ne dL dR outside, ?_, ?_, ?_⟩
  · rw [seam, chart.retract_inside, leftFoot]
  · rw [seam, chart.retract_inside, chart.foot_swap, leftFoot, crossed]
  · rw [crossed, ← leftFoot, fixed]

/-- Nonbasepoint fibres retain time; only the reduced basepoint forgets it. -/
def timeTag (x : Raw S D) : Option UnitI := by
  classical
  exact match x with
  | .inl (point, time) => if point = chart.base then none else some time
  | .inr (label, (s, time)) =>
      if s = zero ∧ chart.foot label = chart.base then none else some time

theorem timeTag_eq_of_project_eq {x y : Raw S D} (h : chart.project x = chart.project y) :
    chart.timeTag x = chart.timeTag y := by
  classical
  have swap_eq_base (point : S) : chart.swapS point = chart.base ↔ point = chart.base := by
    constructor
    · intro he
      exact chart.swapS.injective (he.trans chart.base_fixed.symm)
    · rintro rfl
      exact chart.base_fixed
  apply eq_of_generated chart.timeTag _ ((chart.fibres x y).mp h)
  intro left right step
  cases step with
  | seam z t => simp [timeTag, ray, inside]
  | swap_inside x t => simp [timeTag, inside, swap_eq_base]
  | swap_ray z s t => simp [timeTag, ray, chart.foot_swap, swap_eq_base]
  | base_line t => simp [timeTag, inside]

/-- Positive-radius rays over the basepoint foot do not themselves collapse. -/
theorem project_eq_base_iff_timeTag_none (x : Raw S D) :
    chart.project x = chart.project (inside chart.base zero) ↔ chart.timeTag x = none := by
  classical
  constructor
  · intro h
    simpa [timeTag, inside] using chart.timeTag_eq_of_project_eq h
  · intro h
    cases x with
    | inl value =>
        obtain ⟨point, time⟩ := value
        by_cases hp : point = chart.base
        · subst point
          exact (chart.fibres _ _).mpr (Relation.EqvGen.rel _ _ (Step.base_line time))
        · simp [timeTag, hp] at h
    | inr value =>
        obtain ⟨label, s, time⟩ := value
        by_cases hs : s = zero ∧ chart.foot label = chart.base
        · obtain ⟨rfl, hfoot⟩ := hs
          have seam : chart.project (ray label zero time) =
              chart.project (inside (chart.foot label) time) :=
            (chart.fibres _ _).mpr (Relation.EqvGen.rel _ _ (Step.seam label time))
          have baseLine : chart.project (inside chart.base time) =
              chart.project (inside chart.base zero) :=
            (chart.fibres _ _).mpr (Relation.EqvGen.rel _ _ (Step.base_line time))
          rw [hfoot] at seam
          exact seam.trans baseLine
        · simp [timeTag, hs] at h

/-- A nonbasepoint inside class cannot become the reduced basepoint, even if it is fixed. -/
theorem inside_survives {x : S} (t : UnitI) (not_base : x ≠ chart.base) :
    chart.project (inside x t) ≠ chart.project (inside chart.base zero) := by
  classical
  intro h
  have ht := (chart.project_eq_base_iff_timeTag_none (inside x t)).mp h
  simp [timeTag, inside, not_base] at ht

/-- Two surviving inside inputs can be identified only at the same time. -/
theorem inside_time_eq_of_project_eq {x y : S} {t u : UnitI}
    (hx : x ≠ chart.base) (hy : y ≠ chart.base)
    (h : chart.project (inside x t) = chart.project (inside y u)) : t = u := by
  classical
  have ht := chart.timeTag_eq_of_project_eq h
  have ht' : some t = some u := by simpa [timeTag, inside, hx, hy] using ht
  exact Option.some.inj ht'

end Chart

end FiniteCollarQuotientChart
