/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.PinchedDiskBoundary

noncomputable section
open Function Set Topology PinchedDisk
namespace PinchedDiskTest
local notation "Disk" => (Metric.closedBall (0 : ℂ) 1)

variable (m : Marks) {Y : Type*} [TopologicalSpace Y]

example : T2Space m.Space := m.hausdorff
example : m.proj (rimPoint m.first) = m.proj (rimPoint m.second) :=
  m.identified_base.1.symm.trans m.identified_base.2
example (z : m.Space) : z ∈ m.rim ↔ ∃ p : Disk, ‖p.val‖ = 1 ∧ m.proj p = z := m.rim_iff z
example : m.Boundary ≃ₜ Marks.Rose := m.boundaryRose
example (t : unitInterval) : (m.boundaryRose (m.arc true t)).val = (0, (t.val : UnitAddCircle)) :=
  (m.boundary_coordinates t).2
example (x : m.Boundary) : ∃ i : Bool, ∃ t : unitInterval, m.arc i t = x := m.arcs_cover x
example (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) : m.arc false t ≠ m.arc true t := by
  intro e; exact ((m.arcs_meet t t).mp e).1.elim h₀ h₁
example (f : C(m.Boundary, Y)) : (∃ F : C(m.Space, Y), ∀ x : m.Boundary, F x.val = f x) ↔
    ((m.arc false).map f.continuous).Homotopic ((m.arc true).map f.continuous) := m.extension_iff f
example (y : Y) : m.Extends (ContinuousMap.const m.Boundary y) :=
  ⟨ContinuousMap.const m.Space y, fun _ ↦ rfl⟩
example : ¬m.Extends (ContinuousMap.id m.Boundary) := m.no_retraction
example (f : C(m.Boundary, UnitAddCircle)) : m.Extends f ↔
    AddCircle.windingNumber (FundamentalGroup.fromPath (.mk ((m.arc false).map f.continuous))) =
      AddCircle.windingNumber (FundamentalGroup.fromPath (.mk ((m.arc true).map f.continuous))) :=
  m.winding_criterion f
example : IsEmbedding m.chordCircle := m.chord_embedding
example : m.time.comp m.chordCircle = ContinuousMap.id UnitAddCircle := m.retracts
example (z : UnitAddCircle) (r : unitInterval) : m.straighten (r, m.chordCircle z) =
    m.chordCircle z := m.fixed_circle r z
example (t : unitInterval) : ∃ z : Disk, m.chordCircle ((t.val : ℝ) : UnitAddCircle) = m.proj z ∧
    z.val = (1 - (t.val : ℂ)) * m.first.val + (t.val : ℂ) * m.second.val := m.chord_segment t

example (i : Bool) : m.originalArc i 0 = rimPoint m.first := (m.originalArc i).source
example (i : Bool) : m.originalArc i 1 = rimPoint m.second := (m.originalArc i).target
example (i : Bool) (t : unitInterval) : m.proj (m.originalArc i t) = (m.arc i t).val :=
  (m.original_arc_at i t).2

end PinchedDiskTest
