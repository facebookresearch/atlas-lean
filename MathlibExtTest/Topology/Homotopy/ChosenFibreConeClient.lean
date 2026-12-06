/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.Topology.Homotopy.ChosenEvaluatedFibre
import MathlibExtTest.Topology.Homotopy.FiniteCollarConeFixture

/-! The cone's nonbasepoint crossing realizes the fixed-target swap branch of the
chosen orbit-fibre formula, but not its same-boundary graph branch. -/

noncomputable section

set_option autoImplicit false

open ChosenEvaluatedFibre FiniteCollarQuotientChart FiniteCollarConeFixture

namespace ChosenFibreConeClient

private def crossing : Bool := chart.foot false

private def before : Latch → Bool :=
  Quot.lift (fun tagged : Bool ⊕ Bool => tagged.elim id id) (by
    intro _ _ h
    obtain ⟨b, rfl, rfl⟩ := h
    rfl)

private theorem before_swap (a : Latch) : before (latchSwap a) = before a := by
  refine Quot.inductionOn a ?_
  intro v
  cases v <;> rfl

private theorem latch_swap_involutive : Function.Involutive latchSwap := by
  intro a
  refine Quot.inductionOn a ?_
  intro v
  cases v <;> rfl

private abbrev SwapStep (a b : Latch) : Prop := b = latchSwap a

private abbrev OrbitLatch := Quot SwapStep

private def projectOrbit : Latch → OrbitLatch := Quot.mk SwapStep

private theorem orbit_path {a b : Latch} (path : Relation.EqvGen SwapStep a b) :
    a = b ∨ latchSwap a = b := by
  induction path with
  | rel _ _ h => exact Or.inr h.symm
  | refl _ => exact Or.inl rfl
  | symm a _ _ ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr ((congrArg latchSwap h).symm.trans (latch_swap_involutive a))
  | trans a _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with h | h <;> rcases ih₂ with k | k
    · exact Or.inl (h.trans k)
    · exact Or.inr ((congrArg latchSwap h).trans k)
    · exact Or.inr (h.trans k)
    · exact Or.inl ((latch_swap_involutive a).symm.trans ((congrArg latchSwap h).trans k))

private theorem latch_orbit_spec : OrbitProjectionSpec latchSwap projectOrbit := by
  refine ⟨Quot.mk_surjective, ?_⟩
  intro a b
  constructor
  · intro h
    exact orbit_path (Quot.eqvGen_exact h)
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h.symm

/-- The target projection is the original cone projection restricted to the two
inside vertices, read at radius and time zero. -/
private def vertexImage (b : Bool) : Prism := project (inside b zero)

private abbrev VertexImage := {p : Prism // ∃ b : Bool, vertexImage b = p}

private def projectVertex (b : Bool) : VertexImage := ⟨vertexImage b, b, rfl⟩

private theorem vertex_image_injective : Function.Injective vertexImage := by
  intro x y h
  cases x <;> cases y
  · rfl
  · exact False.elim (crossing_ne_basepoint zero zero h.symm)
  · exact False.elim (crossing_ne_basepoint zero zero h)
  · rfl

private theorem vertex_orbit_spec : OrbitProjectionSpec chart.swapS projectVertex := by
  refine ⟨?_, ?_⟩
  · intro p
    obtain ⟨b, hb⟩ := p.property
    exact ⟨b, Subtype.ext hb⟩
  · intro x y
    constructor
    · intro h
      exact Or.inl (vertex_image_injective (congrArg (fun p : VertexImage => p.1) h))
    · rintro (rfl | h)
      · rfl
      · change x = y at h
        exact congrArg projectVertex h

private def after : OrbitLatch → VertexImage :=
  Quot.lift (fun a => projectVertex (before a)) (by
    intro a b h
    change b = latchSwap a at h
    exact (congrArg projectVertex ((congrArg before h).trans (before_swap a))).symm)

private def chosen : Comparison Bool Bool Latch Bool OrbitLatch VertexImage where
  latchL := leftCopy
  latchR := rightCopy
  upperL := id
  upperR := id
  weighted := before
  swapA := latchSwap
  swapZ := chart.swapS
  crossed := Equiv.refl Bool
  projectA := projectOrbit
  projectZ := projectVertex
  outgoing := after
  left_upper := fun _ => rfl
  right_upper := fun _ => rfl
  left_crossed := fun _ => rfl
  right_crossed := fun _ => rfl
  equivariant := before_swap
  project_square := fun _ => rfl

private theorem lower_readback :
    chosen.LowerReadback lowerLeft lowerRight (fun b => leftCopy (lowerLeft b)) :=
  ⟨fun _ => rfl, fun b => (lower_copies_glued b).symm⟩

private theorem attach_eq_mk (v : Bool ⊕ Bool) :
    chosen.attach v = Quot.mk (Chart.LowerPair lowerLeft lowerRight) v := by
  cases v <;> rfl

private theorem finite_latch : LatchHypotheses lowerLeft lowerRight chosen.attach := by
  refine ⟨?_, ?_⟩
  · intro a
    obtain ⟨v, hv⟩ := Quot.exists_rep a
    exact ⟨v, (attach_eq_mk v).trans hv⟩
  · intro v w h
    rw [attach_eq_mk v, attach_eq_mk w] at h
    exact Quot.eqvGen_exact h

/-- The two actual tags enter the same nonbasepoint output through the fixed-swap
branch of `Comparison.orbit_fibre`, not through a lower-boundary path. -/
theorem fixed_crossing_uses_swap :
    crossing ≠ chart.base ∧
    before (leftCopy true) = crossing ∧ before (rightCopy true) = crossing ∧
    leftCopy true ≠ rightCopy true ∧
    ¬ GraphEq lowerLeft lowerRight (.inl true) (.inr true) ∧
    projectOrbit (leftCopy true) = projectOrbit (rightCopy true) ∧
    (after (projectOrbit (leftCopy true))).1 = project (inside crossing zero) ∧
    (after (projectOrbit (rightCopy true))).1 = project (inside crossing zero) ∧
    (chart.swapS crossing = crossing ∧
      GraphEq lowerLeft lowerRight (swapTag chosen.crossed (.inl true)) (.inr true)) := by
  have different : leftCopy true ≠ rightCopy true :=
    Chart.latch_copies_ne lowerLeft lowerRight (fun _ => Bool.false_ne_true)
  have noPath : ¬ GraphEq lowerLeft lowerRight (.inl true) (.inr true) :=
    fun path => different
      (graph_sound lowerLeft lowerRight chosen.attach
        (chosen.lower_glue lowerLeft lowerRight lower_readback) path)
  have sameOrbit : projectOrbit (leftCopy true) = projectOrbit (rightCopy true) :=
    Quot.sound crossing_copies_exchanged.symm
  have fibre := chosen.orbit_fibre lowerLeft lowerRight lower_readback finite_latch
    latch_orbit_spec vertex_orbit_spec crossing
  have branches := (fibre.2 (.inl true) (.inr true) rfl rfl).mp sameOrbit
  exact ⟨fun h => Bool.false_ne_true h.symm, rfl, rfl, different, noPath, sameOrbit,
    rfl, rfl, branches.resolve_left noPath⟩

end ChosenFibreConeClient
