/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.CompassConstruction

/-! # Tests for finite histories of legal compass-only moves -/

noncomputable section

namespace EuclideanGeometry.CompassConstruction.Tests

-- The chosen radius reaches the second marked point, and the center is the first one.
example (c p : Plane) : p ∈ (through c p : Set Plane) := by
  show dist p c = dist c p
  exact dist_comm p c

example (c p : Plane) : (through c p).center = c := rfl

-- A draw makes the chosen circle available but leaves the marked points unchanged.
example (a b : Plane) (hne : a ≠ b) :
    ∃ C, Reachable ({a, b} : Set Plane) C ∧ C.points = {a, b} ∧ through a b ∈ C.circles := by
  let start := Configuration.initial ({a, b} : Set Plane)
  let next := { start with circles := insert (through a b) start.circles }
  have ha : a ∈ start.points := by simp [start, Configuration.initial]
  have hb : b ∈ start.points := by simp [start, Configuration.initial]
  exact ⟨next, Relation.ReflTransGen.single (Step.draw start a b ha hb hne), rfl,
    Set.mem_insert _ _⟩

-- From a singleton seed one cannot draw a positive-radius circle or mark an intersection.
example (p : Plane) (D : Configuration) : ¬ Step (Configuration.initial {p}) D := by
  intro h
  cases h with
  | draw c q hc hq hne =>
    have hc' : c = p := Set.mem_singleton_iff.mp hc
    have hq' : q = p := Set.mem_singleton_iff.mp hq
    exact hne (hc'.trans hq'.symm)
  | mark c _ _ hc _ _ _ _ =>
    exact Set.notMem_empty c hc

-- A point in a singleton intersection can be marked after the two draws.
-- This checks the actual step history, not just membership in the geometric intersection.
example (S : Set Plane) (a b c d p : Plane) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (hab : a ≠ b) (hcd : c ≠ d)
    (hne : through a b ≠ through c d)
    (hi : ((through a b : Set Plane) ∩ (through c d : Set Plane)) = {p}) :
    Constructible S p := by
  let C₀ := Configuration.initial S
  let C₁ := { C₀ with circles := insert (through a b) C₀.circles }
  let C₂ := { C₁ with circles := insert (through c d) C₁.circles }
  let C₃ := { C₂ with points := insert p C₂.points }
  have h₁ : Step C₀ C₁ := Step.draw C₀ a b ha hb hab
  have h₂ : Step C₁ C₂ := Step.draw C₁ c d hc hd hcd
  have hleft : through a b ∈ C₂.circles := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hright : through c d ∈ C₂.circles := Set.mem_insert _ _
  have hf : ((through a b : Set Plane) ∩ (through c d : Set Plane)).Finite := by
    rw [hi]
    exact Set.finite_singleton p
  have hp : p ∈ ((through a b : Set Plane) ∩ (through c d : Set Plane)) := by
    rw [hi]
    exact Set.mem_singleton p
  have h₃ : Step C₂ C₃ := Step.mark C₂ (through a b) (through c d) p hleft hright hne hf hp
  exact ⟨C₃, ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃, Set.mem_insert _ _⟩

-- Merely having a single drawn circle never permits a new point to be marked.
example (C D : Configuration) (c : Sphere Plane) (hc : C.circles = {c})
    (h : Step C D) : D.points = C.points := by
  cases h with
  | draw => rfl
  | mark a b _ ha hb hne _ _ =>
    have ha' : a = c := Set.mem_singleton_iff.mp (hc ▸ ha)
    have hb' : b = c := Set.mem_singleton_iff.mp (hc ▸ hb)
    exact (hne (ha'.trans hb'.symm)).elim

end EuclideanGeometry.CompassConstruction.Tests
