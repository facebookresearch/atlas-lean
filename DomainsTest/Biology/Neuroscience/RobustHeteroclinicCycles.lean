/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.RobustHeteroclinicCycles

@[expose] public section

open NeuralHeteroclinic Set

namespace NeuralHeteroclinicTest

variable {n p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

-- An orbit spanning a prescribed carrier must not be assigned a larger member.
example (I : AffineConstraints n) (P : AffineSubspace ℝ E) (hP : P ∈ I.spaces) :
    I.carrier (P : Set E) = P := by
  have h := I.isLeast_carrier (I.inhabited_space P hP)
  exact le_antisymm (h.2 ⟨hP, Set.Subset.rfl⟩) h.1.2

-- At a translated singleton the constant field q takes its value *in* the singleton but is not
-- tangent to it. Testing membership in the affine space itself would admit this perturbation.
example (q : E) (hq : q ≠ 0) (I : AffineConstraints n)
    (hP : AffineSubspace.mk' q (⊥ : Submodule ℝ E) ∈ I.spaces) :
    ¬ I.Admits (fun _ ↦ q) := by
  intro h
  have ht := h.2.1 _ hP q (AffineSubspace.self_mem_mk' q _)
  exact hq (by simpa only [AffineSubspace.direction_mk', Submodule.mem_bot] using ht)

-- The one-vertex case is not a loophole: a stationary trajectory cannot be a homoclinic loop.
example (C : CycleData n 0) (a : E) (ha : C.edge 0 = {a}) (f : E → E) : ¬ C.IsCycleFor f := by
  intro h
  obtain ⟨γ, _, he, ⟨t, ht⟩, _, _⟩ := (h 0).2
  have hγ (r : ℝ) : γ r = a := by
    apply Set.mem_singleton_iff.mp
    rw [← ha, ← he]
    exact mem_range_self r
  exact ht ((hγ t).trans (hγ 0).symm)

-- A single global dimension count cannot certify even a multi-vertex unconstrained cycle.
example (C : CycleData n p) (f : E → E) : ¬ C.MeetsIndexBound (unconstrained n) f :=
  C.not_meetsIndexBound_of_common_carrier _ _ ⊤ fun i ↦ unconstrained_carrier (C.edge i)

-- On a nonempty test set the base field is inside every positive C¹ ball, but not a zero ball.
example (x : E) (f : E → E) (δ : ℝ) : C1CloseOn {x} δ f f ↔ 0 < δ := by
  simp [C1CloseOn]

end NeuralHeteroclinicTest
