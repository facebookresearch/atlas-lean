/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Topology.Constructions

namespace OpenProblem30002424

universe u v

/-- The product topology on the full shift whose alphabet has the discrete topology. -/
@[reducible]
def fullShiftTopology (Γ : Type u) (A : Type v) : TopologicalSpace (Γ → A) :=
  @Pi.topologicalSpace Γ (fun _ ↦ A) (fun _ ↦ (⊥ : TopologicalSpace A))

/-- The usual left shift: `g` acts by precomposition with left multiplication by `g⁻¹`. -/
def leftShift {Γ : Type u} {A : Type v} [Group Γ]
    (g : Γ) (x : Γ → A) : Γ → A :=
  fun h ↦ x (g⁻¹ * h)

/-- Continuity for the product of discrete copies of the alphabet. -/
def ContinuousFullShift {Γ : Type u} {A : Type v}
    (F : (Γ → A) → (Γ → A)) : Prop :=
  @Continuous (Γ → A) (Γ → A)
    (fullShiftTopology Γ A) (fullShiftTopology Γ A) F

/-- Equivariance for the usual left shift action. -/
def LeftShiftEquivariant {Γ : Type u} {A : Type v} [Group Γ]
    (F : (Γ → A) → (Γ → A)) : Prop :=
  ∀ (g : Γ) (x : Γ → A), F (leftShift g x) = leftShift g (F x)

/-- A group is surjunctive when every continuous, injective, left-shift-equivariant
self-map of every full shift over a finite alphabet is surjective. -/
def Surjunctive (Γ : Type u) [Group Γ] : Prop :=
  ∀ (A : Type v) [Finite A] (F : (Γ → A) → (Γ → A)),
    ContinuousFullShift F →
      Function.Injective F → LeftShiftEquivariant F → Function.Surjective F

/-- Direct finiteness is the implication `xy = 1 → yx = 1`. -/
def DirectlyFinite (R : Type v) [MulOneClass R] : Prop :=
  ∀ x y : R, x * y = 1 → y * x = 1

/-- Kaplansky direct finiteness for the group algebra over every field. -/
def KaplanskyDirectFinite (Γ : Type u) [Group Γ] : Prop :=
  ∀ (K : Type v) [Field K], DirectlyFinite (MonoidAlgebra K Γ)

/-- Gottschalk's question, together with its implication to Kaplansky direct finiteness. -/
def statement : Prop :=
  (∀ (Γ : Type u) [Group Γ] [Countable Γ], Surjunctive.{u, v} Γ) ∧
      (∀ (Γ : Type u) [Group Γ] [Countable Γ],
        Surjunctive.{u, v} Γ → KaplanskyDirectFinite.{u, v} Γ)

end OpenProblem30002424
