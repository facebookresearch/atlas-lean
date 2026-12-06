/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Computability.Partrec
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace WantedExt.Dynamics.BilliardTablesAndFlows

open Set
open scoped ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A smooth local defining function, positive on the interior, determines the inward normal. -/
def IsInwardUnitNormal (B : Set Plane) (q n : Plane) : Prop :=
  q ∈ frontier B ∧ ‖n‖ = 1 ∧
    ∃ U : Set Plane, IsOpen U ∧ q ∈ U ∧
      ∃ f : Plane → ℝ, ContDiffOn ℝ ∞ f U ∧ f q = 0 ∧
        (∀ x ∈ U, x ∈ B ↔ 0 < f x) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ w : Plane, fderiv ℝ f q w = c * inner ℝ n w

/-- Boundary points at which no smooth local defining function exists. -/
def singularPoints (B : Set Plane) : Set Plane :=
  {q ∈ frontier B | ¬ ∃ n : Plane, IsInwardUnitNormal B q n}

/-- A domain is nonempty, connected and open; its boundary has only finitely many singularities. -/
def IsBilliardTable (B : Set Plane) : Prop :=
  IsOpen B ∧ IsConnected B ∧ Bornology.IsBounded B ∧ (singularPoints B).Finite

/-- Interior position and Euclidean unit velocity. Collision traces are recorded separately. -/
abbrev PhaseSpace (B : Set Plane) := {z : Plane × Plane // z.1 ∈ B ∧ ‖z.2‖ = 1}

/-- A regular path on an open time interval, with outgoing velocity at each collision. -/
structure RegularPath (B : Set Plane) where
  timeDomain : Set ℝ
  open_timeDomain : IsOpen timeDomain
  interval_timeDomain : OrdConnected timeDomain
  position : ℝ → Plane
  velocity : ℝ → Plane
  continuous_position : ContinuousOn position timeDomain
  position_mem : ∀ t ∈ timeDomain, position t ∈ closure B
  unit_speed : ∀ t ∈ timeDomain, ‖velocity t‖ = 1
  avoids_singularities : ∀ t ∈ timeDomain, position t ∉ singularPoints B
  free_flight : ∀ a ∈ timeDomain, ∀ b ∈ timeDomain, a < b →
    (∀ t ∈ Ioo a b, position t ∈ B) →
    position b = position a + (b - a) • velocity a ∧
      ∀ t ∈ Ico a b,
        position t = position a + (t - a) • velocity a ∧ velocity t = velocity a
  collision : ∀ t ∈ timeDomain, position t ∈ frontier B →
    ∃ δ : ℝ, 0 < δ ∧ ∃ incoming outgoing n : Plane,
      ‖incoming‖ = 1 ∧ ‖outgoing‖ = 1 ∧ IsInwardUnitNormal B (position t) n ∧
      outgoing = incoming - (2 * inner ℝ incoming n) • n ∧
      InnerProductGeometry.angle (-incoming) n = InnerProductGeometry.angle outgoing n ∧
      velocity t = outgoing ∧
      (∀ s ∈ timeDomain ∩ Ioo (t - δ) t,
        position s ∈ B ∧ position s = position t + (s - t) • incoming ∧
          velocity s = incoming) ∧
      (∀ s ∈ timeDomain ∩ Ioo t (t + δ),
        position s ∈ B ∧ position s = position t + (s - t) • outgoing ∧
          velocity s = outgoing)

/-- The graph of evolution through regular paths; the interval includes both observation times. -/
def Evolves (B : Set Plane) (t : ℝ) (z z' : PhaseSpace B) : Prop :=
  ∃ γ : RegularPath B, 0 ∈ γ.timeDomain ∧ t ∈ γ.timeDomain ∧
    γ.position 0 = z.val.1 ∧ γ.velocity 0 = z.val.2 ∧
    γ.position t = z'.val.1 ∧ γ.velocity t = z'.val.2

/-- Partial evolution, defined precisely when a regular path connects the two phase states. -/
structure BilliardFlow (B : Set Plane) where
  evolve : ℝ → PhaseSpace B → Part (PhaseSpace B)
  graph : ∀ (t : ℝ) (z z' : PhaseSpace B), z' ∈ evolve t z ↔ Evolves B t z z'
  zero : ∀ z : PhaseSpace B, z ∈ evolve 0 z
  compose : ∀ (s t : ℝ) (z z' z'' : PhaseSpace B),
    z' ∈ evolve s z → z'' ∈ evolve t z' → z'' ∈ evolve (s + t) z
  reverse : ∀ (t : ℝ) (z z' : PhaseSpace B), z' ∈ evolve t z → z ∈ evolve (-t) z'

/-- Periodicity requires a positive return time and equality of both phase coordinates. -/
def IsPeriodic (B : Set Plane) (φ : BilliardFlow B) (z : PhaseSpace B) : Prop :=
  ∃ T : ℝ, 0 < T ∧ z ∈ φ.evolve T z

/-- Rational coordinates encoded by signed numerators and positive natural denominators. -/
noncomputable def rationalApproximation (a : (ℤ × ℕ) × (ℤ × ℕ)) : Plane :=
  WithLp.toLp 2 ![(a.1.1 : ℝ) / (a.1.2 + 1 : ℕ), (a.2.1 : ℝ) / (a.2.2 + 1 : ℕ)]

/-- A total computable sequence gives rational approximations with Euclidean error at most 2⁻ⁿ. -/
def IsComputablePoint (q : Plane) : Prop :=
  ∃ a : ℕ → (ℤ × ℕ) × (ℤ × ℕ), Computable a ∧
    ∀ n : ℕ, ‖rationalApproximation (a n) - q‖ ≤ (2 : ℝ)⁻¹ ^ n

/-- A computable direction is a computable point of the Euclidean unit circle. -/
def IsComputableDirection (v : Plane) : Prop :=
  ‖v‖ = 1 ∧ IsComputablePoint v

/-- Billiard tables and their regular billiard flows: straight motion at unit speed up to the
first boundary collision, followed by elastic reflection in the inward unit normal, preserving
incidence and reflection angles. The time domain excludes singular impacts. Periodicity means
return of both position and velocity at a positive time; computability uses total computable
rational approximations with error at most 2⁻ⁿ.

Here a planar domain uses the usual nonempty, connected, open convention. Positions at collision
instants belong to the boundary and are recorded by `RegularPath`; the partial maps between
interior phase states are observed away from those instants. Local defining functions specify
smooth boundary points and the inward orientation. `Computable` is Mathlib's partially recursive
characterization of total machine computation, with rational pairs encoded by integer numerators
and positive denominators.

Source: E. Miranda and I. Ramos, "Two-dimensional billiards are Turing complete", Proceedings of
the National Academy of Sciences 123 (2026), no. 37, e2614500123,
https://doi.org/10.1073/pnas.2614500123; arXiv:2512.19156v5, §§2.1 and 2.3. -/
public def_wanted billiard_flow (B : Set Plane) (_hB : IsBilliardTable B) : BilliardFlow B

end WantedExt.Dynamics.BilliardTablesAndFlows
