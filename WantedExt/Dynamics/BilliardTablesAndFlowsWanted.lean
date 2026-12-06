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

/-- `n` is the inward unit normal of `B` at `q` when `q ∈ ∂B`, `‖n‖ = 1`, and on an open
neighbourhood `U` of `q` some `C^∞` function `f` has `f q = 0`, `x ∈ B ↔ 0 < f x` for `x ∈ U`,
and `Df(q) w = c ⟨n, w⟩` for every `w`, for some `c > 0`. -/
def IsInwardUnitNormal (B : Set Plane) (q n : Plane) : Prop :=
  q ∈ frontier B ∧ ‖n‖ = 1 ∧
    ∃ U : Set Plane, IsOpen U ∧ q ∈ U ∧
      ∃ f : Plane → ℝ, ContDiffOn ℝ ∞ f U ∧ f q = 0 ∧
        (∀ x ∈ U, x ∈ B ↔ 0 < f x) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ w : Plane, fderiv ℝ f q w = c * inner ℝ n w

/-- Boundary points at which no smooth local defining function exists. -/
def singularPoints (B : Set Plane) : Set Plane :=
  {q ∈ frontier B | ¬ ∃ n : Plane, IsInwardUnitNormal B q n}

/-- `B` is a billiard table when it is open, connected (so nonempty) and bounded, and its set
`singularPoints B` of boundary points with no inward unit normal is finite. -/
def IsBilliardTable (B : Set Plane) : Prop :=
  IsOpen B ∧ IsConnected B ∧ Bornology.IsBounded B ∧ (singularPoints B).Finite

/-- Interior position and Euclidean unit velocity. Collision traces are recorded separately. -/
abbrev PhaseSpace (B : Set Plane) := {z : Plane × Plane // z.1 ∈ B ∧ ‖z.2‖ = 1}

/-- A regular path in `B`: an open interval `I` of times, a position `q`, continuous on `I`,
and a velocity `v` with `q t ∈ closure B`, `‖v t‖ = 1` and `q t ∉ singularPoints B` for
`t ∈ I`, such that:

- for `a < b` in `I` with `q t ∈ B` on `(a, b)`: `q b = q a + (b - a) v a`, and
  `q t = q a + (t - a) v a` and `v t = v a` for `t ∈ [a, b)`;
- at each `t ∈ I` with `q t ∈ ∂B` there are `δ > 0`, unit vectors `v⁻` and `v⁺`, and an inward
  unit normal `n` at `q t` with `v⁺ = v⁻ - 2 ⟨v⁻, n⟩ n`, `∠(-v⁻, n) = ∠(v⁺, n)` and `v t = v⁺`;
  on `I ∩ (t - δ, t)` the motion is `q s = q t + (s - t) v⁻` inside `B` with velocity `v⁻`, and on
  `I ∩ (t, t + δ)` it is `q s = q t + (s - t) v⁺` inside `B` with velocity `v⁺`. -/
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

/-- `Evolves B t z z'`: some regular path `γ` has `0` and `t` in its time interval, position
and velocity `z` at time `0`, and position and velocity `z'` at time `t`. -/
def Evolves (B : Set Plane) (t : ℝ) (z z' : PhaseSpace B) : Prop :=
  ∃ γ : RegularPath B, 0 ∈ γ.timeDomain ∧ t ∈ γ.timeDomain ∧
    γ.position 0 = z.val.1 ∧ γ.velocity 0 = z.val.2 ∧
    γ.position t = z'.val.1 ∧ γ.velocity t = z'.val.2

/-- A billiard flow on `B`: partial maps `φ_t` (`evolve t`) of the phase space with
`z' ∈ φ_t z ↔ Evolves B t z z'`, `z ∈ φ_0 z`, `z' ∈ φ_s z → z'' ∈ φ_t z' → z'' ∈ φ_{s+t} z`,
and `z' ∈ φ_t z → z ∈ φ_{-t} z'`. -/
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
incidence and reflection angles. The time domain excludes singular impacts.

Here a planar domain uses the usual nonempty, connected, open convention. Positions at collision
instants belong to the boundary and are recorded by `RegularPath`; the partial maps between
interior phase states are observed away from those instants. Local defining functions specify
smooth boundary points and the inward orientation.

Source: E. Miranda and I. Ramos, "Two-dimensional billiards are Turing complete", Proceedings of
the National Academy of Sciences 123 (2026), no. 37, e2614500123,
https://doi.org/10.1073/pnas.2614500123; arXiv:2512.19156v5, §§2.1 and 2.3. -/
public def_wanted billiard_flow (B : Set Plane) (_hB : IsBilliardTable B) : BilliardFlow B

end WantedExt.Dynamics.BilliardTablesAndFlows
