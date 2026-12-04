/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Set.Defs

universe u v w

namespace DiscreteTimeDynamicalSystem

/-- A trajectory of the state-update map `f` from `x₀` under the input sequence `u`. -/
public def IsTrajectory {X : Type u} {U : Type v} (f : X × U → X)
    (x₀ : X) (u : ℕ → U) (x : ℕ → X) : Prop :=
  x 0 = x₀ ∧ ∀ k : ℕ, x (k + 1) = f (x k, u k)

/-- An autonomous system has exactly one possible input. -/
public def IsAutonomous (U : Type v) : Prop :=
  ∃ u₀ : U, ∀ u : U, u = u₀

/-- A nondeterministic trajectory; successor sets may be empty. -/
public def IsNondeterministicTrajectory {X : Type u} {U : Type v}
    (Post : X × U → Set X) (x₀ : X) (u : ℕ → U) (x : ℕ → X) : Prop :=
  x 0 = x₀ ∧ ∀ k : ℕ, x (k + 1) ∈ Post (x k, u k)

/-- Outputs obtained by applying an observation map to the state trajectory. -/
public def output {X : Type u} {Y : Type w} (h : X → Y) (x : ℕ → X) : ℕ → Y :=
  fun k => h (x k)

/-- The trajectory of a discrete-time dynamical system `(X, U, f)` from `x₀` under
the input sequence `u` starts at `x₀` and satisfies `x (k + 1) = f (x k, u k)`.
The state and input types are arbitrary. Autonomous systems have a one-element
input type, as expressed by `IsAutonomous`. Nondeterministic systems instead use
`Post : X × U → Set X` and `IsNondeterministicTrajectory`; this imposes no
nonemptiness assumption on successor sets. An observation map is optional and
produces the sequence `output h x`. No metric, measure, or real structure is assumed.

Source: S. M. LaValle, *Planning Algorithms*, Section 1.5, "Organization of the Book",
http://msl.cs.uiuc.edu/~lavalle/planning/node34.html.
-/
def_wanted trajectory (X : Type u) (U : Type v) (f : X × U → X)
    (x₀ : X) (u : ℕ → U) : {x : ℕ → X // IsTrajectory f x₀ u x}

end DiscreteTimeDynamicalSystem
