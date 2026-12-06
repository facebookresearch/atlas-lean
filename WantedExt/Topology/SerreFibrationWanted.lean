/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

@[expose] public section

namespace WantedExt.Topology.SerreFibration

open unitInterval

/-- The closed unit disk in dimension `n`; in dimension zero it is a singleton. -/
abbrev closedDisk (n : ℕ) :=
  ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- A Serre fibration is a continuous map with the homotopy lifting property for every
closed disk: a continuous initial map `g` and a continuous base homotopy `h` agreeing after
projection at time zero have a continuous lift with initial value `g` that projects to `h`.
All natural-number dimensions are included; dimension zero gives path lifting. The spaces
are arbitrary topological spaces, and the cylinders carry the product topology.

Source: Allen Hatcher, *Algebraic Topology* (Cambridge University Press, 2002), §4.2,
Theorem 4.41 and the disk-lifting discussion immediately before its proof:
https://pi.math.cornell.edu/~hatcher/AT/AT.pdf. -/
def_wanted serre_fibration (E B : Type*) [TopologicalSpace E] [TopologicalSpace B] :
    { isSerreFibration : C(E, B) → Prop //
      ∀ p : C(E, B), isSerreFibration p ↔
        ∀ (n : ℕ) (g : C(closedDisk n, E)) (h : C(closedDisk n × I, B)),
          (∀ x : closedDisk n, p (g x) = h (x, 0)) →
          ∃ hLift : C(closedDisk n × I, E),
            (∀ x : closedDisk n, hLift (x, 0) = g x) ∧
              ∀ z : closedDisk n × I, p (hLift z) = h z }

end WantedExt.Topology.SerreFibration
