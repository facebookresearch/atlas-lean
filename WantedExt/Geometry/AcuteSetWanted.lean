/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Acute point sets
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

@[expose] public section

namespace WantedExt.Geometry.AcuteSetWanted

/-- **Acute set.** A set $S$ in Euclidean space $\mathbb{R}^d$ is acute if every ordered triple
of distinct points $x, y, z$ in $S$ satisfies $\angle xyz < \pi/2$, where $\angle xyz$ denotes
the angle at $y$ between $x - y$ and $z - y$.

Source: B. Gerencsér and V. Harangi, *Acute sets of exponentially optimal size*, §1, p. 1;
published in *Discrete Comput. Geom.* 62 (2019), 775–780. -/
public def_wanted AcuteSet (d : ℕ) :
    { P : Set (EuclideanSpace ℝ (Fin d)) → Prop //
      ∀ S, P S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
        EuclideanGeometry.angle x y z < Real.pi / 2 }

end WantedExt.Geometry.AcuteSetWanted
