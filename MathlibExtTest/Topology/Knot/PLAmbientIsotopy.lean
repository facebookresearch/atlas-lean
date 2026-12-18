/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Knot.PLAmbientIsotopy

@[expose] public section

namespace PLAmbientIsotopyTest

open MathlibExt.Topology.ConwayKnotShared.KnotTheory

/-- Unoriented ambient isotopy of polygonal knots is an equivalence relation. -/
example (K L M : PLKnot) (hKL : K.Isotopic L) (hLM : L.Isotopic M) : M.Isotopic K :=
  (hKL.trans hLM).symm

/-- The horizontal shear has the advertised final time-slice. -/
example (d : ℝ × ℝ → ℝ) (hd : Continuous d) (p : R3) :
    (TopAmbientIsotopy.horizontalShear d hd).H 1 p = horizontalShearMap d 1 p :=
  rfl

/-- The rigid half-turn exchanges the horizontal sides of the vertical axis and negates depth. -/
example (c : ℝ) (p : R3) :
    (TopAmbientIsotopy.verticalRotation c).H 1 p =
      WithLp.toLp 2 ![2 * c - p 0, p 1, -p 2] :=
  verticalRotationMap_one c p

/-- Conjugating by a continuous involution transports an unoriented ambient isotopy. -/
example (A B : Set R3) (h : Set.UnorientedTopAmbIsotopic A B) (ρ : R3 → R3)
    (hρ : Function.Involutive ρ) (hρc : Continuous ρ) :
    Set.UnorientedTopAmbIsotopic (ρ '' A) (ρ '' B) :=
  h.image_involution ρ hρ hρc

end PLAmbientIsotopyTest
