/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.ToricOrbitClosures
import Batteries.Tactic.Lint

/-! # Boundary cases of the orbit-cone correspondence -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteToricCoordinates
open MathlibExt.AlgebraicGeometry.ToricOperationalChow
open WantedExt.AlgebraicGeometry.ToricOperationalChowWanted

noncomputable section

variable {n : ℕ} (F : FiniteFan n) (M : Model F)

-- The closure of the dense torus has the full ambient dimension.
example (s : F.Face) (hs : s.val = ⊥) :
    topologicalKrullDim ((orbitClosures n F M).source s).scheme.left = (n : WithBot ℕ∞) := by
  have hz : coneSpan (⊥ : Cone n) = ⊥ := by
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    exact fun _ hx ↦ hx
  rw [(orbitClosures n F M).dimension, hs, coneDimension, hz]
  simp

-- Unlike a proper face, a cone of full dimension has a zero-dimensional orbit closure.
example (s : F.Face) (hs : coneDimension s.val = n) :
    topologicalKrullDim ((orbitClosures n F M).source s).scheme.left = 0 := by
  rw [(orbitClosures n F M).dimension, hs]; simp

-- No nonconstant monomial cuts out the closure of the dense torus on any affine chart.
example (s t : F.Face) (hs : s.val = ⊥) :
    RingHom.ker (((Scheme.ΓSpecIso (CommRingCat.of (CoordinateRing ℂ t.val))).inv ≫
      (pullback.snd ((orbitClosures n F M).inclusion s).left (chart F M t).left).appTop).hom) =
      ⊥ := by
  have h := F.intersection_face t.val t.property s.val s.property
  rw [hs, inf_bot_eq] at h
  rw [(orbitClosures n F M).chartIdeal]
  simp [orbitIdeal, hs, h, character]

-- On a chart not containing the orbit cone even the constant section 1 vanishes.
example (s t : F.Face) (hst : ¬s.val.IsFaceOf t.val) :
    (((Scheme.ΓSpecIso (CommRingCat.of (CoordinateRing ℂ t.val))).inv ≫
      (pullback.snd ((orbitClosures n F M).inclusion s).left (chart F M t).left).appTop).hom)
      1 = 0 := by
  change (1 : CoordinateRing ℂ t.val) ∈ RingHom.ker _
  rw [(orbitClosures n F M).chartIdeal]
  simp [orbitIdeal, hst]

#print axioms WantedExt.AlgebraicGeometry.ToricOperationalChowWanted.orbitClosures
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.ToricOrbitClosures
