/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar particle-image velocimetry from two frames

The planar velocity estimate `u = (s / Δt) • d` of particle-image velocimetry, from a pixel
displacement `d`, a calibration scale `s` and a frame interval `Δt`.

## i. Overview

`WantedExt.Physics.planar_piv_displacement_estimator` returns the estimate together with its
defining equation, as the subtype the planned page was stated with; it keeps that name so that
the page stays linked.

## ii. Key results

- `WantedExt.Physics.planar_piv_displacement_estimator`: the estimate `(s / Δt) • d`.

## iii. Table of contents

- A. The planar estimate

## iv. References

- NPTEL, Module 7, Lecture 4, *Particle Image Velocimetry (PIV)*,
  https://archive.nptel.ac.in/content/storage2/courses/101103004/module7/lec4/6.html.
- J. Westerweel, *Fundamentals of digital particle image velocimetry*, Measurement Science and
  Technology **8** (1997), 1379–1392, https://doi.org/10.1088/0957-0233/8/12/002.

## A. The planar estimate
-/

namespace WantedExt.Physics

/-- For two tracer images separated by a frame interval `Δt > 0`, let `d` be the estimated
tracer-pattern displacement in pixels in a small interrogation window, with coordinates aligned
with the object plane. A single constant local calibration scale `s > 0`, in physical length per
pixel, gives the planar physical-velocity estimate `u = (s / Δt) • d`.

The returned vector is specified by this formula. The units and aligned axes are coordinate
conventions; the calibration is represented by one real scalar for the whole window.

Sources: NPTEL, Module 7, Lecture 4, *Particle Image Velocimetry (PIV)*,
https://archive.nptel.ac.in/content/storage2/courses/101103004/module7/lec4/6.html;
J. Westerweel, *Fundamentals of digital particle image velocimetry*, Measurement Science and
Technology **8** (1997), 1379–1392, https://doi.org/10.1088/0957-0233/8/12/002. -/
@[nolint unusedArguments defsWithUnderscore]
public noncomputable def planar_piv_displacement_estimator {Δt s : ℝ} (hΔt : 0 < Δt) (hs : 0 < s)
    (d : EuclideanSpace ℝ (Fin 2)) :
    { u : EuclideanSpace ℝ (Fin 2) // u = (s / Δt) • d } :=
  ⟨(s / Δt) • d, rfl⟩

end WantedExt.Physics
