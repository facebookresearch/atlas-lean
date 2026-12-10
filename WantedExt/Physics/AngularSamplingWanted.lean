/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # On-axis angular sampling of a telescope detector -/

namespace WantedExt.Physics

open Real

/-- In an ideal rectilinear projection of a distant source, let the effective focal length
`f > 0` and detector pixel pitch `p > 0` be in the same length units. Along one detector axis,
the offset `x` and sky angle `θ` in radians satisfy `x = f * tan θ`, with
`-π / 2 < θ < π / 2`. The inverse projection is `skyAngle x = arctan (x / f)`, whose derivative
at the optical axis `x = 0` is `1 / f`. Multiplying this derivative by the pixel pitch gives
on-axis angular sampling `p / f` radians per pixel.

This is a differential sampling scale, not the exact angular separation across a finite pixel
or the telescope's resolving power; diffraction and the point-spread function determine which
optical details can be distinguished.

Sources: P. T. Wallace, *SLALIB: Positional Astronomy Library*, Starlink User Note 67 (2000),
[“Focal-Plane Astrometry”](https://irtfweb.ifa.hawaii.edu/~tcs3/tcs3/Misc/slalib_html/node226.html);
S. Spangler, *General Astronomy*, [Lecture 18][lecture18],
equations (10)–(11); Swarthmore College, *Astronomy 121*, Spring 2014,
[week 8, “Telescopes and imaging”](https://hven.swarthmore.edu/astro121/astro121_week8.pdf),
problem 1(a–c).

[lecture18]: https://homepage.physics.uiowa.edu/~spangler/2961_12/Lec18_notes.pdf -/
public theorem_wanted angular_sampling {f p : ℝ} (hf : 0 < f) (hp : 0 < p) :
    let skyAngle : ℝ → ℝ := fun x => arctan (x / f)
    (∀ (x θ : ℝ) (hθ_lower : -(π / 2) < θ) (hθ_upper : θ < π / 2)
      (hprojection : x = f * tan θ), skyAngle x = θ) ∧
    HasDerivAt skyAngle (1 / f) 0 ∧ p * deriv skyAngle 0 = p / f

end WantedExt.Physics
