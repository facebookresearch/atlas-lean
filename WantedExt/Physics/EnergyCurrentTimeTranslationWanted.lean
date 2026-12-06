/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-! # Energy current for time translations of a scalar field -/

namespace WantedExt.Physics

/-- Let `Ω` be an open region of the real plane with coordinates `(t, x)`, and let `φ` be a
real `C²` scalar field on `Ω`. Let `L(u, v, w)` be a `C²` first-order Lagrangian density with
no explicit time dependence. At each point, put `z = (φ, φ_t, φ_x)` and evaluate `L` and its
partial derivatives at `z`. The canonical time-translation current is the ordered pair
`(e, j)`, where `e = φ_t * L_v - L` and `j = φ_t * L_w`.

The first component is energy per unit length, and the second is energy per unit time crossing
a point toward increasing `x`. The time coordinate is `t`, not `ct`. The derivatives are
Fréchet derivatives applied to the corresponding coordinate unit vectors. The current is
defined without assuming that `φ` satisfies an equation of motion.

Source: David Tong, *Classical Field Theory*, §§1.3.1–1.3.2, Eqs. (1.36)–(1.44). -/
public def_wanted energyCurrent_timeTranslation
    (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiffOn ℝ 2 φ Ω)
    (L : ℝ × ℝ × ℝ → ℝ) (hL : ContDiff ℝ 2 L) :
    { current : Ω → ℝ × ℝ // ∀ p : Ω,
      let v := fderiv ℝ φ p (1, 0)
      let w := fderiv ℝ φ p (0, 1)
      let z : ℝ × ℝ × ℝ := (φ p, v, w)
      (current p).1 = v * fderiv ℝ L z (0, 1, 0) - L z ∧
      (current p).2 = v * fderiv ℝ L z (0, 0, 1) }

end WantedExt.Physics
