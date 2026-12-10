/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.LotkaVolterra

/-!
# The lifted Lotka–Volterra–Autocatalator

The rank-two lift of the Lotka–Volterra–Autocatalator with integer lift parameter `d` and rates
`κ₁`, `κ₂`, `κ₃`: the lifted three-species field, its planar reduction on the class `z = y + C`,
the coordinate change to `(v, w)` with its rescaled field, the equilibrium, the Volterra function,
the orbits as images of its level sets, and the parameters, trace and determinant along the ratio
`r = κ₂/κ₃`.

Source: M. Banaji, B. Boros and J. Hofbauer, “Oscillations in three-reaction quadratic
mass-action systems”, Studies in Applied Mathematics 152(1) (2024), 249–278,
https://doi.org/10.1111/sapm.12639, §5.2, Eqs. (24)–(26), and §4.2.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.LiftedLotkaVolterraAutocatalator

/-- The integer lift parameter `d` and the three rate constants `κ₁`, `κ₂`, `κ₃`. -/
structure Params where
  d : ℕ
  κ₁ : ℝ
  κ₂ : ℝ
  κ₃ : ℝ

/-- The equilibrium discriminant `d κ₂² - κ₁ κ₃`. -/
noncomputable def Params.delta (p : Params) : ℝ :=
  p.d * p.κ₂ ^ 2 - p.κ₁ * p.κ₃

/-- The points `(x, y)` with `x > 0`, `y > 0` and `y + C > 0`. -/
def originalClass (C : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ 0 < q.2 + C}

/-- The points `(v, w)` with `v > 0`, `w > 0` and `v + C w > 0`. -/
def positiveClass (C : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ 0 < q.1 + C * q.2}

/-- The lifted three-species field `(x (κ₁ x - κ₂ y), y (d κ₂ x - κ₃ z), y (d κ₂ x - κ₃ z))` in
`(x, y, z)` coordinates. -/
noncomputable def Params.liftedField (p : Params) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 * (p.κ₁ * q.1 - p.κ₂ * q.2.1),
    q.2.1 * (p.d * p.κ₂ * q.1 - p.κ₃ * q.2.2),
    q.2.1 * (p.d * p.κ₂ * q.1 - p.κ₃ * q.2.2))

/-- The planar field `(x (κ₁ x - κ₂ y), y (d κ₂ x - κ₃ (y + C)))` in `(x, y)` coordinates: the
first two components of the lifted field on `z = y + C`. -/
noncomputable def Params.planarField (p : Params) (C : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * (p.κ₁ * q.1 - p.κ₂ * q.2),
    q.2 * (p.d * p.κ₂ * q.1 - p.κ₃ * (q.2 + C)))

/-- The coordinate change `(x,y) ↦ (y/x,1/x)`. -/
noncomputable def coordinates (q : ℝ × ℝ) : ℝ × ℝ := (q.2 / q.1, 1 / q.1)

/-- The point `(1/w, v/w, v/w + C)` in `(x, y, z)` coordinates, from `(v, w)` and the class
constant `C`, with `1/0 = 0`. -/
noncomputable def liftCoordinates (C : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / q.2, q.1 / q.2, q.1 / q.2 + C)

/-- The planar vector field in `(v, w)` coordinates
`(v ((d κ₂ - κ₁) + (κ₂ - κ₃) v - κ₃ C w), w (-κ₁ + κ₂ v))`. -/
noncomputable def Params.field (p : Params) (C : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * ((p.d * p.κ₂ - p.κ₁) + (p.κ₂ - p.κ₃) * q.1 - p.κ₃ * C * q.2),
    q.2 * (-p.κ₁ + p.κ₂ * q.1))

/-- The point `(κ₁ / κ₂, (d κ₂² - κ₁ κ₃) / (κ₂ κ₃ C))`, with `x / 0 = 0`. -/
noncomputable def Params.equilibrium (p : Params) (C : ℝ) : ℝ × ℝ :=
  (p.κ₁ / p.κ₂, p.delta / (p.κ₂ * p.κ₃ * C))

/-- The function `κ₂ (v - e₁ log v) + κ₃ C (w - e₂ log w)` of `(v, w)`, where
`(e₁, e₂) = equilibrium C`: the Lotka–Volterra first integral with weights `κ₂` and `κ₃ C`. -/
noncomputable def Params.volterra (p : Params) (C : ℝ) (q : ℝ × ℝ) : ℝ :=
  MathlibExt.Biology.Dynamics.LotkaVolterra.firstIntegral
    (p.κ₃ * C * (p.equilibrium C).2) (p.κ₃ * C)
    (p.κ₂ * (p.equilibrium C).1) p.κ₂ q.1 q.2

/-- The image under `liftCoordinates C` of the level set of the Volterra function at height
`h` above its value at the equilibrium: the points `q` of `positiveClass C` with
`volterra C q = volterra C (equilibrium C) + h`, mapped to `(x, y, z)` coordinates. -/
noncomputable def Params.orbit (p : Params) (C h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  liftCoordinates C '' {q ∈ positiveClass C |
    p.volterra C q = p.volterra C (p.equilibrium C) + h}

/-- The parameters with `κ₃` replaced by `κ₂ / r` and `d`, `κ₁`, `κ₂` unchanged, with
`x / 0 = 0`. -/
noncomputable def Params.atRatio (p : Params) (r : ℝ) : Params := {p with κ₃ := p.κ₂ / r}

/-- The function `r ↦ κ₁ (1 - 1/r)` of the ratio `r = κ₂/κ₃`, with `1/0 = 0`. -/
noncomputable def Params.traceAtRatio (p : Params) (r : ℝ) : ℝ := p.κ₁ * (1 - 1 / r)

/-- The function `r ↦ κ₁ (d κ₂ - κ₁/r)` of the ratio `r = κ₂/κ₃`, with `1/0 = 0`. -/
noncomputable def Params.detAtRatio (p : Params) (r : ℝ) : ℝ :=
  p.κ₁ * (p.d * p.κ₂ - p.κ₁ / r)

end Domains.Biology.Dynamics.LiftedLotkaVolterraAutocatalator
