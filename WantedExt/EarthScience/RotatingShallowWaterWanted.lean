/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.RotatingShallowWater

/-!
# Rotating shallow-water equations on the f-plane and beta-plane
-/

@[expose] public section

namespace EarthScience

structure PlaneLayerModel (g H f₀ β : ℝ) (hg : 0 < g) (hH : 0 < H) where
  coriolis : ℝ → ℝ
  coriolis_eq : coriolis = affineCoriolis f₀ β
  nonlinear : PlaneField → PlaneField → PlaneField → Prop
  nonlinear_spec : ∀ η u v, nonlinear η u v ↔
    sliceRegular η ∧ sliceRegular u ∧ sliceRegular v ∧
    (∀ t x y, 0 < H + η t x y) ∧
    ∀ t x y, layerResidual g H f₀ β η u v 1 t x y = 0
  linear : PlaneField → PlaneField → PlaneField → Prop
  linear_spec : ∀ η u v, linear η u v ↔
    sliceRegular η ∧ sliceRegular u ∧ sliceRegular v ∧ restSystem g H f₀ β η u v
  first_variation : ∀ η u v, sliceRegular η → sliceRegular u → sliceRegular v →
    ∀ t x y (i : Fin 3), HasDerivAt
      (fun ε => layerResidual g H f₀ β η u v ε t x y i)
      (restResidual g H f₀ β η u v t x y i) 0
  linear_residual_spec : ∀ η u v,
    sliceRegular η → sliceRegular u → sliceRegular v →
    ((∀ t x y, restResidual g H f₀ β η u v t x y = 0) ↔ restSystem g H f₀ β η u v)
  f_plane : β = 0 → ∀ y, coriolis y = f₀
  beta_plane : β ≠ 0 → ∀ y₁ y₂, coriolis y₂ - coriolis y₁ = β * (y₂ - y₁)
  nonrotating : (∀ y, coriolis y = 0) → ∀ η u v, linear η u v ↔
    sliceRegular η ∧ sliceRegular u ∧ sliceRegular v ∧ ∀ t x y,
      HasDerivAt (fun s => u s x y) (-g * partialX η t x y) t ∧
      HasDerivAt (fun s => v s x y) (-g * partialY η t x y) t ∧
      HasDerivAt (fun s => η s x y) (-H * (partialX u t x y + partialY v t x y)) t
  speed : {c : ℝ // 0 < c ∧ c ^ 2 = g * H}
  speed_eq : speed = waveSpeed g H hg hH
  deformationRadius : f₀ ≠ 0 → ℝ
  radius_spec : ∀ hf : f₀ ≠ 0, 0 < deformationRadius hf ∧
    deformationRadius hf = speed.val / |f₀| ∧
    deformationRadius hf = Real.sqrt (g * H) / |f₀|

/-- The rotating shallow-water equations on the f-plane and beta-plane: the model of a
single homogeneous hydrostatic inviscid fluid layer over a flat bottom on a local tangent
plane. Coordinates are `(t, x, y)`, with eastward and northward velocity `(u, v)`, positive
constants `g, H`, depth `h = H + η > 0`, and Coriolis parameter `f(y) = f₀ + β y`.
The model defines the nonlinear and linear solution predicates by the displayed momentum
and conservative mass equations. Classical coordinate-slice differentiability is explicit.
Linearization is the first variation at `ε = 0` along `(ε u, ε v, H + ε η)`; it does not
require an exact nonlinear solution to satisfy the linear equations, nor a fixed smallness
bound or positive depth for every perturbation amplitude.
The f-plane sets `β = 0`; the beta-plane retains `β ≠ 0`. The horizontal Coriolis signs
`(-f v, f u)` use `local_coriolis_acceleration` at each northward position. Vanishing rotation
recovers nonrotating linear shallow water, whose transverse-independent case satisfies the wave
equation of `shallow_water_wave_eq` under that theorem's additional hypotheses. The wave speed is
`√(gH) > 0`, using `shallow_water_wave_speed`, and the external Rossby deformation radius is
`√(gH) / |f₀|` under `f₀ ≠ 0`.

Sources: G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), §§3.1 and 3.8,
https://doi.org/10.1017/9781107588417; J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed. (1987),
§3.3, https://doi.org/10.1007/978-1-4612-4650-3. -/
def_wanted rotating_shallow_water (g H f₀ β : ℝ) (hg : 0 < g) (hH : 0 < H) :
  PlaneLayerModel g H f₀ β hg hH

end EarthScience
