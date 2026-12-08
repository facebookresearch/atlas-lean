/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.RotatingFrameAcceleration
public import PhyslibExt.EarthScience.ShallowWater
import Mathlib.Tactic.FinCases

/-!
# Rotating shallow-water equations on the f-plane and beta-plane
-/

@[expose] public section

namespace EarthScience

open scoped Matrix

/-- **Time-dependent scalar fields on the plane.** Scalar fields in time, eastward position, and
northward position. -/
abbrev PlaneField := ℝ → ℝ → ℝ → ℝ

/-- **Coordinate-slice differentiability of a plane field.** Classical partial derivatives exist on
every coordinate slice. -/
def sliceRegular (q : PlaneField) : Prop :=
  ∀ t x y, DifferentiableAt ℝ (fun s => q s x y) t ∧
    DifferentiableAt ℝ (fun z => q t z y) x ∧
    DifferentiableAt ℝ (fun z => q t x z) y

noncomputable def partialT (q : PlaneField) (t x y : ℝ) : ℝ :=
  deriv (fun s => q s x y) t

noncomputable def partialX (q : PlaneField) (t x y : ℝ) : ℝ :=
  deriv (fun z => q t z y) x

noncomputable def partialY (q : PlaneField) (t x y : ℝ) : ℝ :=
  deriv (fun z => q t x z) y

def affineCoriolis (f₀ β y : ℝ) : ℝ := f₀ + β * y

/-- **Material derivative on the plane.** For plane fields $u$, $v$, $q$, the material derivative
$\partial_tq+u\,\partial_xq+v\,\partial_yq$. -/
noncomputable def materialDerivative (u v q : PlaneField) (t x y : ℝ) : ℝ :=
  partialT q t x y + u t x y * partialX q t x y + v t x y * partialY q t x y

/-- **Residuals of the nonlinear rotating shallow-water equations.** For gravity $g$, mean depth
$H$, Coriolis parameters $f_0$ and $\beta$, plane fields $\eta$ (surface elevation) and $u$, $v$
(eastward and northward velocity), and an amplitude $\varepsilon$: momentum and conservative mass
residuals at $h=H+\varepsilon\eta$, $u_\varepsilon=\varepsilon u$, $v_\varepsilon=\varepsilon v$, at
the point $(t,x,y)$: the vector with components $Du_\varepsilon-f(y)v_\varepsilon+g\,\partial_xh$,
$Dv_\varepsilon+f(y)u_\varepsilon+g\,\partial_yh$ and
$\partial_th+\partial_x(hu_\varepsilon)+\partial_y(hv_\varepsilon)$, where $f(y)=f_0+\beta y$,
$Dq=\partial_tq+u_\varepsilon\partial_xq+v_\varepsilon\partial_yq$ is
$\mathrm{materialDerivative}\,u_\varepsilon\,v_\varepsilon\,q$, and $\partial_t$, $\partial_x$,
$\partial_y$ are `partialT`, `partialX`, `partialY`. The nonlinear equations set all three
components to zero at $\varepsilon=1$. -/
noncomputable def layerResidual (g H f₀ β : ℝ)
    (η u v : PlaneField) (ε t x y : ℝ) : Fin 3 → ℝ :=
  let h := fun t x y => H + ε * η t x y
  let uε := fun t x y => ε * u t x y
  let vε := fun t x y => ε * v t x y
  ![materialDerivative uε vε uε t x y - affineCoriolis f₀ β y * vε t x y +
      g * partialX h t x y,
    materialDerivative uε vε vε t x y + affineCoriolis f₀ β y * uε t x y +
      g * partialY h t x y,
    partialT h t x y +
      partialX (fun t x y => h t x y * uε t x y) t x y +
      partialY (fun t x y => h t x y * vε t x y) t x y]

/-- **Residuals of the shallow-water equations linearized about rest.** For gravity $g$, Coriolis
parameters $f_0$ and $\beta$, and plane fields $\eta$ (surface elevation) and $u$, $v$ (eastward and
northward velocity): momentum and mass residuals of the linearization about rest at depth `H`, at
the point $(t,x,y)$: the vector with components $\partial_tu-f(y)v+g\,\partial_x\eta$,
$\partial_tv+f(y)u+g\,\partial_y\eta$ and $\partial_t\eta+H(\partial_xu+\partial_yv)$, where
$f(y)=f_0+\beta y$ and $\partial_t$, $\partial_x$, $\partial_y$ are `partialT`, `partialX`,
`partialY`. -/
noncomputable def restResidual (g H f₀ β : ℝ)
    (η u v : PlaneField) (t x y : ℝ) : Fin 3 → ℝ :=
  ![partialT u t x y - affineCoriolis f₀ β y * v t x y + g * partialX η t x y,
    partialT v t x y + affineCoriolis f₀ β y * u t x y + g * partialY η t x y,
    partialT η t x y + H * (partialX u t x y + partialY v t x y)]

/-- **Linearized rotating shallow-water equations about rest.** The linearized rotating
shallow-water equations about rest at depth `H`, for gravity $g$ and Coriolis parameters $f_0$ and
$\beta$, with $f(y)=f_0+\beta y$: for the surface elevation `η` and the eastward and northward
velocities `u` and `v` (plane fields), at every $(t,x,y)$ the time slices of `u`, `v` and `η` have
derivatives $f(y)v-g\,\partial_x\eta$, $-f(y)u-g\,\partial_y\eta$ and $-H(\partial_xu+\partial_yv)$
(as `HasDerivAt` statements), where $\partial_x$, $\partial_y$ are `partialX`, `partialY`. -/
def restSystem (g H f₀ β : ℝ) (η u v : PlaneField) : Prop :=
  ∀ t x y,
    HasDerivAt (fun s => u s x y)
      (affineCoriolis f₀ β y * v t x y - g * partialX η t x y) t ∧
    HasDerivAt (fun s => v s x y)
      (-affineCoriolis f₀ β y * u t x y - g * partialY η t x y) t ∧
    HasDerivAt (fun s => η s x y)
      (-H * (partialX u t x y + partialY v t x y)) t

noncomputable def waveSpeed (g H : ℝ) (hg : 0 < g) (hH : 0 < H) :
    {c : ℝ // 0 < c ∧ c ^ 2 = g * H} :=
  ⟨Real.sqrt (g * H), shallow_water_wave_speed hg hH⟩

/-- **Horizontal Coriolis acceleration on a local tangent plane.** For eastward and northward
velocity components $u$ and $v$, the rotating-frame decomposition has horizontal Coriolis
contribution $(-fv,fu)$ for local vertical angular velocity $f/2$. This is pointwise, even when `f`
varies with northward position. -/
theorem local_coriolis_acceleration (f u v : ℝ) (a r : Fin 3 → ℝ) :
    let Ω : Fin 3 → ℝ := ![0, 0, f / 2]
    let V : Fin 3 → ℝ := ![u, v, 0]
    (a + Ω ⨯₃ V) + Ω ⨯₃ (V + Ω ⨯₃ r) =
      a + ![-f * v, f * u, 0] + Ω ⨯₃ (Ω ⨯₃ r) := by
  dsimp only
  rw [rotating_acceleration_decomposition]
  have hc : (2 : ℕ) • (![0, 0, f / 2] ⨯₃ ![u, v, 0]) = ![-f * v, f * u, 0] := by
    ext i
    fin_cases i <;> simp [cross_apply] <;> ring
  rw [hc]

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
