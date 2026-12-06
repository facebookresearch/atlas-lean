/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.LotkaVolterra
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

namespace WantedExt.Biology.LiftedLotkaVolterraAutocatalatorWanted

open Set Filter
open scoped Topology

/-- The integer lift parameter `d` and the three rate constants `κ₁`, `κ₂`, `κ₃`. -/
structure Params where
  d : ℕ
  κ₁ : ℝ
  κ₂ : ℝ
  κ₃ : ℝ

/-- The equilibrium discriminant `d κ₂² - κ₁ κ₃`. -/
noncomputable def Params.delta (p : Params) : ℝ :=
  p.d * p.κ₂ ^ 2 - p.κ₁ * p.κ₃

/-- Positive concentrations on the class `z = y + C`, in `(x,y)` coordinates. -/
def originalClass (C : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ 0 < q.2 + C}

/-- The points `(v, w)` with `v > 0`, `w > 0` and `v + C w > 0`. Under `(v, w) = (y/x, 1/x)`
the last condition reads `(y + C)/x > 0`, that is `z = y + C > 0`. -/
def positiveClass (C : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ 0 < q.1 + C * q.2}

/-- The lifted three-species field in `(x,y,z)` coordinates. -/
noncomputable def Params.liftedField (p : Params) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 * (p.κ₁ * q.1 - p.κ₂ * q.2.1),
    q.2.1 * (p.d * p.κ₂ * q.1 - p.κ₃ * q.2.2),
    q.2.1 * (p.d * p.κ₂ * q.1 - p.κ₃ * q.2.2))

/-- Restriction of the lifted field to `z = y + C`. -/
noncomputable def Params.planarField (p : Params) (C : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * (p.κ₁ * q.1 - p.κ₂ * q.2),
    q.2 * (p.d * p.κ₂ * q.1 - p.κ₃ * (q.2 + C)))

/-- The coordinate change `(x,y) ↦ (y/x,1/x)`. -/
noncomputable def coordinates (q : ℝ × ℝ) : ℝ × ℝ := (q.2 / q.1, 1 / q.1)

/-- Reconstruction of `(x,y,z)` from `(v,w)` and its class constant. -/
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

/-- The Volterra function of the class `C`: the Lotka–Volterra first integral with weights `κ₂` and
`κ₃ C`, centred at the equilibrium. -/
noncomputable def Params.volterra (p : Params) (C : ℝ) (q : ℝ × ℝ) : ℝ :=
  MathlibExt.Biology.Dynamics.LotkaVolterra.firstIntegral
    (p.κ₃ * C * (p.equilibrium C).2) (p.κ₃ * C)
    (p.κ₂ * (p.equilibrium C).1) p.κ₂ q.1 q.2

/-- A periodic trajectory has a positive period and is nonconstant. -/
def IsPeriodicOrbit (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ) : Prop :=
  IsIntegralCurve γ (fun _ => f) ∧ (∀ t, γ t ∈ D) ∧
    (∃ T > 0, Function.Periodic γ T) ∧ (∃ t, γ t ≠ γ 0)

/-- Lyapunov stability relative to a domain, tested on every finite forward solution segment. -/
def IsStable (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  e ∈ D ∧ f e = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ γ : ℝ → ℝ × ℝ,
    IsIntegralCurveOn γ (fun _ => f) (Icc 0 T) → MapsTo γ (Icc 0 T) D →
    dist (γ 0) e < δ → ∀ t ∈ Icc 0 T, dist (γ t) e < ε

/-- Global asymptotic stability includes forward existence, stability and attraction of every
forward solution in the domain. -/
def IsGloballyAsymptoticallyStable (f : (ℝ × ℝ) → ℝ × ℝ)
    (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  IsStable f D e ∧
    (∀ q ∈ D, ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
      IsIntegralCurveOn γ (fun _ => f) (Ici 0) ∧ MapsTo γ (Ici 0) D) ∧
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ => f) (Ici 0) →
      MapsTo γ (Ici 0) D → Tendsto γ atTop (𝓝 e)

/-- A global centre is stable in both time directions and every other point lies on a
nonconstant periodic orbit. -/
def IsGlobalCentre (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  IsStable f D e ∧ IsStable (fun q => -f q) D e ∧
    ∀ q ∈ D, q ≠ e → ∃ γ, IsPeriodicOrbit f D γ ∧ γ 0 = q

/-- A global repellor is globally asymptotically stable after reversing time. -/
def IsGlobalRepellor (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  IsGloballyAsymptoticallyStable (fun q => -f q) D e

/-- A hyperbolic saddle has a linearization with one negative and one positive real eigenvalue. -/
def IsSaddle (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : Prop :=
  f e = 0 ∧ ∃ J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), HasFDerivAt f J e ∧
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∃ u v : ℝ × ℝ,
      u ≠ 0 ∧ v ≠ 0 ∧ J u = a • u ∧ J v = b • v

/-- Every open neighborhood of a periodic orbit contains another whole periodic orbit. -/
def HasNoIsolatedPeriodicOrbits (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ γ, IsPeriodicOrbit f D γ → ∀ U : Set (ℝ × ℝ), IsOpen U → range γ ⊆ U →
    ∃ η, IsPeriodicOrbit f D η ∧ range η ⊆ U ∧ range η ≠ range γ

/-- The image under `liftCoordinates C` of the level set of the Volterra function at height
`h` above its value at the equilibrium: the points `q` of `positiveClass C` with
`volterra C q = volterra C (equilibrium C) + h`, mapped to `(x, y, z)` coordinates. -/
noncomputable def Params.orbit (p : Params) (C h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  liftCoordinates C '' {q ∈ positiveClass C |
    p.volterra C q = p.volterra C (p.equilibrium C) + h}

/-- Vary `κ₂/κ₃` while keeping `d`, `κ₁` and `κ₂` fixed. -/
noncomputable def Params.atRatio (p : Params) (r : ℝ) : Params := {p with κ₃ := p.κ₂ / r}

/-- The function `r ↦ κ₁ (1 - 1/r)` of the ratio `r = κ₂/κ₃`, with `1/0 = 0`. At the
equilibrium of `p.atRatio r` it equals the trace of the linearization; that is a computation,
not part of this definition. -/
noncomputable def Params.traceAtRatio (p : Params) (r : ℝ) : ℝ := p.κ₁ * (1 - 1 / r)

/-- The function `r ↦ κ₁ (d κ₂ - κ₁/r)` of the ratio `r = κ₂/κ₃`, with `1/0 = 0`. At the
equilibrium of `p.atRatio r` it equals the determinant of the linearization; that is a
computation, not part of this definition. -/
noncomputable def Params.detAtRatio (p : Params) (r : ℝ) : ℝ :=
  p.κ₁ * (p.d * p.κ₂ - p.κ₁ / r)

/-- The clauses of the vertical Hopf result for the lifted LVA class dynamics. -/
structure VerticalHopfStatement (p : Params) : Prop where
  /-- The lift preserves `z-y` along solutions. -/
  classes : ∀ γ : ℝ → ℝ × ℝ × ℝ,
    IsIntegralCurve γ (fun _ => p.liftedField) →
    ∀ t, (γ t).2.2 - (γ t).2.1 = (γ 0).2.2 - (γ 0).2.1
  /-- All positive three-species equilibria form the specified ray. -/
  equilibrium_ray : ∀ q : ℝ × ℝ × ℝ,
    ((0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2) ∧ p.liftedField q = 0) ↔
      ∃ t > 0, q = (t, (p.κ₁ / p.κ₂) * t, (p.d * p.κ₂ / p.κ₃) * t)
  /-- The coordinate map is bijective on each physical class and gives the rescaled field. -/
  coordinate_change : ∀ C,
    BijOn coordinates (originalClass C) (positiveClass C) ∧
      ∀ q ∈ originalClass C, DifferentiableAt ℝ coordinates q ∧
        (coordinates q).2 • (fderiv ℝ coordinates q (p.planarField C q)) =
          p.field C (coordinates q)
  /-- Same sign includes the exceptional case in which both signs are zero. -/
  equilibrium_sign : ∀ C,
    (∃ q ∈ positiveClass C, p.field C q = 0) ↔
      (0 < C ∧ 0 < p.delta) ∨ (C < 0 ∧ p.delta < 0) ∨ (C = 0 ∧ p.delta = 0)
  /-- The nondegenerate positive equilibrium is unique. -/
  unique_equilibrium : ∀ C, C * p.delta > 0 →
    (p.equilibrium C ∈ positiveClass C ∧ p.field C (p.equilibrium C) = 0) ∧
      ∀ q ∈ positiveClass C, p.field C q = 0 → q = p.equilibrium C
  /-- The degenerate class has exactly a line of equilibria. -/
  equilibrium_line : p.delta = 0 →
    {q ∈ positiveClass 0 | p.field 0 q = 0} = {q | q.1 = p.κ₁ / p.κ₂ ∧ 0 < q.2}
  /-- The Volterra function has the displayed form. -/
  volterra_formula : ∀ C q,
    p.volterra C q = p.κ₂ * (q.1 - (p.equilibrium C).1 * Real.log q.1) +
      p.κ₃ * C * (q.2 - (p.equilibrium C).2 * Real.log q.2)
  /-- Convexity and the unique minimum in every positive class with positive discriminant. -/
  convex_minimum : ∀ C, 0 < C → 0 < p.delta →
    ConvexOn ℝ (positiveClass C) (p.volterra C) ∧
      ∀ q ∈ positiveClass C,
        p.volterra C (p.equilibrium C) ≤ p.volterra C q ∧
          (p.volterra C q = p.volterra C (p.equilibrium C) ↔ q = p.equilibrium C)
  /-- The orbital derivative along every positive solution. -/
  volterra_derivative : ∀ C, 0 < C → 0 < p.delta →
    ∀ γ : ℝ → ℝ × ℝ, ∀ t : ℝ, IsIntegralCurveAt γ (fun _ => p.field C) t →
      γ t ∈ positiveClass C →
      HasDerivAt (fun s => p.volterra C (γ s))
        (p.κ₂ * (p.κ₂ - p.κ₃) * ((γ t).1 - (p.equilibrium C).1) ^ 2) t
  /-- The attracting, centre and repelling regimes. -/
  classification : ∀ C, 0 < C → 0 < p.delta →
    (p.κ₂ < p.κ₃ →
      IsGloballyAsymptoticallyStable (p.field C) (positiveClass C) (p.equilibrium C)) ∧
    (p.κ₂ = p.κ₃ → IsGlobalCentre (p.field C) (positiveClass C) (p.equilibrium C)) ∧
    (p.κ₃ < p.κ₂ → IsGlobalRepellor (p.field C) (positiveClass C) (p.equilibrium C))
  /-- Precisely the positive classes at the centre parameter support periodic orbits. -/
  periodic_iff : ∀ C,
    (∃ γ, IsPeriodicOrbit (p.field C) (positiveClass C) γ) ↔
      0 < C ∧ p.κ₂ = p.κ₃ ∧ p.κ₁ < p.d * p.κ₂
  /-- The negative class with negative discriminant has a unique saddle. -/
  saddle : ∀ C, C < 0 → p.delta < 0 → IsSaddle (p.field C) (p.equilibrium C)
  /-- Isolated periodic orbits never occur, including in classes with no periodic orbit. -/
  no_isolated_orbits : ∀ C, HasNoIsolatedPeriodicOrbits (p.field C) (positiveClass C)
  /-- Class and positive energy offset parameterize distinct entire periodic orbits. -/
  two_parameter_family : p.κ₁ < p.d * p.κ₂ → p.κ₂ = p.κ₃ →
    (∀ C > 0, ∀ h > 0, ∃ γ, IsPeriodicOrbit (p.field C) (positiveClass C) γ ∧
      range γ = {q ∈ positiveClass C |
        p.volterra C q = p.volterra C (p.equilibrium C) + h}) ∧
    (∀ C > 0, ∀ γ, IsPeriodicOrbit (p.field C) (positiveClass C) γ →
      ∃ h > 0, liftCoordinates C '' range γ = p.orbit C h) ∧
    ∀ C > 0, ∀ h > 0, ∀ C' > 0, ∀ h' > 0,
      (p.orbit C h = p.orbit C' h' ↔ C = C' ∧ h = h')
  /-- Transverse crossing of a nonreal eigenvalue pair and the simultaneous vertical transition. -/
  vertical_hopf : p.κ₁ < p.d * p.κ₂ →
    p.traceAtRatio 1 = 0 ∧ 0 < p.detAtRatio 1 ∧
    HasDerivAt p.traceAtRatio p.κ₁ 1 ∧
    ∃ ε > 0, ε < 1 ∧ ∀ r, |r - 1| < ε →
      0 < r ∧ 0 < p.detAtRatio r ∧ (p.traceAtRatio r) ^ 2 < 4 * p.detAtRatio r ∧
      ∀ C > 0, let a := p.atRatio r
        let e := a.equilibrium C
        e ∈ positiveClass C ∧ a.field C e = 0 ∧
        DifferentiableAt ℝ (a.field C) e ∧
        fderiv ℝ (a.field C) e (1, 0) = (p.traceAtRatio r, p.κ₂ * e.2) ∧
        fderiv ℝ (a.field C) e (0, 1) = (-a.κ₃ * C * e.1, 0) ∧
        (r < 1 → IsGloballyAsymptoticallyStable (a.field C) (positiveClass C) e) ∧
        (r = 1 → IsGlobalCentre (a.field C) (positiveClass C) e) ∧
        (1 < r → IsGlobalRepellor (a.field C) (positiveClass C) e) ∧
        ((∃ γ, IsPeriodicOrbit (a.field C) (positiveClass C) γ) ↔ r = 1)

/-- **Vertical Andronov–Hopf bifurcation in the lifted Lotka–Volterra–Autocatalator.**
For an integer `d ≥ 1` and positive rates, the rank-two lifted LVA class dynamics have the
coordinate transformation, equilibrium classification, convex Volterra function and orbital
derivative recorded in `VerticalHopfStatement`; in every class with `C > 0` and `d κ₂² > κ₁ κ₃` they
have the global stability/centre/repellor trichotomy, and when `κ₁ < d κ₂` they have the
simultaneous vertical Hopf transition. Periodic orbits are nonconstant, occur exactly in the classes
with `C > 0` when `κ₂ = κ₃` and `κ₁ < d κ₂`, form a family indexed by class and energy, and are
never isolated. The zero/zero sign case is the equilibrium line; the negative/negative case is a
saddle. The physical positive domain also requires `z > 0`. Global attraction and repulsion are
stated in rescaled time, with existence in the attracting time direction.

Source: M. Banaji, B. Boros and J. Hofbauer, “Oscillations in three-reaction quadratic
mass-action systems”, Studies in Applied Mathematics 152(1) (2024), 249–278,
https://doi.org/10.1111/sapm.12639, §5.2, Eqs. (24)–(26), §4.2 and Lemma 6. -/
theorem_wanted vertical_andronov_hopf (p : Params) (hd : 1 ≤ p.d)
    (hκ₁ : 0 < p.κ₁) (hκ₂ : 0 < p.κ₂) (hκ₃ : 0 < p.κ₃) : VerticalHopfStatement p

end WantedExt.Biology.LiftedLotkaVolterraAutocatalatorWanted
