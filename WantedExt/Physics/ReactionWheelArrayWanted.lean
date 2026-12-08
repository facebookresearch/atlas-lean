/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PhyslibExt.Mechanics.AttitudePorts
public import PhyslibExt.Mechanics.RigidMotionPorts

namespace WantedExt.Physics

open Matrix
open scoped BigOperators Matrix

/-- **Dynamics of a spacecraft with a reaction-wheel array.**
Three-dimensional spacecraft dynamics with a finite array of at least three axisymmetric
reaction wheels. The constant unit body axes are the columns of `Aw`; `Js` excludes the positive
axial rotor inertias, and `h` is axial rotor momentum relative to inertial space.

Time ranges over `ℝ`. The body rate is differentiable, `h' = τw`, and `R : ℝ → SO(3)` maps body
components to inertial components with `(R v)' = R (ω × v)` for every constant vector `v`.
Newton–Euler balance for `HB = Js ω + Aw h` is equivalent to the coupled wheel equations.
The transport identity holds for `HI = R HB`; under balance and identically zero external torque,
`HI` has zero derivative and is constant. With zero wheel torque the remaining wheel contribution
is the bias torque `-ω × (Aw h)`, which can vanish for aligned vectors.

Sources: F. L. Markley and J. L. Crassidis, *Fundamentals of Spacecraft Attitude Determination and
Control*, Springer, 2014, Section 3.3.5, https://doi.org/10.1007/978-1-4939-0802-8;
H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018,
Section 4.3, https://doi.org/10.2514/4.105210. -/
public theorem_wanted reactionWheelArray_dynamics
    (m : ℕ) (hm : 3 ≤ m)
    (a : Fin m → Fin 3 → ℝ) (ha : ∀ i, a i ⬝ᵥ a i = 1)
    (Iw : Fin m → ℝ) (hIw : ∀ i, 0 < Iw i)
    (Jtotal Js : Matrix (Fin 3) (Fin 3) ℝ)
    (hJs : Js = Jtotal - ∑ i : Fin m, Iw i • Matrix.vecMulVec (a i) (a i))
    (hpos : Js.PosDef)
    (ω : ℝ → Fin 3 → ℝ) (Ω h τw : ℝ → Fin m → ℝ)
    (τext : ℝ → Fin 3 → ℝ)
    (hrotor : ∀ t i, h t i = Iw i * (a i ⬝ᵥ ω t + Ω t i))
    (hω : Differentiable ℝ ω)
    (hh : ∀ t, HasDerivAt h (τw t) t)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t (v : Fin 3 → ℝ),
      HasDerivAt (fun s => (R s).1 *ᵥ v) ((R t).1 *ᵥ (ω t ⨯₃ v)) t) :
    let Aw : Matrix (Fin 3) (Fin m) ℝ := Matrix.of (fun j i => a i j)
    let HB : ℝ → Fin 3 → ℝ := fun t => Js *ᵥ ω t + Aw *ᵥ h t
    let HI : ℝ → Fin 3 → ℝ := fun t => (R t).1 *ᵥ HB t
    (∀ t, (deriv HB t + ω t ⨯₃ HB t = τext t) ↔
      (Js *ᵥ deriv ω t + ω t ⨯₃ (Js *ᵥ ω t + Aw *ᵥ h t) =
        -(Aw *ᵥ τw t) + τext t ∧ deriv h t = τw t)) ∧
    (∀ t, HasDerivAt HI ((R t).1 *ᵥ (deriv HB t + ω t ⨯₃ HB t)) t) ∧
    ((∀ t, deriv HB t + ω t ⨯₃ HB t = τext t) →
      (∀ t, τext t = 0) →
      (∀ t, HasDerivAt HI 0 t) ∧ (∀ s t : ℝ, HI s = HI t)) ∧
    (∀ t, Js *ᵥ deriv ω t + ω t ⨯₃ (Js *ᵥ ω t + Aw *ᵥ h t) =
        -(Aw *ᵥ τw t) + τext t →
      τw t = 0 →
      Js *ᵥ deriv ω t + ω t ⨯₃ (Js *ᵥ ω t) =
        τext t - ω t ⨯₃ (Aw *ᵥ h t))

end WantedExt.Physics
