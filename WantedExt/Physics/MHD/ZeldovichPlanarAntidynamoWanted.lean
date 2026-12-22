/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Zel'dovich's planar antidynamo theorem -/

open Filter Topology MeasureTheory

namespace WantedExt.Physics.MHD

open WantedExt.Physics.AstrophysicalFluids

/-- **Zel'dovich's planar antidynamo theorem.** Let `η > 0` and let `u(x, y, t)` be a smooth
planar velocity field on `ℝ³`: independent of `z`, with `u_z ≡ 0`, `∇ · u = 0`, and `u` and its
derivative bounded. Let `B` be a `C²` magnetic field with `∫|B(t)|² < ∞` and
`∫|DB(t)|² < ∞` for every `t ≥ 0`, obeying `∂ₜB = ∇ × (u × B) + η∇²B`, `∇ · B = 0` for `t > 0`
(`mhdInductionOn`). Then

* `B_z` satisfies the source-free advection–diffusion equation `∂ₜB_z + u · ∇B_z = η∇²B_z`;
* `t ↦ ∫ B_z(t)²` is nonincreasing on `t ≥ 0`, and `∫ B_z(t)² → 0`;
* `∫ |B(t)|² → 0` as `t → ∞`: no planar incompressible flow maintains a magnetic field.

Sources: Ya. B. Zel'dovich, "The magnetic field in the two-dimensional motion of a conducting
turbulent liquid", Soviet Physics JETP 4 (1957), 460–462; H. K. Moffatt, *Magnetic Field
Generation in Electrically Conducting Fluids*, Cambridge University Press (1978),
ISBN 0-521-21640-0. -/
public theorem_wanted zeldovich_planar_antidynamo (η : ℝ) (hη : 0 < η)
    (u B : ℝ → fluidE3 → fluidE3)
    (hu : ContDiff ℝ 2 (fun z : ℝ × fluidE3 => u z.1 z.2))
    (hplanar : ∀ t (x y : fluidE3), x 0 = y 0 → x 1 = y 1 → u t x = u t y)
    (huz : ∀ t x, u t x 2 = 0) (hdiv : ∀ t x, fluidDiv (u t) x = 0)
    (hub : ∃ C : ℝ, ∀ t x, ‖u t x‖ ≤ C ∧ ‖fderiv ℝ (u t) x‖ ≤ C)
    (hB : ContDiff ℝ 2 (fun z : ℝ × fluidE3 => B z.1 z.2))
    (hL2 : ∀ t, 0 ≤ t → Integrable (fun x => ‖B t x‖ ^ 2) ∧
      Integrable (fun x => ‖fderiv ℝ (B t) x‖ ^ 2))
    (hind : mhdInductionOn η u B Set.univ (Set.Ici 0)) :
    (∀ t, 0 < t → ∀ x,
      deriv (fun s => B s x 2) t + fluidDot (u t x) (fluidGrad (fun y => B t y 2) x) =
        η * fluidLaplacian (fun y => B t y 2) x) ∧
    AntitoneOn (fun t => ∫ x, B t x 2 ^ 2) (Set.Ici 0) ∧
    Tendsto (fun t => ∫ x, B t x 2 ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun t => ∫ x, ‖B t x‖ ^ 2) atTop (𝓝 0)

end WantedExt.Physics.MHD
