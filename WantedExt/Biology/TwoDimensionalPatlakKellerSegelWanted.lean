/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted

open MeasureTheory
open scoped BigOperators

/-- The plane `ℝ²`, as a Euclidean space, so that `‖·‖` is the Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Total mass `M = ∫ u₀`. -/
noncomputable def mass (u₀ : Plane → ℝ) : ℝ :=
  ∫ x, u₀ x ∂volume

/-- First partial derivative along coordinate `i`, via `deriv`. -/
noncomputable def pderiv (f : Plane → ℝ) (x : Plane) (i : Fin 2) : ℝ :=
  deriv (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ))) 0

/-- Second partial derivative `∂²f / ∂xᵢ²` at `x`, via iterated `deriv`. -/
noncomputable def secondPartial (f : Plane → ℝ) (x : Plane) (i : Fin 2) : ℝ :=
  deriv (fun t : ℝ => pderiv f (x + t • EuclideanSpace.single i (1 : ℝ)) i) 0

/-- Coordinate Laplacian on the plane: `Δf(x) = ∑ᵢ ∂²f/∂xᵢ²(x)`, the sum over the two coordinates of
`secondPartial f x i`. -/
noncomputable def laplacian (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i : Fin 2, secondPartial f x i

/-- Coordinate gradient on the plane: `∇f(x) = (∂f/∂x₁(x), ∂f/∂x₂(x))`, the vector of the partial
derivatives `pderiv f x i`. -/
noncomputable def grad (f : Plane → ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i => pderiv f x i)

/-- Coordinate divergence of a planar vector field: `∇ · F(x) = ∑ᵢ ∂Fᵢ/∂xᵢ(x)`, the sum over the two
coordinates of `pderiv (fun y => F y i) x i`. -/
noncomputable def divergence (F : Plane → Plane) (x : Plane) : ℝ :=
  ∑ i : Fin 2, pderiv (fun y => F y i) x i

/-- Chemotactic divergence `∇ · (u ∇ v)` at `x`. -/
noncomputable def chemotaxisDiv (u v : Plane → ℝ) (x : Plane) : ℝ :=
  divergence (fun y => WithLp.toLp 2 (fun i => u y * grad v y i)) x

/-- Two-dimensional Newtonian logarithmic potential of a density `w`:
`(N ∗ w)(x) = -(2π)⁻¹ ∫ ln‖x - y‖ w(y) dy`. -/
noncomputable def newtonPotential (w : Plane → ℝ) (x : Plane) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ y, Real.log ‖x - y‖ * w y ∂volume

/-- Time derivative `∂ₜu` at `(x, t)`. -/
noncomputable def timeDeriv (u : Plane → ℝ → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => u x s) t

/-- Mass-preserving parabolic dilation of the cell density:
`u_λ(x, t) = λ² u(λx, λ²t)`. -/
noncomputable def rescaledCell (u : Plane → ℝ → ℝ) (lam : ℝ) : Plane → ℝ → ℝ :=
  fun x t => lam ^ 2 * u (lam • x) (lam ^ 2 * t)

/-- Parabolic dilation of the initial density: `u₀,λ(x) = λ² u₀(λx)`. -/
noncomputable def rescaledInitial (u₀ : Plane → ℝ) (lam : ℝ) : Plane → ℝ :=
  fun x => lam ^ 2 * u₀ (lam • x)

/-- Classical solution of the whole-plane parabolic–elliptic Patlak–Keller–Segel
system on `ℝ² × (0, T)` with sensitivity `χ` and initial data `u₀`: nonnegative
cell density with the given initial value at `t = 0`, attained in `L¹` as
`t → 0⁺`; integrable time slices; `C²` spatial regularity of the time slices and
differentiability in time, so every `deriv` below is a genuine derivative;
integrable logarithmic kernel so the Newtonian convolution is meaningful; exact
Newtonian representation of `v`; the Poisson equation `-Δv = u`; and the
parabolic equation `∂ₜu = Δu - χ ∇ · (u ∇v)`. -/
def IsPKSSolution (χ : ℝ) (u₀ : Plane → ℝ) (T : ℝ)
    (u v : Plane → ℝ → ℝ) : Prop :=
  (∀ x t, t ∈ Set.Ioo 0 T → 0 ≤ u x t) ∧
  (∀ x, u x 0 = u₀ x) ∧
  (Filter.Tendsto (fun t => eLpNorm (fun x => u x t - u₀ x) 1 volume)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
  (∀ t, t ∈ Set.Ioo 0 T → Integrable (fun y => u y t) volume) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → ContDiffAt ℝ 2 (fun y => u y t) x) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → ContDiffAt ℝ 2 (fun y => v y t) x) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → DifferentiableAt ℝ (fun s => u x s) t) ∧
  (∀ x t, t ∈ Set.Ioo 0 T →
    Integrable (fun y => Real.log ‖x - y‖ * u y t) volume) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → v x t = newtonPotential (fun y => u y t) x) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → -laplacian (fun y => v y t) x = u x t) ∧
  (∀ x t, t ∈ Set.Ioo 0 T →
    timeDeriv u x t = laplacian (fun y => u y t) x -
      χ * chemotaxisDiv (fun y => u y t) (fun y => v y t) x)

/-- **Scale invariance of the two-dimensional parabolic–elliptic Patlak–Keller–Segel system.**
Fix sensitivity `χ > 0` and nonnegative initial
density `u₀ ∈ L¹₊(ℝ²)` with positive total mass `M = ∫ u₀ > 0`. For cell density
`u ≥ 0` and potential `v` on `ℝ² × (0, T)` satisfying `∂ₜu = Δu - χ ∇ · (u ∇v)`,
`-Δv = u`, `u(·, 0) = u₀` with `L¹` initial trace, with `v` given by the
logarithmic convolution `v(x, t) = -(2π)⁻¹ ∫ ln|x - y| u(y, t) dy` for the
Euclidean norm, the mass-preserving parabolic dilation `u_λ(x, t) = λ² u(λx, λ²t)`
(`λ > 0`) preserves the total mass and the system: `∫ u₀,λ = ∫ u₀`, and
`(u_λ, N ∗ u_λ)` solves the system on `ℝ² × (0, T / λ²)` with initial data `u₀,λ`,
where the rescaled potential is the Newtonian potential of the rescaled density.
The exponent `2` is the `L¹`-critical scaling in dimension `2`. Integrability of
the time slices and of the logarithmic kernel, `C²` spatial regularity, and the
`L¹` initial trace are the source-backed regularity making the mass, the
derivatives, and the convolution meaningful.

Sources: E. F. Keller and L. A. Segel, "Initiation of slime mold aggregation
viewed as an instability", Journal of Theoretical Biology 26(3) (1970), 399–415,
https://doi.org/10.1016/0022-5193(70)90092-5; J. Dolbeault and B. Perthame,
"Optimal critical mass in the two dimensional Keller–Segel model in ℝ²",
Comptes Rendus Mathématique 339(9) (2004), 611–616, Eqs. (1)–(2),
https://doi.org/10.1016/j.crma.2004.08.011. -/
public theorem_wanted parabolic_scaling_invariance
    (χ : ℝ) (hχ : 0 < χ)
    (u₀ : Plane → ℝ)
    (hu₀_nonneg : ∀ x, 0 ≤ u₀ x)
    (hu₀_mem : MemLp u₀ 1 volume)
    (hM : 0 < mass u₀)
    (T : ℝ) (hT : 0 < T)
    (u v : Plane → ℝ → ℝ)
    (hsol : IsPKSSolution χ u₀ T u v)
    (lam : ℝ) (hlam : 0 < lam) :
    mass (rescaledInitial u₀ lam) = mass u₀ ∧
    IsPKSSolution χ (rescaledInitial u₀ lam) (T / lam ^ 2)
      (rescaledCell u lam)
      (fun x t => newtonPotential (fun y => rescaledCell u lam y t) x)

end WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted
