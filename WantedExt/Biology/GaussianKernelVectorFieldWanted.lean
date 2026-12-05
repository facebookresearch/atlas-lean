/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace WantedExt.Biology.GaussianKernelVectorFieldWanted

open Matrix

/-- Gaussian kernel `Γ(x, y) = exp(-w * ‖x - y‖²)`: the sum of squares is the
squared Euclidean norm of `x - y`. -/
noncomputable def gaussKernel {k : ℕ} (w : ℝ) (x y : Fin k → ℝ) : ℝ :=
  Real.exp (-w * ∑ i, (x i - y i) ^ 2)

/-- Finite Gaussian-kernel vector field `f(x) = ∑ j, Γ(x, x̃_j) * c_j` with control
points `ctrl` and coefficient vectors `coeff`, as produced by kernel regression of
velocities in a reproducing kernel Hilbert space. -/
noncomputable def kernelField {k m : ℕ} (w : ℝ) (ctrl coeff : Fin m → Fin k → ℝ)
    (x : Fin k → ℝ) : Fin k → ℝ :=
  fun a => ∑ j, gaussKernel w x (ctrl j) * coeff j a

/-- Analytic Jacobian matrix of `kernelField`, entry form of
`J(x) = -2w * ∑ j, Γ(x, x̃_j) * c_j * (x - x̃_j)ᵀ`. -/
noncomputable def kernelJacobian {k m : ℕ} (w : ℝ) (ctrl coeff : Fin m → Fin k → ℝ)
    (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b =>
    -2 * w * (∑ j, gaussKernel w x (ctrl j) * coeff j a * (x b - ctrl j b))

/-- Coefficient matrix `C = [c_1, …, c_m]ᵀ`: row `j` is the coefficient vector `c_j`. -/
def coeffMatrix {k m : ℕ} (coeff : Fin m → Fin k → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun j a => coeff j a

/-- Diagonal kernel matrix `K = diag(Γ(x, x̃_1), …, Γ(x, x̃_m))`. -/
noncomputable def kernelDiag {k m : ℕ} (w : ℝ) (ctrl : Fin m → Fin k → ℝ)
    (x : Fin k → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j => gaussKernel w x (ctrl j)

/-- Displacement matrix `D = [x - x̃_1, …, x - x̃_m]ᵀ`: row `j` is `x - x̃_j`. -/
def displMatrix {k m : ℕ} (ctrl : Fin m → Fin k → ℝ) (x : Fin k → ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun j b => x b - ctrl j b

/-- Divergence of a vector field with Jacobian `J`: `∇ ⬝ f = tr J`. -/
def divergenceOf {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) : ℝ := J.trace

/-- Standard divergence of a vector field from partial derivatives:
`∑ a, ∂f_a/∂x_a`, the sum of diagonal partials as in Mathlib's divergence theorem. -/
noncomputable def divergenceStd {k : ℕ} (f : (Fin k → ℝ) → Fin k → ℝ)
    (x : Fin k → ℝ) : ℝ :=
  ∑ a, fderiv ℝ (fun z => f z a) x (Pi.single a 1)

/-- Acceleration along a streamline with velocity `v` and Jacobian `J`: `a = J v`. -/
def accelVec {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) : Fin k → ℝ :=
  J *ᵥ v

/-- Euclidean norm `‖v‖ = √(v ⬝ᵥ v)` of a coordinate vector. -/
noncomputable def eNorm {k : ℕ} (v : Fin k → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- Curvature vector of a streamline with velocity `v` and Jacobian `J`:
`κ = (Jv * (v ⬝ v) - v * (v ⬝ Jv)) / ‖v‖⁴`, with `‖v‖⁴ = (v ⬝ᵥ v)²`. -/
noncomputable def curvVec {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    Fin k → ℝ :=
  fun a => ((J *ᵥ v) a * (v ⬝ᵥ v) - v a * (v ⬝ᵥ (J *ᵥ v))) / (v ⬝ᵥ v) ^ 2

/-- Curl in dimension 3 from the antisymmetric part of `J`:
`(∇ × f)_i = ε_ijk J_kj`, i.e. `J 2 1 - J 1 2`, `J 0 2 - J 2 0`, `J 1 0 - J 0 1`
(`∂f_z/∂y - ∂f_y/∂z`, `∂f_x/∂z - ∂f_z/∂x`, `∂f_y/∂x - ∂f_x/∂y`). -/
def curl3 (J : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1]

/-- Standard curl of a three-dimensional vector field from partial derivatives:
`(∂f_z/∂y - ∂f_y/∂z, ∂f_x/∂z - ∂f_z/∂x, ∂f_y/∂x - ∂f_x/∂y)`. -/
noncomputable def curl3Std (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![fderiv ℝ (fun z => f z 2) x (Pi.single 1 1)
      - fderiv ℝ (fun z => f z 1) x (Pi.single 2 1),
    fderiv ℝ (fun z => f z 0) x (Pi.single 2 1)
      - fderiv ℝ (fun z => f z 2) x (Pi.single 0 1),
    fderiv ℝ (fun z => f z 1) x (Pi.single 0 1)
      - fderiv ℝ (fun z => f z 0) x (Pi.single 1 1)]

/-- Gene-space field `X ↦ Q f(Qᵀ X)` for principal-axis matrix `Q`. -/
noncomputable def geneField {d k m : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ) (w : ℝ)
    (ctrl coeff : Fin m → Fin k → ℝ) (X : Fin d → ℝ) : Fin d → ℝ :=
  Q *ᵥ kernelField w ctrl coeff (Qᵀ *ᵥ X)

/-- Gene-space Jacobian `G = Q J Qᵀ`: `G_ij` is the sensitivity of the velocity of
gene `i` to the expression of gene `j`. -/
def geneJacobian {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Q * J * Qᵀ

/-- Jacobian, acceleration and curvature of a Gaussian-kernel vector field.
For `f(x) = ∑ j, Γ(x, x̃_j) c_j` with `Γ(x, x̃) = exp(-w‖x - x̃‖²)` and `w > 0`,
the Jacobian is `J(x) = -2w * ∑ j, Γ(x, x̃_j) c_j (x - x̃_j)ᵀ = -2w * CᵀKD`;
the standard divergence `∑ a, ∂f_a/∂x_a` is `tr J` (`divergenceOf`);
along a curve through `x` with velocity `v = f(x)`, the acceleration is `Jv`,
and for `v ≠ 0` the curvature vector `κ = (1/‖v‖) d/dt (v/‖v‖)` equals
`(Jv(v⬝v) - v(v⬝Jv))/‖v‖⁴`; in dimension 3 the standard curl is `curl3` of the
analytic Jacobian; in gene-space coordinates the Jacobian is `G = QJQᵀ`.
The sign-of-divergence remarks for attracting fixed points are background context,
not formalized here.

Source: X. Qiu et al., "Mapping transcriptomic vector fields of single cells",
Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, STAR Methods,
"Differential geometry analysis of the reconstructed single-cell vector field" and
"Vector Field Reconstruction in the Reproducing Kernel Hilbert Space". -/
public theorem_wanted gaussKernel_jacobian_accel_curvature {k m : ℕ}
    (w : ℝ) (hw : 0 < w) (ctrl coeff : Fin m → Fin k → ℝ) (x : Fin k → ℝ) :
    HasFDerivAt (kernelField w ctrl coeff)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (kernelJacobian w ctrl coeff x))) x
      ∧ kernelJacobian w ctrl coeff x
        = (-2 * w) • ((coeffMatrix coeff)ᵀ * kernelDiag w ctrl x * displMatrix ctrl x)
      ∧ (∀ (y : Fin k → ℝ) (b : Fin k),
        DifferentiableAt ℝ (fun z => gaussKernel w z y) x
          ∧ fderiv ℝ (fun z => gaussKernel w z y) x (Pi.single b 1)
            = -2 * w * gaussKernel w x y * (x b - y b))
      ∧ divergenceStd (kernelField w ctrl coeff) x
        = divergenceOf (kernelJacobian w ctrl coeff x)
      ∧ (∀ (γ : ℝ → Fin k → ℝ) (t : ℝ) (v : Fin k → ℝ), γ t = x →
        HasDerivAt γ v t → v = kernelField w ctrl coeff x →
        HasDerivAt (fun s => kernelField w ctrl coeff (γ s))
          (accelVec (kernelJacobian w ctrl coeff x) v) t
          ∧ (v ≠ 0 →
            HasDerivAt (fun s => (eNorm (kernelField w ctrl coeff (γ s)))⁻¹
              • kernelField w ctrl coeff (γ s))
              ((eNorm v) • curvVec (kernelJacobian w ctrl coeff x) v) t))
      ∧ (∀ (ctrl3 coeff3 : Fin m → Fin 3 → ℝ) (x3 : Fin 3 → ℝ),
        curl3Std (kernelField w ctrl3 coeff3) x3
          = curl3 (kernelJacobian w ctrl3 coeff3 x3))
      ∧ (∀ {d : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ) (X : Fin d → ℝ),
        Qᵀ * Q = 1 → Qᵀ *ᵥ X = x →
        HasFDerivAt (geneField Q w ctrl coeff)
          (LinearMap.toContinuousLinearMap
            (Matrix.toLin' (geneJacobian Q (kernelJacobian w ctrl coeff x)))) X)

end WantedExt.Biology.GaussianKernelVectorFieldWanted
