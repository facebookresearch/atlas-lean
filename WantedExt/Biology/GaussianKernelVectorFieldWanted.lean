/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Jacobian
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

/-- Diagonal kernel matrix `K = diag(Γ(x, x̃_1), …, Γ(x, x̃_m))`. -/
noncomputable def kernelDiag {k m : ℕ} (w : ℝ) (ctrl : Fin m → Fin k → ℝ)
    (x : Fin k → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j => gaussKernel w x (ctrl j)

/-- Displacement matrix `D = [x - x̃_1, …, x - x̃_m]ᵀ`: row `j` is `x - x̃_j`. -/
def displMatrix {k m : ℕ} (ctrl : Fin m → Fin k → ℝ) (x : Fin k → ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun j b => x b - ctrl j b

/-- Curvature vector of a streamline with velocity `v` and Jacobian `J`:
`κ = (Jv * (v ⬝ v) - v * (v ⬝ Jv)) / ‖v‖⁴`, with `‖v‖⁴ = (v ⬝ᵥ v)²` (`0` at `v = 0`). -/
noncomputable def curvVec {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    Fin k → ℝ :=
  fun a => ((J *ᵥ v) a * (v ⬝ᵥ v) - v a * (v ⬝ᵥ (J *ᵥ v))) / (v ⬝ᵥ v) ^ 2

/-- Curl in dimension 3 from the antisymmetric part of `J`:
`(∇ × f)_i = ε_ijk J_kj`, i.e. `J 2 1 - J 1 2`, `J 0 2 - J 2 0`, `J 1 0 - J 0 1`
(`∂f_z/∂y - ∂f_y/∂z`, `∂f_x/∂z - ∂f_z/∂x`, `∂f_y/∂x - ∂f_x/∂y`). -/
def curl3 (J : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1]

/-- Gene-space field `X ↦ Q f(Qᵀ X)` for principal-axis matrix `Q`. -/
noncomputable def geneField {d k m : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ) (w : ℝ)
    (ctrl coeff : Fin m → Fin k → ℝ) (X : Fin d → ℝ) : Fin d → ℝ :=
  Q *ᵥ kernelField w ctrl coeff (Qᵀ *ᵥ X)

/-- Jacobian, acceleration and curvature of a Gaussian-kernel vector field.
For `f(x) = ∑ j, Γ(x, x̃_j) c_j` with `Γ(x, x̃) = exp(-w‖x - x̃‖²)` and `w > 0`,
the Jacobian is `J(x) = -2w * ∑ j, Γ(x, x̃_j) c_j (x - x̃_j)ᵀ = -2w * CᵀKD`;
the trace of the Jacobian matrix of partial derivatives (`MetaMathlibExt.jacobianMatrix`) is `tr J`;
along a curve `γ` through `x` with velocity `v = f(x)`, `d/dt f(γ t) = Jv`, and for `v ≠ 0`,
`d/dt (f(γ t)/‖f(γ t)‖) = ‖v‖ κ` with `κ = (Jv(v⬝v) - v(v⬝Jv))/‖v‖⁴`; on a streamline these
are its acceleration and its curvature vector; in dimension 3 `curl3` of the Jacobian matrix
of partial derivatives is `curl3` of the analytic Jacobian; in gene-space coordinates the
Jacobian is `G = QJQᵀ`.

Source: X. Qiu et al., "Mapping transcriptomic vector fields of single cells",
Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, STAR Methods,
"Differential geometry analysis of the reconstructed single-cell vector field" and
"Vector Field Reconstruction in the Reproducing Kernel Hilbert Space". -/
public theorem_wanted gaussKernel_jacobian_accel_curvature {k m : ℕ}
    (w : ℝ) (hw : 0 < w) (ctrl coeff : Fin m → Fin k → ℝ) (x : Fin k → ℝ) :
    HasFDerivAt (kernelField w ctrl coeff)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (kernelJacobian w ctrl coeff x))) x
      ∧ kernelJacobian w ctrl coeff x
        = (-2 * w) • ((Matrix.of coeff)ᵀ * kernelDiag w ctrl x * displMatrix ctrl x)
      ∧ (∀ (y : Fin k → ℝ) (b : Fin k),
        DifferentiableAt ℝ (fun z => gaussKernel w z y) x
          ∧ fderiv ℝ (fun z => gaussKernel w z y) x (Pi.single b 1)
            = -2 * w * gaussKernel w x y * (x b - y b))
      ∧ (MetaMathlibExt.jacobianMatrix (kernelField w ctrl coeff) x).trace
        = (kernelJacobian w ctrl coeff x).trace
      ∧ (∀ (γ : ℝ → Fin k → ℝ) (t : ℝ) (v : Fin k → ℝ), γ t = x →
        HasDerivAt γ v t → v = kernelField w ctrl coeff x →
        HasDerivAt (fun s => kernelField w ctrl coeff (γ s))
          (kernelJacobian w ctrl coeff x *ᵥ v) t
          ∧ (v ≠ 0 →
            HasDerivAt (fun s => (Real.sqrt (kernelField w ctrl coeff (γ s) ⬝ᵥ
                kernelField w ctrl coeff (γ s)))⁻¹ • kernelField w ctrl coeff (γ s))
              (Real.sqrt (v ⬝ᵥ v) • curvVec (kernelJacobian w ctrl coeff x) v) t))
      ∧ (∀ (ctrl3 coeff3 : Fin m → Fin 3 → ℝ) (x3 : Fin 3 → ℝ),
        curl3 (MetaMathlibExt.jacobianMatrix (kernelField w ctrl3 coeff3) x3)
          = curl3 (kernelJacobian w ctrl3 coeff3 x3))
      ∧ (∀ {d : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ) (X : Fin d → ℝ),
        Qᵀ * Q = 1 → Qᵀ *ᵥ X = x →
        HasFDerivAt (geneField Q w ctrl coeff)
          (LinearMap.toContinuousLinearMap
            (Matrix.toLin' (Q * kernelJacobian w ctrl coeff x * Qᵀ))) X)

end WantedExt.Biology.GaussianKernelVectorFieldWanted
