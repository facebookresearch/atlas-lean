/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MetaMathlibExt

open scoped Matrix.Norms.Elementwise

/-- **Adjoint formula for an implicitly defined output.** Let `U` and `W` be open parameter
and state–parameter domains, and let `f`, `g`, and `x` be continuously differentiable on their
respective domains. Suppose `(x q, q) ∈ W` and `f (x q, q) = 0` for every `q ∈ U`.
At `p ∈ U`, if the state Jacobian `f_x` is invertible and `lam` satisfies
`f_x.transpose.mulVec lam = g_x`, then the row gradient of `G q = g (x q, q)` is
`g_p - Matrix.vecMul lam f_p`. Scalar outputs are represented by the sole row of a Jacobian
with output space `Fin 1 → ℝ`.

For `A` and `b` continuously differentiable on `U` with `f (y, q) = (A q).mulVec y - b q` on
`W`, the adjoint equation reads `(A p).transpose.mulVec lam = g_x` and the gradient is
`g_p - Matrix.vecMul lam (A_p x - b_p)`. Column `i` of `A_p x` is
`(deriv (fun t : ℝ => A (p + t • Pi.single i 1)) 0).mulVec (x p)`; the state is held fixed
in this parameter derivative. The proof uses that the state Jacobian is `A p`.

Source: S. G. Johnson, *Notes on adjoint methods for 18.335*, updated April 30, 2021,
§2 (linear equations) and §3 (nonlinear equations), equations (1)–(3):
https://math.mit.edu/~stevenj/18.336/adjoint.pdf. -/
theorem_wanted adjoint_gradient_eq
    {M P : ℕ}
    (U : Set (Fin P → ℝ)) (W : Set ((Fin M → ℝ) × (Fin P → ℝ)))
    (f : ((Fin M → ℝ) × (Fin P → ℝ)) → (Fin M → ℝ))
    (g : ((Fin M → ℝ) × (Fin P → ℝ)) → ℝ)
    (x : (Fin P → ℝ) → (Fin M → ℝ))
    (hU : IsOpen U) (hW : IsOpen W)
    (hf : ContDiffOn ℝ 1 f W) (hg : ContDiffOn ℝ 1 g W)
    (hx : ContDiffOn ℝ 1 x U)
    (hgraph : ∀ q ∈ U, (x q, q) ∈ W)
    (hstate : ∀ q ∈ U, f (x q, q) = 0)
    (p : Fin P → ℝ) (hp : p ∈ U)
    (hfx : IsUnit (jacobianMatrix (fun y => f (y, p)) (x p)))
    (lam : Fin M → ℝ)
    (hadjoint : (jacobianMatrix (fun y => f (y, p)) (x p)).transpose.mulVec lam =
      jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p) 0) :
    (jacobianMatrix (fun q => fun _ : Fin 1 => g (x q, q)) p 0 =
      jacobianMatrix (fun q => fun _ : Fin 1 => g (x p, q)) p 0 -
        Matrix.vecMul lam (jacobianMatrix (fun q => f (x p, q)) p)) ∧
    ∀ (A : (Fin P → ℝ) → Matrix (Fin M) (Fin M) ℝ)
      (b : (Fin P → ℝ) → (Fin M → ℝ))
      (hA : ContDiffOn ℝ 1 A U) (hb : ContDiffOn ℝ 1 b U)
      (hlinear : ∀ z ∈ W, f z = (A z.2).mulVec z.1 - b z.2),
      (A p).transpose.mulVec lam =
          jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p) 0 ∧
        jacobianMatrix (fun q => fun _ : Fin 1 => g (x q, q)) p 0 =
          jacobianMatrix (fun q => fun _ : Fin 1 => g (x p, q)) p 0 -
            Matrix.vecMul lam (fun j i =>
              (deriv (fun t : ℝ => A (p + t • Pi.single i 1)) 0).mulVec (x p) j -
                jacobianMatrix b p j i)

end MetaMathlibExt
