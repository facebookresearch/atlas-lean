/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Classification.LogisticSVM
public import MathlibExt.Analysis.Convex.FinsetSum
public import MathlibExt.Analysis.ODE.MaximalSolution
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Gradient flow for the empirical logistic loss

Continuous-time gradient flow for the empirical logistic loss on a dataset with `±1`
labels: the loss (via `Cslib.MachineLearning.LogisticSVM.logisticNLL`), its explicit
gradient, the global Lipschitz constant `L = ‖Xᵀ * X‖ / 4`, and the unique continuously
differentiable trajectory solving the gradient-flow initial-value problem on `[0, ∞)`.
-/

@[expose] public section

namespace Cslib.MachineLearning.LogisticSVM

open Real Matrix Finset
open scoped Matrix.Norms.L2Operator

/-- The **empirical logistic loss** for `±1` labels: `logisticNLL` with the labels
recoded to `{0, 1}` via `(y + 1) / 2`, so the `k`-th term is
`log (1 + exp zₖ) - ((yₖ + 1) / 2) zₖ` with `z = X w`. For `yₖ = ±1` this equals
`ℓ(yₖ ⟨w, xₖ⟩)` with `ℓ(z) = log (1 + exp (-z))`. -/
noncomputable def logisticLossPM {d n : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (w : Fin d → ℝ) : ℝ :=
  logisticNLL X (fun k => (y k + 1) / 2) w

/-- The **gradient vector field** of the empirical logistic loss:
`-∑ᵢ yᵢ xᵢ / (1 + exp (yᵢ ⟨w, xᵢ⟩))`, written as `-(Xᵀ *ᵥ r)` with
`rᵢ = yᵢ / (1 + exp (yᵢ (X w)ᵢ))`. -/
noncomputable def logisticGradPM {d n : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  -(Xᵀ *ᵥ fun i => y i / (1 + Real.exp (y i * ((X *ᵥ w) i))))

/-- **Gradient flow for the empirical logistic loss.** For `d ≥ 1`, `n ≥ 1`, features
`X` and labels `yᵢ ∈ {-1, +1}`, the loss `logisticLossPM` equals
`∑ₖ log (1 + exp (-yₖ ⟨w, xₖ⟩))`, has gradient `logisticGradPM`, whose gradient field
is globally Lipschitz with `L = ‖Xᵀ * X‖ / 4`, and from every `w₀` there is a unique
continuously differentiable trajectory `w : [0, ∞) → ℝ^d` solving
`ẇ(t) = -∇L(w(t))`, `w(0) = w₀`. The Lipschitz constant follows from
`0 < ℓ''(z) ≤ 1/4`, which gives `0 ⪯ ∇²L ⪯ XᵀX / 4`; global existence and uniqueness
is the globally-Lipschitz Picard–Lindelöf theorem.

Sources: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
Graduate Studies in Mathematics 140, American Mathematical Society (2012), Chapter 2.
`https://doi.org/10.1090/gsm/140`
K. Lyu and J. Li, *Gradient descent maximizes the margin of homogeneous neural
networks*, Eighth International Conference on Learning Representations (ICLR 2020),
Section 3. `https://openreview.net/forum?id=SJeLIgBKPS` -/
theorem_wanted logistic_gradient_flow_exists_unique {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ w : Fin d → ℝ, logisticLossPM X y w
      = ∑ k, Real.log (1 + Real.exp (-(y k * ((X *ᵥ w) k)))))
    ∧ (∀ w : EuclideanSpace ℝ (Fin d),
        HasGradientAt (fun u : EuclideanSpace ℝ (Fin d) => logisticLossPM X y u.ofLp)
          (WithLp.toLp 2 (logisticGradPM X y w.ofLp)) w)
    ∧ LipschitzWith ((1 / 4 : NNReal) * ‖Xᵀ * X‖₊)
        (fun w : EuclideanSpace ℝ (Fin d) => WithLp.toLp 2 (logisticGradPM X y w.ofLp))
    ∧ ∃ w : ℝ → EuclideanSpace ℝ (Fin d), w 0 = w₀
        ∧ ContDiffOn ℝ 1 w (Set.Ici 0)
        ∧ (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivAt w (-WithLp.toLp 2 (logisticGradPM X y (w t).ofLp)) t)
        ∧ ∀ w' : ℝ → EuclideanSpace ℝ (Fin d), w' 0 = w₀ →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivAt w' (-WithLp.toLp 2 (logisticGradPM X y (w' t).ofLp)) t) →
            Set.EqOn w w' (Set.Ici 0)

end Cslib.MachineLearning.LogisticSVM
