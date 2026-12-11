/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralTangentKernel
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Order.Filter.Curry
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Cslib.MachineLearning.NeuralTangentKernel

open MeasureTheory Filter

namespace InfiniteWidth

/-- Width at level `l`: the input dimension `d` at zero, the positive hidden width
`n ⟨l - 1, ...⟩` for `1 ≤ l ≤ L`, and one for `l > L`, including the scalar output. -/
def width (L d : ℕ) (n : Fin L → ℕ+) (l : ℕ) : ℕ :=
  if h0 : l = 0 then d else if h : l ≤ L then n ⟨l - 1, by omega⟩ else 1

/-- A parameter index consists of an affine-layer index `l : Fin (L + 1)`, a receiving-unit
index in level `l + 1`, and an optional incoming-unit index in level `l`.
The last component `none` denotes a bias; `some j` denotes the weight from incoming unit `j`. -/
abbrev ParameterIndex (L d : ℕ) (n : Fin L → ℕ+) :=
  Σ l : Fin (L + 1), Fin (width L d n (l + 1)) × Option (Fin (width L d n l))

abbrev Parameters (L d : ℕ) (n : Fin L → ℕ+) :=
  EuclideanSpace ℝ (Fin (Fintype.card (ParameterIndex L d n)))

/-- Layer values in NTK parameterization. At level zero these are the input coordinates.
For affine layer `l ≤ L`, the receiving unit has preactivation
`z = (∑ j, Wᵢⱼ * αⱼ) / Real.sqrt (width L d n l) + β * bᵢ`, where `α` is the preceding
level's value and `W` and `b` are the corresponding coordinates of `θ`.
The value is `σ z` on hidden levels `1` through `L`, `z` at the scalar output level `L + 1`,
and zero beyond the output. -/
noncomputable def layerValues (L d : ℕ) (n : Fin L → ℕ+) (σ : ℝ → ℝ)
    (β : ℝ) (θ : Parameters L d n) (x : Fin d → ℝ) :
    (l : ℕ) → Fin (width L d n l) → ℝ
  | 0 => fun i => x ⟨i, by simpa [width] using i.isLt⟩
  | l + 1 => fun i =>
      if h : l ≤ L then
        let p := Fintype.equivFin (ParameterIndex L d n)
        let z := (∑ j : Fin (width L d n l),
          θ (p ⟨⟨l, by omega⟩, i, some j⟩) * layerValues L d n σ β θ x l j) /
            Real.sqrt (width L d n l) + β * θ (p ⟨⟨l, by omega⟩, i, none⟩)
        if l = L then z else σ z
      else 0

noncomputable def output (L d : ℕ) (n : Fin L → ℕ+) (σ : ℝ → ℝ)
    (β : ℝ) (θ : Parameters L d n) (x : Fin d → ℝ) : ℝ :=
  layerValues L d n σ β θ x (L + 1) ⟨0, by simp [width]⟩

/-- The off-diagonal entry of the existing empirical NTK on the two input evaluations. -/
noncomputable def empirical (L d : ℕ) (n : Fin L → ℕ+) (σ : ℝ → ℝ)
    (β : ℝ) (θ : Parameters L d n) (x y : Fin d → ℝ) : ℝ :=
  ntk (Fintype.card (ParameterIndex L d n)) 2
    (fun θ' => WithLp.toLp 2 (fun i : Fin 2 =>
      output L d n σ β θ' (if i = 0 then x else y))) θ 0 1

/-- Sequential-width filter with nested eventual quantification over sufficiently large
positive integers (`atTop` on `ℕ+`) at each width. The last width is outermost and the first
is innermost: a threshold for an inner width may depend on the fixed outer widths.
Thus the first hidden width tends to infinity first, rather than all widths simultaneously.
At depth zero this is the pure filter on the unique empty tuple. -/
def sequentialWidths : (L : ℕ) → Filter (Fin L → ℕ+)
  | 0 => pure (fun i => Fin.elim0 i)
  | L + 1 => (atTop.curry (sequentialWidths L)).map (fun p => Fin.snoc p.2 p.1)

/-- Let `x₀ = x`, `x₁ = y`, and `S i j = K xᵢ xⱼ` be the two-point matrix.
When `S` is positive semidefinite, `gaussianPair K x y` is the centered Gaussian law with
covariance `S`; singular matrices are allowed. If `S` is not positive semidefinite,
Mathlib's `multivariateGaussian 0 S` is the point mass at zero. -/
noncomputable def gaussianPair {d : ℕ} (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (x y : Fin d → ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j => K (if i = 0 then x else y) (if j = 0 then x else y)
  ProbabilityTheory.multivariateGaussian 0 S

noncomputable def nextCovariance {d : ℕ} (σ : ℝ → ℝ) (β : ℝ)
    (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) : ℝ :=
  (∫ z, σ (z 0) * σ (z 1) ∂gaussianPair K x y) + β ^ 2

noncomputable def derivativeCovariance {d : ℕ} (σ : ℝ → ℝ)
    (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∫ z, deriv σ (z 0) * deriv σ (z 1) ∂gaussianPair K x y

/-- At index `l`, the pair consists of the covariance `Σ⁽ˡ⁺¹⁾` and NTK `Θ∞⁽ˡ⁺¹⁾`.
Both start at `K x y = (∑ j, x j * y j) / d + β ^ 2` at index zero.
Given the preceding pair `(Σ, Θ)`, the next covariance is
`S x y = E[σ(u) * σ(v)] + β ^ 2`, and the next NTK is
`Θ x y * E[deriv σ(u) * deriv σ(v)] + S x y`, with `(u, v)` distributed according to
`gaussianPair Σ x y`. Thus index `L` gives the output-level limiting kernels. -/
noncomputable def limitingKernels (d : ℕ) (σ : ℝ → ℝ) (β : ℝ) :
    ℕ → (((Fin d → ℝ) → (Fin d → ℝ) → ℝ) ×
      ((Fin d → ℝ) → (Fin d → ℝ) → ℝ))
  | 0 =>
      let K := fun x y : Fin d → ℝ => (∑ j, x j * y j) / d + β ^ 2
      (K, K)
  | l + 1 =>
      let previous := limitingKernels d σ β l
      let S := nextCovariance σ β previous.1
      (S, fun x y => previous.2 x y * derivativeCovariance σ previous.1 x y + S x y)

end InfiniteWidth

open InfiniteWidth

/-- **Infinite-width limit of the neural tangent kernel.** An `L ≥ 1` hidden-layer network
with input dimension `d ≥ 1`, positive hidden widths, scalar output, Lipschitz activation,
and positive bias scale has a deterministic positive-semidefinite limiting NTK at independent
standard Gaussian initialization of every weight and bias. The limit is the Gaussian covariance
and NTK recursion in `limitingKernels`. Convergence in probability is expressed using the
width-dependent Gaussian laws: for each positive error tolerance, failure probabilities tend
to zero along `sequentialWidths`, taking the first hidden width to infinity first.

The covariance kernels are positive semidefinite at every level, so `gaussianPair` uses genuine
covariances, including singular ones. `deriv σ` is the almost-everywhere derivative of the
Lipschitz activation, assigned zero where no derivative exists, as are the coordinate derivatives
in the empirical NTK.

Source: A. Jacot, F. Gabriel, and C. Hongler, *Neural tangent kernel: convergence and
generalization in neural networks*, NeurIPS 2018, Theorem 1.
https://proceedings.neurips.cc/paper/2018/hash/5a4be1fa34e62bb8a6ec6b91d2462f5a-Abstract.html -/
theorem_wanted infinite_width_limit (L d : ℕ) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (σ : ℝ → ℝ) (C : NNReal) (hσ : LipschitzWith C σ) (β : ℝ) (hβ : 0 < β) :
    (∀ l ≤ L, ∀ (m : ℕ) (X : Fin m → Fin d → ℝ),
      Matrix.PosSemidef (fun i j : Fin m => (limitingKernels d σ β l).1 (X i) (X j))) ∧
    (∀ (m : ℕ) (X : Fin m → Fin d → ℝ),
      Matrix.PosSemidef (fun i j : Fin m => (limitingKernels d σ β L).2 (X i) (X j))) ∧
    (∀ (x y : Fin d → ℝ) (ε : ℝ), 0 < ε →
      Tendsto (fun n : Fin L → ℕ+ =>
        ProbabilityTheory.stdGaussian (Parameters L d n)
          {θ | ε < |empirical L d n σ β θ x y - (limitingKernels d σ β L).2 x y|})
        (sequentialWidths L) (nhds 0))

end Cslib.MachineLearning.NeuralTangentKernel

end
