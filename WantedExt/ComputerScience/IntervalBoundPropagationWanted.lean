/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Backpropagation
public import Mathlib.Data.Matrix.Mul

/-! # Interval bound propagation for feedforward neural networks -/

namespace Cslib.MachineLearning.IntervalBoundPropagation

open Cslib.MachineLearning.Backpropagation (Net)

public structure Bounds (d : ℕ → ℕ) (L : ℕ) where
  lower : (k : Fin (L + 1)) → EuclideanSpace ℝ (Fin (d k))
  upper : (k : Fin (L + 1)) → EuclideanSpace ℝ (Fin (d k))
  preLower : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1)))
  preUpper : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1)))

public noncomputable def positiveWeights {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => max (W i j) 0

public noncomputable def negativeWeights {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => min (W i j) 0

public noncomputable def midpoint {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i => (u i + l i) / 2

public noncomputable def halfWidth {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i => (u i - l i) / 2

/-- **Interval bound propagation (IBP).** Consider a feedforward network of $L$ affine layers
with a nondecreasing coordinatewise activation $\phi$ after each hidden layer. Start with lower
and upper endpoints $l_0\le u_0$. At a layer with weight matrix $W$, bias $b$ and incoming
endpoints $l,u$, let $W^+_{ij}=\max(W_{ij},0)$ and $W^-_{ij}=\min(W_{ij},0)$. Set
$\mu=(u+l)/2$ and $r=(u-l)/2$. The preactivation endpoints are
$\underline z=W^+l+W^-u+b=W\mu+b-|W|r$ and $\overline z=W^+u+W^-l+b=W\mu+b+|W|r$,
where $|W|$ is entrywise. Use $\phi(\underline z),\phi(\overline z)$ as the next endpoints at a
hidden layer and $\underline z,\overline z$ at the final affine layer. If $L=0$, keep the input
endpoints.

Sources: Gowal et al., *Scalable verified training for provably robust image classification*,
ICCV 2019, Section 3, https://doi.org/10.1109/ICCV.2019.00494; Mirman, Gehr and Vechev,
*Differentiable abstract interpretation for provably robust neural networks*, ICML 2018,
Section 3, https://proceedings.mlr.press/v80/mirman18b.html. -/
public def_wanted interval_bound_propagation {d : ℕ → ℕ} (L : ℕ) (N : Net d)
    (W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1))))
    (φ : ℝ → ℝ) (hφ : Monotone φ)
    (hN : ∀ (k : Fin L) (x : EuclideanSpace ℝ (Fin (d k))) (i : Fin (d (k + 1))),
      N.layer k x i = if k.val + 1 < L then φ ((W k).mulVec x i + b k i)
        else (W k).mulVec x i + b k i)
    (l₀ u₀ : EuclideanSpace ℝ (Fin (d 0))) (h₀ : l₀ ≤ u₀) :
    {s : Bounds d L //
      s.lower 0 = l₀ ∧ s.upper 0 = u₀ ∧
      ∀ (k : Fin L) (i : Fin (d (k + 1))),
        s.preLower k i = (positiveWeights (W k)).mulVec (s.lower k.castSucc) i +
          (negativeWeights (W k)).mulVec (s.upper k.castSucc) i + b k i ∧
        s.preUpper k i = (positiveWeights (W k)).mulVec (s.upper k.castSucc) i +
          (negativeWeights (W k)).mulVec (s.lower k.castSucc) i + b k i ∧
        s.preLower k i = (W k).mulVec (midpoint (s.lower k.castSucc)
          (s.upper k.castSucc)) i + b k i -
          (Matrix.of fun a j => |W k a j|).mulVec
            (halfWidth (s.lower k.castSucc) (s.upper k.castSucc)) i ∧
        s.preUpper k i = (W k).mulVec (midpoint (s.lower k.castSucc)
          (s.upper k.castSucc)) i + b k i +
          (Matrix.of fun a j => |W k a j|).mulVec
            (halfWidth (s.lower k.castSucc) (s.upper k.castSucc)) i ∧
        s.lower k.succ i = (if k.val + 1 < L then φ (s.preLower k i)
          else s.preLower k i) ∧
        s.upper k.succ i = (if k.val + 1 < L then φ (s.preUpper k i)
          else s.preUpper k i)}

end Cslib.MachineLearning.IntervalBoundPropagation
