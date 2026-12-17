/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.DepthSeparationConstruction
public import CSLibExt.MachineLearning.DepthSeparationPieces
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Deep ReLU approximation of squaring and multiplication (wanted statement)

The sawtooth sums `x - ∑_{s=1}^m tentIter s x / 4 ^ s` approximate `x ^ 2` on `[0, 1]`, and
ReLU networks of depth and size `O(m)` compute them; through the polarization identity they
give ReLU networks that multiply two numbers of absolute value at most `M` to accuracy `ε`
with depth and size `O(ln(1/ε))` plus a constant depending on `M`.

The tent map and its iterates are `tent` and `tentIter` of
`CSLibExt/MachineLearning/DepthSeparationConstruction.lean`. A network is a `Net d` whose
first `L` layers are ReLU layers in the sense of `IsReluNetUpTo`, read out by an affine map
of its `L`-th layer, the source's linear output unit; an all-ReLU output layer could not take
the negative values of a product. The network has `d 0` inputs: the vector `inputVec d x`
for one input, and the vector with first coordinate `x` and the others `y` for two.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.DepthSeparation

open Cslib.MachineLearning.Backpropagation Cslib.MachineLearning.DepthSeparationPieces

/-- **Deep ReLU approximation of squaring and multiplication.** Let $g(x) = \min(2x, 2 - 2x)$
on $[0, 1]$ be the tent map, extended by $0$ off $[0, 1]$, let $g_s$ be its $s$-fold iterate,
and for an integer $m \ge 1$ let $f_m(x) = x - \sum_{s=1}^{m} 4^{-s} g_s(x)$ for real $x$.

1. For every $m \ge 1$, $f_m$ is continuous and piecewise linear with finitely many pieces, it
   agrees with $x \mapsto x^2$ at the points $k / 2^m$ with $0 \le k \le 2^m$, and
   $\sup_{x \in [0, 1]} |x^2 - f_m(x)| = 2^{-2m-2}$, the supremum being attained. There is a
   constant $C$ such that for every $m \ge 1$ some ReLU network with one input computes $f_m$
   on $[0, 1]$ with depth at most $C m$, at most $C m$ computation units and at most $C m$
   weights. There is a constant $C'$ such that for every $\varepsilon \in (0, 1)$, with
   $m = \lceil \frac{1}{2} \log_2(1/\varepsilon) \rceil$, $|x^2 - f_m(x)| \le \varepsilon$
   for all $x \in [0, 1]$ and some ReLU network with one input computes $f_m$ on $[0, 1]$ with
   depth at most $B$, at most $B$ computation units and at most $B$ weights, where
   $B = C' (\ln(1/\varepsilon) + 1)$.
2. There is a constant $c_1 > 0$ such that for every $M > 0$ there is a constant $c_2$ such
   that for every $\varepsilon \in (0, 1)$ some ReLU network with two inputs computes a
   function $\tilde\times : \mathbb{R}^2 \to \mathbb{R}$ with
   $|\tilde\times(x, y) - xy| \le \varepsilon$ whenever $|x| \le M$ and $|y| \le M$, and with
   $\tilde\times(x, y) = 0$ for all real $x$ and $y$ with $x = 0$ or $y = 0$, with depth at
   most $B$, at most $B$ computation units and at most $B$ weights, where
   $B = c_1 \ln(1/\varepsilon) + c_2$.

A ReLU network here has $d_0$ inputs and $L$ hidden layers of widths $d_1, \dots, d_L$: each
hidden layer applies the rectified linear unit coordinatewise after an affine map of the
layer before it, and the output is an affine function of the last hidden layer, with no
rectifier, as in the source's networks. The input of a network with one input $x$ has every
coordinate equal to $x$, and that of a network with two inputs $x, y$ has first coordinate
$x$ and every other coordinate $y$. Its depth is $L + 2$, input and output layers included;
it has $d_1 + \dots + d_L + 1$ computation units, the output unit included, and
$\sum_{k=0}^{L-1} (d_k + 1) d_{k+1} + d_L + 1$ weights, counting every connection between
consecutive layers and one bias for each computation unit. The source's networks may also
connect layers that are not consecutive, and its network for $f_m$ (its Fig. 2c) connects the
input and every hidden layer to the output unit. The source does not prove these bounds for
networks without such connections, as they are stated here.

Source: [D. Yarotsky, *Error bounds for approximations with deep ReLU networks* (§2 and §3.1,
Propositions 2 and 3)][yarotsky2017error], for the source's networks. -/
theorem_wanted relu_approx_sq_mul :
    (∀ (m : ℕ) (f : ℝ → ℝ), 1 ≤ m →
      (∀ x, f x = x - ∑ s ∈ Finset.Icc 1 m, tentIter s x / 4 ^ s) →
      Continuous f ∧ (∃ n : ℕ, PiecesLE n f) ∧
      (∀ k : ℕ, k ≤ 2 ^ m → f ((k : ℝ) / 2 ^ m) = ((k : ℝ) / 2 ^ m) ^ 2) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |x ^ 2 - f x| ≤ 1 / 2 ^ (2 * m + 2)) ∧
      ∃ x ∈ Set.Icc (0 : ℝ) 1, |x ^ 2 - f x| = 1 / 2 ^ (2 * m + 2)) ∧
    (∃ C : ℕ, ∀ (m : ℕ) (f : ℝ → ℝ), 1 ≤ m →
      (∀ x, f x = x - ∑ s ∈ Finset.Icc 1 m, tentIter s x / 4 ^ s) →
      ∃ (d : ℕ → ℕ) (N : Net d) (L : ℕ) (a : Fin (d L) → ℝ) (b : ℝ),
        d 0 = 1 ∧ IsReluNetUpTo d N L ∧
        L + 2 ≤ C * m ∧
        (∑ k ∈ Finset.Icc 1 L, d k) + 1 ≤ C * m ∧
        (∑ k ∈ Finset.range L, (d k + 1) * d (k + 1)) + d L + 1 ≤ C * m ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, (∑ j, a j * N.forward L (inputVec d x) j) + b = f x) ∧
    (∃ C : ℝ, ∀ (ε : ℝ) (m : ℕ) (f : ℝ → ℝ), 0 < ε → ε < 1 →
      m = ⌈Real.logb 2 (1 / ε) / 2⌉₊ →
      (∀ x, f x = x - ∑ s ∈ Finset.Icc 1 m, tentIter s x / 4 ^ s) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |x ^ 2 - f x| ≤ ε) ∧
      ∃ (d : ℕ → ℕ) (N : Net d) (L : ℕ) (a : Fin (d L) → ℝ) (b : ℝ),
        d 0 = 1 ∧ IsReluNetUpTo d N L ∧
        ((L + 2 : ℕ) : ℝ) ≤ C * (Real.log (1 / ε) + 1) ∧
        (((∑ k ∈ Finset.Icc 1 L, d k) + 1 : ℕ) : ℝ) ≤ C * (Real.log (1 / ε) + 1) ∧
        (((∑ k ∈ Finset.range L, (d k + 1) * d (k + 1)) + d L + 1 : ℕ) : ℝ) ≤
          C * (Real.log (1 / ε) + 1) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, (∑ j, a j * N.forward L (inputVec d x) j) + b = f x) ∧
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ M : ℝ, 0 < M → ∃ c₂ : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (d : ℕ → ℕ) (N : Net d) (L : ℕ) (a : Fin (d L) → ℝ) (b : ℝ),
        d 0 = 2 ∧ IsReluNetUpTo d N L ∧
        ((L + 2 : ℕ) : ℝ) ≤ c₁ * Real.log (1 / ε) + c₂ ∧
        (((∑ k ∈ Finset.Icc 1 L, d k) + 1 : ℕ) : ℝ) ≤ c₁ * Real.log (1 / ε) + c₂ ∧
        (((∑ k ∈ Finset.range L, (d k + 1) * d (k + 1)) + d L + 1 : ℕ) : ℝ) ≤
          c₁ * Real.log (1 / ε) + c₂ ∧
        (∀ x y : ℝ, |x| ≤ M → |y| ≤ M →
          |(∑ j, a j * N.forward L
              (WithLp.toLp 2 fun i : Fin (d 0) => if (i : ℕ) = 0 then x else y) j) + b -
            x * y| ≤ ε) ∧
        ∀ x y : ℝ, x = 0 ∨ y = 0 →
          (∑ j, a j * N.forward L
              (WithLp.toLp 2 fun i : Fin (d 0) => if (i : ℕ) = 0 then x else y) j) + b = 0

end Cslib.MachineLearning.DepthSeparation
