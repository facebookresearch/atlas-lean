/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.MatrixPowersDecay
public import MathlibExt.LinearAlgebra.Matrix.SplittingIteration
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.Logic.Function.Iterate

@[expose] public section

open Filter
open scoped Matrix.Norms.Operator Topology

namespace Matrix

/-- **Convergence of stationary iterations.** For a finite complex square matrix `G`,
spectral radius less than one makes `1 - G` nonsingular and gives, for each forcing vector,
a unique fixed point reached from every starting vector. At every natural index `k`,
including zero, the error is `G ^ k` applied to the initial error. Conversely, convergence
for every forcing vector and every starting vector implies spectral radius less than one.
The corresponding splitting iteration converges for every right-hand side and start
exactly when its iteration matrix has spectral radius less than one.

The norm bound is stated for every submultiplicative complex algebra norm, which includes
every induced operator norm: the spectral radius is at most that norm, and a norm below
one suffices. Limits use the usual finite-dimensional topology. The index type may be empty.

Sources: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
§4.2.1, Theorem 4.1 and Corollary 4.2,
<https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>;
J. W. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024,
Lecture 12, *Splitting Methods*, 12 November 2024,
<https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>. -/
theorem_wanted stationary_iteration_convergence
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) :
    (spectralRadius ℂ G < 1 →
      IsUnit (1 - G).det ∧
      ∀ f : ι → ℂ, ∃ xstar : ι → ℂ,
        (xstar = G.mulVec xstar + f ∧
          ∀ y : ι → ℂ, y = G.mulVec y + f → y = xstar) ∧
        ∀ x₀ : ι → ℂ,
          Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀)
            atTop (𝓝 xstar) ∧
          ∀ k : ℕ, (fun x ↦ G.mulVec x + f)^[k] x₀ - xstar =
            (G ^ k).mulVec (x₀ - xstar)) ∧
    ((∀ (f x₀ : ι → ℂ), ∃ l : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀) atTop (𝓝 l)) →
      spectralRadius ℂ G < 1) ∧
    (∀ (A : Matrix ι ι ℂ) (s : Splitting A),
      (∀ (b x₀ : ι → ℂ), ∃ l : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (s.step b)^[k] x₀) atTop (𝓝 l)) ↔
      spectralRadius ℂ s.iterationMatrix < 1) ∧
    (∀ p : AlgebraNorm ℂ (Matrix ι ι ℂ),
      spectralRadius ℂ G ≤ ENNReal.ofReal (p G)) ∧
    ((∃ p : AlgebraNorm ℂ (Matrix ι ι ℂ), p G < 1) → spectralRadius ℂ G < 1)

end Matrix
