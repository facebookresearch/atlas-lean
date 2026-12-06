/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.RCLike.Basic

namespace InformationTheory

/-- Discrete convolution with a summable kernel is bounded-input bounded-output
stable: its series converge absolutely, satisfy the pointwise norm bound, and
form a bounded linear operator commuting with integer translations. The kernel
is the first argument of the continuous bilinear map. Bounded sequences use the
supremum norm on `lp (fun _ : ℤ => F) ⊤`.

Source: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal
Processing*, Cambridge University Press, 2014, Section 3.3, Theorem 3.8,
pp. 208–209. The bilinear, vector-valued statement generalizes the scalar
sufficiency result; only the output space is assumed complete. -/
theorem_wanted discreteConvolutionBIBOStability
    {𝕂 E F G : Type*} [RCLike 𝕂]
    [NormedAddCommGroup E] [NormedSpace 𝕂 E]
    [NormedAddCommGroup F] [NormedSpace 𝕂 F]
    [NormedAddCommGroup G] [NormedSpace 𝕂 G] [CompleteSpace G]
    (M : E →L[𝕂] F →L[𝕂] G) (h : ℤ → E)
    (hh : Summable (fun k : ℤ => ‖h k‖)) :
    ∃ C : lp (fun _ : ℤ => F) ⊤ →L[𝕂] lp (fun _ : ℤ => G) ⊤,
      (∀ (x : lp (fun _ : ℤ => F) ⊤) (n : ℤ),
        Summable (fun k : ℤ => ‖M (h k) (x (n - k))‖) ∧
        HasSum (fun k : ℤ => M (h k) (x (n - k))) (C x n) ∧
        ‖C x n‖ ≤ ‖M‖ * (∑' k : ℤ, ‖h k‖) * ‖x‖) ∧
      ‖C‖ ≤ ‖M‖ * (∑' k : ℤ, ‖h k‖) ∧
      (∀ (x : lp (fun _ : ℤ => F) ⊤) (a : ℤ),
        ∃ xShift : lp (fun _ : ℤ => F) ⊤,
          (∀ n : ℤ, xShift n = x (n - a)) ∧
          (∀ n : ℤ, C xShift n = C x (n - a)))

end InformationTheory
