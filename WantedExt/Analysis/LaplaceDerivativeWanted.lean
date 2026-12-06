/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.LaplaceTransform.ExponentialBound

namespace WantedExt.Analysis.LaplaceDerivativeWanted

/-- **Laplace transform of a derivative.** Let `x : ℝ → E` take values in a complex Banach
space and have derivative `x'` within `[0, ∞)` at every point, including the right derivative
at zero. Suppose `x'` is continuous on that ray and both `‖x t‖` and `‖x' t‖` are bounded
by `M * Real.exp (a * t)` for every `t ≥ 0`, with `M ≥ 0`. For `a < s.re`, both one-sided
Laplace transforms converge absolutely as Bochner integrals on `(0, ∞)`, and
`laplace x' s = s • laplace x s - x 0`.

Source: Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998,
[§7.4, p. 334](http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf).
The finite-dimensional derivative formula is generalized here to complex Banach spaces
with explicit exponential bounds on the signal and its derivative. -/
theorem_wanted laplace_deriv_of_norm_le_exp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (x x' : ℝ → E)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (x' t) (Set.Ici 0) t)
    (hx' : ContinuousOn x' (Set.Ici 0))
    (M a : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M * Real.exp (a * t))
    (hbound' : ∀ t : ℝ, 0 ≤ t → ‖x' t‖ ≤ M * Real.exp (a * t))
    (s : ℂ) (hs : a < s.re) :
    LaplaceConvergent x s ∧ LaplaceConvergent x' s ∧
      laplace x' s = s • laplace x s - x 0

end WantedExt.Analysis.LaplaceDerivativeWanted
