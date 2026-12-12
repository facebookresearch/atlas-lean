/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Probability.Hypercontractivity.BonamiTensorize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Talagrand's variance inequality on the Boolean cube

The variance bound is registered here as a `theorem_wanted`, stated with the
Boolean-cube interface of `MathlibExt.Analysis.Fourier.BooleanCubeInfluence`:
`BoolCube n` for `{-1, 1}ⁿ`, `boolVariance` for `Var`, and
`StatMech.Probability.bnt_qnorm` for the uniform-measure `L^p` norms. The
discrete derivative pins coordinate `i` via `Function.update`. When `Dᵢf`
vanishes, Lean's `0 / 0 = 0` and `Real.log 0 = 0` make the corresponding
summand `0`, as in the sources.
-/

@[expose] public section

namespace Cslib.TalagrandVarianceWanted

open BooleanCube StatMech.Probability
open scoped BigOperators

/-- **Discrete derivative on the Boolean cube.** For a real-valued function `f`
on the Boolean cube `{-1, 1}ⁿ` and a coordinate `i`, the discrete derivative is
`Dᵢf(x) = (f(x_{i ↦ true}) - f(x_{i ↦ false})) / 2`, where `x_{i ↦ b}` is `x`
with its `i`-th coordinate set to `b`. This is the discrete derivative `Dᵢf`
of R. O'Donnell, *Analysis of Boolean Functions* (2014). -/
noncomputable def discreteDeriv {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) :
    BoolCube n → ℝ :=
  fun x => (f (Function.update x i true) - f (Function.update x i false)) / 2

/-- **Talagrand's variance inequality on the Boolean cube.** There is an absolute
constant `C > 0` such that for every `n` and every `f : {-1, 1}ⁿ → ℝ`, the
variance of `f` under the uniform measure satisfies
`Var[f] ≤ C * ∑ i, ‖Dᵢf‖₂² / (1 + ln (‖Dᵢf‖₂ / ‖Dᵢf‖₁))`, where `Dᵢf` is the
discrete derivative in coordinate `i` and the norms are uniform-measure `L^p`
norms. A coordinate with identically zero derivative contributes zero.

Sources: M. Talagrand, "On Russo's approximate zero-one law", *The Annals of
Probability* 22(3):1576–1587, 1994, Theorem 1.5,
https://doi.org/10.1214/aop/1176988612; R. O'Donnell, *Analysis of Boolean
Functions*, Cambridge University Press, 2014,
https://doi.org/10.1017/CBO9781139814782. -/
public theorem_wanted talagrand_variance_inequality :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : BoolCube n → ℝ),
      boolVariance f ≤ C * ∑ i,
        (bnt_qnorm 2 (discreteDeriv f i)) ^ 2 /
          (1 + Real.log ((bnt_qnorm 2 (discreteDeriv f i)) /
            (bnt_qnorm 1 (discreteDeriv f i))))

end Cslib.TalagrandVarianceWanted
