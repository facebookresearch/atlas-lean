/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability

namespace BooleanCube

/-- **Odd functions have odd-degree Fourier weight.** For every natural dimension $n$ and
real-valued function $f$ on $\{-1, 1\}^n$ satisfying $f(-x) = -f(x)$ for every $x$,
$\hat f(S) = 0$ whenever $|S|$ is even, and consequently
$\mathrm{Stab}_{-\rho}[f] = -\mathrm{Stab}_{\rho}[f]$ for every real $\rho$.
The cube uses true for $+1$ and false for $-1$, so $-x$ complements every coordinate.

Source: R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
corrected electronic edition (https://arxiv.org/abs/2105.10386), Exercises 1.8(b)–(c) and
2.36. Exercise 2.36 states the noise-stability identity for $\rho \in [-1, 1]$;
the extension to all real $\rho$ follows from the Fourier formula `boolNoiseStab_eq_sum`.
-/
public theorem_wanted odd_fourier_weight_and_noise_stability
    (n : ℕ) (f : BoolCube n → ℝ)
    (hodd : ∀ x : BoolCube n, f (fun i ↦ !(x i)) = -f x) :
    (∀ S : Finset (Fin n), Even S.card → boolFourierCoeff n f S = 0) ∧
      (∀ ρ : ℝ, boolNoiseStab (-ρ) f = -boolNoiseStab ρ f)

end BooleanCube
