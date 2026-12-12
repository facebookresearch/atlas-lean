/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.Fourier.SpectralConventions

@[expose] public section

noncomputable section

namespace WantedExt.Analysis.SpectralInterpolationWanted

open MeasureTheory
open scoped BigOperators
open MathlibExt.Analysis.Fourier.SpectralConventions

instance : Fact (0 < 2 * Real.pi) := ⟨by have h := Real.pi_pos; positivity⟩

noncomputable def gridNode (N : ℕ) (j : ZMod N) : ℝ :=
  2 * Real.pi * (j.val : ℝ) / (N : ℝ)

noncomputable def samples (N : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : ZMod N → ℂ :=
  fun j => u (↑(gridNode N j) : AddCircle (2 * Real.pi))

noncomputable def discreteCoeff (N : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) (k : ℤ) : ℂ :=
  normalizedDft (samples N u) (k : ZMod N)

noncomputable def truncation (M : ℕ)
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
    fourierCoeff (⇑u) k • (fourier k) x

noncomputable def sampledFourierSum (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
    discreteCoeff N u k • (fourier k) x

noncomputable def symmetricDeriv (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
    (Complex.I * (k : ℂ) * discreteCoeff N u k) • (fourier k) x

noncomputable def symmetricSampledFourierSum (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => (∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      discreteCoeff N u k • (fourier k) x) +
    (((1 / 2 : ℂ) * discreteCoeff N u (-(M : ℤ))) •
      ((fourier (-(M : ℤ))) x + (fourier (M : ℤ)) x))

/-- **Periodic Fourier aliasing, orthogonal error splitting and spectral differentiation.**

Let $N=2M$ with $M\ge1$, and let $u$ be a continuous complex-valued $2\pi$-periodic function
whose absolutely convergent Fourier series sums to $u$ at every point. On the modes
$-M\le k<M$, the projection $P_Nu$ uses the continuous Fourier coefficients $\hat u_k$,
whereas the interpolant $I_Nu$ uses the coefficients $\tilde u_k$ of the $1/N$-normalised
forward DFT of the samples at $x_j=2\pi j/N$, with kernel $e^{-ikx_j}$.

For each retained mode, $\tilde u_k=\hat u_k+\sum_{m\in\mathbb Z,\,m\ne0}\hat u_{k+mN}$.
For the $L^2$ norm with normalised Haar measure,
$\|u-I_Nu\|_2^2=\|u-P_Nu\|_2^2+\|P_Nu-I_Nu\|_2^2$. The derivative of $I_Nu$ is the
trigonometric polynomial with coefficients $ik\tilde u_k$ on the retained modes. The
symmetric derivative keeps these multipliers for $-M<k<M$ and sets the coefficient at
$-M$ to zero. At the grid nodes it agrees with differentiating the interpolant that splits
$\tilde u_{-M}$ equally between modes $-M$ and $M$. For real-valued $u$, this symmetric
derivative is real-valued everywhere.

Source: C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods:
Fundamentals in Single Domains* (2006), §§2.1.2–2.1.3.

Source: L. N. Trefethen, *Spectral Methods in MATLAB* (2000), chapter 3. -/
theorem_wanted spectralInterpolationAliasingIdentity
    {N M : ℕ} [NeZero N]
    (hN : N = 2 * M) (hM : 1 ≤ M)
    (u : C(AddCircle (2 * Real.pi), ℂ))
    (hsum : Summable (fun k : ℤ => ‖fourierCoeff (⇑u) k‖))
    (hpoint : ∀ x : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ => fourierCoeff (⇑u) k • (fourier k) x) (u x)) :
    (∀ k : ℤ, k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) →
      discreteCoeff N u k = fourierCoeff (⇑u) k +
        ∑' (m : { m : ℤ // m ≠ 0 }), fourierCoeff (⇑u) (k + (m : ℤ) * (N : ℤ)))
    ∧ ((∫ t, ‖⇑u t - sampledFourierSum N M u t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        (∫ t, ‖⇑u t - truncation M u t‖ ^ 2 ∂AddCircle.haarAddCircle) +
        (∫ t, ‖truncation M u t - sampledFourierSum N M u t‖ ^ 2 ∂AddCircle.haarAddCircle))
    ∧ ((∀ x : ℝ, deriv (fun y : ℝ => sampledFourierSum N M u (↑y : AddCircle (2 * Real.pi))) x =
          ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
            (Complex.I * (k : ℂ) * discreteCoeff N u k) • (fourier k) (↑x : AddCircle (2 *
              Real.pi)))
        ∧ (∀ k : ℤ, k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) → k ≠ -(M : ℤ) →
            fourierCoeff (symmetricDeriv N M u) k =
              Complex.I * (k : ℂ) * discreteCoeff N u k)
        ∧ fourierCoeff (symmetricDeriv N M u) (-(M : ℤ)) = 0
        ∧ (∀ j : ZMod N, symmetricDeriv N M u (↑(gridNode N j) : AddCircle (2 * Real.pi)) =
            deriv (fun y : ℝ => symmetricSampledFourierSum N M u (↑y : AddCircle (2 * Real.pi)))
              (gridNode N j))
        ∧ ((∀ x : AddCircle (2 * Real.pi), (u x).im = 0) →
            ∀ x : AddCircle (2 * Real.pi), (symmetricDeriv N M u x).im = 0))

end WantedExt.Analysis.SpectralInterpolationWanted
