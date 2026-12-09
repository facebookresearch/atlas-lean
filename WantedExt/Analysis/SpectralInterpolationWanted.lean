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

noncomputable def interpolant (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
    discreteCoeff N u k • (fourier k) x

noncomputable def symmetricDeriv (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
    (Complex.I * (k : ℂ) * discreteCoeff N u k) • (fourier k) x

noncomputable def symmetricInterpolant (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => (∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      discreteCoeff N u k • (fourier k) x) +
    (((1 / 2 : ℂ) * discreteCoeff N u (-(M : ℤ))) •
      ((fourier (-(M : ℤ))) x + (fourier (M : ℤ)) x))

/-- Periodic Fourier spectral interpolation, aliasing and differentiation.

Sampling a `2π`-periodic continuous `u` on `x_j = 2πj/N` gives discrete coefficients
`ũ_k` via `normalizedDft`, projection `P_N u` and interpolant `I_N u` over `-N/2 ≤ k ≤ N/2-1`.
By discrete orthogonality: (1) aliasing `ũ_k = û_k + ∑_{m≠0} û_{k+mN}`;
(2) `L²` orthogonality `‖u-I_N u‖² = ‖u-P_N u‖² + ‖P_N u-I_N u‖²`;
(3) `(I_N u)'` has coefficients `ikũ_k`, and real-preserving `D_N u` zeroes Nyquist `k=-N/2`,
matching the symmetric-split derivative at nodes and preserving real-valued inputs.
`N = 2M`, `M ≥ 1`; absolute convergence via `Summable` norms and pointwise `HasSum`;
`L²` via `haarAddCircle`; positivity from `Real.pi_pos`.

Sources: Canuto–Hussaini–Quarteroni–Zang, Spectral Methods (2006), §§2.1.2–2.1.3;
Trefethen, Spectral Methods in MATLAB (2000), Ch. 3.
-/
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
    ∧ ((∫ t, ‖⇑u t - interpolant N M u t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        (∫ t, ‖⇑u t - truncation M u t‖ ^ 2 ∂AddCircle.haarAddCircle) +
        (∫ t, ‖truncation M u t - interpolant N M u t‖ ^ 2 ∂AddCircle.haarAddCircle))
    ∧ ((∀ x : ℝ, deriv (fun y : ℝ => interpolant N M u (↑y : AddCircle (2 * Real.pi))) x =
          ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
            (Complex.I * (k : ℂ) * discreteCoeff N u k) • (fourier k) (↑x : AddCircle (2 *
              Real.pi)))
        ∧ (∀ k : ℤ, k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) → k ≠ -(M : ℤ) →
            fourierCoeff (symmetricDeriv N M u) k =
              Complex.I * (k : ℂ) * discreteCoeff N u k)
        ∧ fourierCoeff (symmetricDeriv N M u) (-(M : ℤ)) = 0
        ∧ (∀ j : ZMod N, symmetricDeriv N M u (↑(gridNode N j) : AddCircle (2 * Real.pi)) =
            deriv (fun y : ℝ => symmetricInterpolant N M u (↑y : AddCircle (2 * Real.pi)))
              (gridNode N j))
        ∧ ((∀ x : AddCircle (2 * Real.pi), (u x).im = 0) →
            ∀ x : AddCircle (2 * Real.pi), (symmetricDeriv N M u x).im = 0))

end WantedExt.Analysis.SpectralInterpolationWanted
