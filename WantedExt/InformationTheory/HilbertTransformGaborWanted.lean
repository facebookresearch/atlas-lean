/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Basic.Real.Sign

public section

open MeasureTheory Topology
open scoped FourierTransform SchwartzMap

namespace InformationTheory

/-- **Hilbert transform and Gabor analytic signal.** For a real finite-energy signal
`x ∈ L²(ℝ, ℝ)`, the **Hilbert transform** `H[x] ∈ L²(ℝ, ℝ)` is defined in the frequency
domain by the bounded Fourier multiplier
`𝓕 (H[x]) ξ = -i * sgn ξ * 𝓕 x ξ` for a.e. `ξ ∈ ℝ`
(with `sgn = Real.sign`: `1` for `ξ > 0`, `-1` for `ξ < 0`, `0` at `0`),
shifting every positive frequency by `-π/2` and every negative frequency by `+π/2`.
On Schwartz functions it agrees a.e. with the Cauchy principal value
`H[x] t = (1/π) lim_{ε ↓ 0} ∫_{|t - τ| > ε} x τ / (t - τ) dτ`.
The **Gabor analytic signal** is `xa = x + i * H[x] ∈ L²(ℝ, ℂ)`; its
**instantaneous amplitude** (envelope) is `A t = ‖xa t‖ ≥ 0` and, at every point `t`
with `xa t ≠ 0`, its **instantaneous phase** is `φ t = Complex.arg (xa t) ∈ (-π, π]`,
satisfying `xa t = A t * Complex.exp (φ t * Complex.I)`.
Mathlib's `𝓕` is the hertz form `∫ t, e^{-2πitξ} x t`, matching the stated convention.

Sources: D. Gabor, "Theory of communication", _Journal of the Institution of Electrical
Engineers_ 93(26) (1946), 429–457, Part 1, Section 1.2,
https://doi.org/10.1049/ji-3-2.1946.0074;
S. Mallat, _A Wavelet Tour of Signal Processing: The Sparse Way_, 3rd ed., Academic Press,
2009, Section 4.3.2, https://doi.org/10.1016/B978-0-12-374370-1.X0001-8;
L. Cohen, _Time-Frequency Analysis_, Prentice Hall, 1995, Chapter 2. -/
def_wanted hilbertTransform (x : Lp ℝ 2 volume) :
    { q : (Lp ℝ 2 volume) × (Lp ℂ 2 volume) × (ℝ → ℝ) × (ℝ → ℝ) //
      (∀ᵐ ξ ∂volume,
        (𝓕 (Complex.ofRealCLM.compLp q.1) : Lp ℂ 2 volume) ξ =
          -Complex.I * (Real.sign ξ : ℂ) *
            (𝓕 (Complex.ofRealCLM.compLp x) : Lp ℂ 2 volume) ξ) ∧
      (∀ f : 𝓢(ℝ, ℝ), x = f.toLp 2 (volume : Measure ℝ) →
        ∀ᵐ t ∂(volume : Measure ℝ), Filter.Tendsto
          (fun ε : ℝ => (1 / Real.pi) * ∫ τ in {τ | ε < |t - τ|}, f τ / (t - τ))
          (𝓝[>] (0 : ℝ)) (𝓝 (q.1 t))) ∧
      q.2.1 = Complex.ofRealCLM.compLp x + Complex.I • Complex.ofRealCLM.compLp q.1 ∧
      q.2.2.1 = (fun t => ‖q.2.1 t‖) ∧
      q.2.2.2 = (fun t => Complex.arg (q.2.1 t)) ∧
      ∀ t : ℝ, q.2.1 t ≠ 0 →
        q.2.1 t = (q.2.2.1 t : ℂ) * Complex.exp ((q.2.2.2 t : ℂ) * Complex.I) }

end InformationTheory
