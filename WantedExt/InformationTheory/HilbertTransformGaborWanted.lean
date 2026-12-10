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

/-- **Hilbert transform and Gabor analytic signal.**
For a real signal $x$ in $L^2(\mathbb R)$, its Hilbert transform $h$ is real and satisfies
$\widehat h(\xi)=-i\,\operatorname{sgn}(\xi)\widehat x(\xi)$ for almost every frequency $\xi$.
The multiplier is $-i$ at positive frequencies, $+i$ at negative frequencies, and $0$ at zero.
The Fourier transform is the unitary extension to $L^2$ of the hertz convention on Schwartz inputs:
$\widehat f(\xi)=\int_{\mathbb R} f(t)e^{-2\pi i t\xi}\,dt$.
If a Schwartz function $f$ represents $x$, then for almost every $t$, $h(t)$ is the principal value
$\pi^{-1}\lim_{\varepsilon\downarrow0}\int_{|t-s|>\varepsilon} f(s)/(t-s)\,ds$.

The analytic signal is $z=x+ih$ in complex $L^2$. For the chosen representative of $z$,
its amplitude is $A(t)=|z(t)|$. Where $z(t)\ne0$, its phase is
$\phi(t)=\arg z(t)\in(-\pi,\pi]$ and $z(t)=A(t)e^{i\phi(t)}$.

Source: D. Gabor, “Theory of communication”, Part 1, §1.2, *Journal of the Institution of
Electrical Engineers* 93(26) (1946), 429–457. https://doi.org/10.1049/ji-3-2.1946.0074

Source: S. Mallat, *A Wavelet Tour of Signal Processing: The Sparse Way*, 3rd ed., Academic Press,
2009, §4.3.2. https://doi.org/10.1016/B978-0-12-374370-1.X0001-8

Source: L. Cohen, *Time-Frequency Analysis*, Prentice Hall, 1995, ch. 2. -/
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
