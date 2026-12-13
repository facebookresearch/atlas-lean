/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Analysis.AMR22Problem3027Wanted
public import WantedExt.Analysis.ContinuumLimsupConstantWanted

@[expose] public section

namespace WantedExt.Analysis.CubicRealPartWanted

/-- **An entire function with a prescribed cubic real part.** For real $x,y$, put
$u(x,y)=x^3-3xy^2$. This function is harmonic on the whole plane. The function
$G : \mathbb{C} \to \mathbb{C}$ given by
$G(x+iy)=(x^3-3xy^2)+i(3x^2y-y^3)$ is entire and has real part $u(x,y)$.
Its imaginary part at the origin is zero.

Source: George Cain, *Complex Analysis* (1999, 2001), chapter 7, §7.2,
printed pp. 7.4–7.5, with the integration constant chosen to be zero,
https://cain.math.gatech.edu/winter99/ch7.pdf#page=4. -/
public theorem_wanted entire_cubic_real_part :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p => p 0 ^ 3 - 3 * p 0 * p 1 ^ 2
    let G : ℂ → ℂ := fun z =>
      ⟨z.re ^ 3 - 3 * z.re * z.im ^ 2, 3 * z.re ^ 2 * z.im - z.im ^ 3⟩
    MathlibExt.Analysis.AMR22Problem3027Wanted.IsHarmonicOn Set.univ u ∧
      MathlibExt.Analysis.ContinuumLimsupConstantWanted.Entire G ∧
      (∀ x y : ℝ,
        G ((x : ℂ) + Complex.I * (y : ℂ)) =
            ((x ^ 3 - 3 * x * y ^ 2 : ℝ) : ℂ) +
              Complex.I * ((3 * x ^ 2 * y - y ^ 3 : ℝ) : ℂ) ∧
          (G ((x : ℂ) + Complex.I * (y : ℂ))).re = x ^ 3 - 3 * x * y ^ 2) ∧
      (G 0).im = 0

end WantedExt.Analysis.CubicRealPartWanted
