/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

open scoped Topology
open MeasureTheory Set

namespace MetaMathlibExt

/-- **Denominator lemma for Beukers's double integral.** For natural numbers $r,s$, put
$I_{r,s} = \int_0^1\int_0^1 x^r y^s/(1-xy)\,dx\,dy$, using iterated Lebesgue integrals over
$(0,1)$. The integrand is integrable on $(0,1)^2$, and the integrals over $[0,a]\times[0,b]$
converge to $I_{r,s}$ as $a$ and $b$ independently tend to $1$ from below. With
$\zeta(2) = \operatorname{Re}(\mathrm{riemannZeta}(2))$, its value is
$\zeta(2)-\sum_{m=1}^r 1/m^2$ if $r=s$, and
$|r-s|^{-1}\sum_{m=\min(r,s)+1}^{\max(r,s)}1/m$ otherwise.
For $r\ne s$ there is a rational $q>0$ with $I_{r,s}=q$ whose reduced denominator divides
$d_{\max(r,s)}^2$, where $d_N=\operatorname{lcm}\{1,\ldots,N\}$ is `Nat.lcmUpto N` and $d_0=1$.
At $r=s=0$ the sum is empty and $I_{0,0}=\zeta(2)$.

Source: F. Beukers, *A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*,
Bulletin of the London Mathematical Society 11 (1979), no. 3, pp. 268–272, Lemma 1,
https://doi.org/10.1112/blms/11.3.268. -/
theorem_wanted beukers_double_integral_denominator (r s : ℕ) :
    let f : ℝ × ℝ → ℝ := fun p => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)
    let I : ℝ := ∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f (x, y)
    IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      Filter.Tendsto (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2, ∫ x in (0 : ℝ)..p.1, f (x, y))
        ((𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ))) (𝓝 I) ∧
      I = (if r = s then
        (riemannZeta 2).re - ∑ m ∈ Finset.Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 2
      else
        (1 : ℝ) / |(r : ℝ) - (s : ℝ)| *
          ∑ m ∈ Finset.Icc (min r s + 1) (max r s), (1 : ℝ) / (m : ℝ)) ∧
      (r ≠ s → ∃ q : ℚ, 0 < q ∧ I = (q : ℝ) ∧ q.den ∣ (Nat.lcmUpto (max r s)) ^ 2)

end MetaMathlibExt
