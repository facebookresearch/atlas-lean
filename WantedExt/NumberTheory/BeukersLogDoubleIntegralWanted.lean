/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted

noncomputable def beukersLogIntegrand (r s : ℕ) (x y : ℝ) : ℝ :=
  (-Real.log (x * y)) * x ^ r * y ^ s / (1 - x * y)

/-- **Beukers's logarithmic double integral and its denominator.** For integers $r, s \ge 0$,
the improper integral of $(-\log(xy)) x^r y^s / (1 - xy)$ over $(0, 1)^2$ converges, and
$$\int_0^1 \int_0^1 \frac{-\log(xy)}{1 - xy}\, x^r y^s\, dx\, dy =
\begin{cases}
2\left(\zeta(3) - \sum_{m=1}^{r} \dfrac{1}{m^3}\right) & \text{if } r = s, \\
\dfrac{1}{|r - s|} \sum_{m = \min(r, s) + 1}^{\max(r, s)} \dfrac{1}{m^2} & \text{if } r \ne s.
\end{cases}$$
In particular, when $r \ne s$ the integral is a positive rational number whose denominator (in
lowest terms) divides $d_{\max(r,s)}^3$, where $d_N = \mathrm{lcm}\{1, \dots, N\}$ (with
$d_0 = 1$). At $r = s = 0$ the empty sum vanishes and the integral equals $2\zeta(3)$.

Here $\zeta(3)$ is `(riemannZeta 3).re`, and $d_N$ is `Nat.lcmUpto N`.

Source: F. Beukers, *A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*, Bulletin of
the London Mathematical Society 11 (1979), no. 3, pp. 268–272, Lemma 2,
https://doi.org/10.1112/blms/11.3.268. -/
public theorem_wanted beukersLogDoubleIntegral_eq_and_denominator (r s : ℕ) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => beukersLogIntegrand r s p.1 p.2)
      (Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1) ∧
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, beukersLogIntegrand r s x y) =
      (if r = s then
        2 * ((riemannZeta (3:ℂ)).re - ∑ m ∈ Finset.Icc 1 r, (1:ℝ)/(m:ℝ)^3)
      else
        (1:ℝ)/((max r s - min r s : ℕ):ℝ) *
          ∑ m ∈ Finset.Icc (min r s + 1) (max r s), (1:ℝ)/(m:ℝ)^2) ∧
    (r ≠ s →
      ∃ q : ℚ, 0 < q ∧ (q:ℝ) =
        (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, beukersLogIntegrand r s x y) ∧
        q.den ∣ (Nat.lcmUpto (max r s))^3)

end MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted
