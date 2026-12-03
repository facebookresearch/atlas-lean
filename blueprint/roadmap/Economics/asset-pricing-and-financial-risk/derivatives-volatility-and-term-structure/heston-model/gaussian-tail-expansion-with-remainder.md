# Asymptotic expansion of the Gaussian tail

Let $\Phi$ be the standard normal cumulative distribution function and $\varphi(t) = (2\pi)^{-1/2}e^{-t^2/2}$ its density. Then, as $z \to \infty$,

$$
1 - \Phi(z) = \varphi(z)\bigl(z^{-1} - z^{-3} + O(z^{-5})\bigr).
$$

## Depends on

- [Has Deriv At std Normal cdf](../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/has-deriv-at-std-normal-cdf.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

For $n \ge 0$ put $J_n(z) = \int_z^\infty t^{-2n}e^{-t^2/2}\,dt$, which is finite since the integrand is at most $z^{-2n-1}te^{-t^2/2}$ on $[z, \infty)$. Since $\Phi' = \varphi$
and $\Phi(M) \to 1$ as $M \to \infty$ ($\Phi$ is the distribution function of a probability measure), the integral of a derivative on $[z, M]$ and monotone convergence give $1 - \Phi(z) = (2\pi)^{-1/2}J_0(z)$. On $[z, M]$, the
function $-t^{-2n-1}e^{-t^2/2}$ has derivative $t^{-2n}e^{-t^2/2} + (2n+1)t^{-2n-2}e^{-t^2/2}$ (product rule), so the integral of a derivative gives

$$
\int_z^M t^{-2n}e^{-t^2/2}\,dt + (2n+1)\int_z^M t^{-2n-2}e^{-t^2/2}\,dt = z^{-2n-1}e^{-z^2/2} - M^{-2n-1}e^{-M^2/2},
$$

and letting $M \to \infty$ by monotone convergence (equivalently, Mathlib's `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto` for the improper integral of a derivative),
$J_n = z^{-2n-1}e^{-z^2/2} - (2n+1)J_{n+1}$. Iterating $N$ times,

$$
J_0 = e^{-z^2/2}\sum_{k=0}^{N-1}(-1)^k(2k-1)!!\,z^{-2k-1} + (-1)^N(2N-1)!!\,J_N.
$$

Finally $0 < J_N \le z^{-2N-1}\int_z^\infty te^{-t^2/2}\,dt$ $= z^{-2N-1}e^{-z^2/2}$, so with $N = 2$,
$1 - \Phi(z)$ $= \varphi(z)\bigl(z^{-1} - z^{-3} + 3e^{z^2/2}J_2(z)\bigr)$ with $0 < e^{z^2/2}J_2(z) \le z^{-5}$, which gives the statement. The product rule for derivatives is
not linked from this page.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Appendix 7.1, proof of Proposition 3.4, where the series is substituted as $z \to \infty$. Read in the authors' accepted manuscript (King's College London repository).
