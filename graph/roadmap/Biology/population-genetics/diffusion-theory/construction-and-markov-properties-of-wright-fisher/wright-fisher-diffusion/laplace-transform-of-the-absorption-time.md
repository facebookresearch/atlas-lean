# Laplace transform of the absorption time of the neutral Wright–Fisher diffusion

For $x \in [0,1]$, write $\mathbb{P}_x$ and $\mathbb{E}_x$ for probability and expectation when the diffusion starts at $x$.

Let $X$ be the neutral Wright–Fisher diffusion without mutation, with generator $\frac{1}{2} x(1 - x) \frac{d^2}{dx^2}$, and let $\tau$ be its [absorption time](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md) at $\{0, 1\}$, which is [finite almost surely](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md). For $\lambda > 0$ let $u_\lambda(x) = \mathbb{E}_x[e^{-\lambda \tau}]$. Then $u_\lambda$ is the unique function in $C[0, 1] \cap C^2(0, 1)$ with

$$\frac{1}{2} x(1 - x)\, u''(x) = \lambda\, u(x) \quad (0 < x < 1), \qquad u(0) = u(1) = 1,$$

and the family $(u_\lambda)_{\lambda > 0}$ determines the law of $\tau$ under $\mathbb{P}_x$. The law itself has the spectral representation of [the spatial and time integrals of the neutral spectral series](distribution-of-absorption-time-from-the-spectra.md).

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Absorption in finite time](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Termwise differentiation of locally normally convergent holomorphic series](../../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)
- [Comparison principle for the Dirichlet problem on $[0, 1]$](../../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/bvp-comparison.md)
- [Weak SDE representation of one-dimensional martingale-problem solutions](../../../../../Probability/stochastic-calculus/stochastic-differential-equations/weak-sde-representation-of-one-dimensional-marti.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Itô's formula for Itô processes with bounded coefficients](../../../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-with-bounded-coeff.md)
- [Martingale property for progressive integrands](../../../../../Probability/stochastic-calculus/it-integral/martingale-ito-integral-of-is-progressiv.md)
- [Optional stopping theorem in continuous time](../../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)
- [Invariance of $[0,1]$ and absorption for degenerate one-dimensional SDEs](../../../../../Probability/stochastic-calculus/stochastic-differential-equations/invariance-of-0-1-and-absorption-for-degenerate.md)
- [Uniqueness in law for the neutral Wright–Fisher martingale problem](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md)
- [The one-time law of the realization is the neutral kernel](../neutral-wright-fisher-martingale-problem/map-modified-state.md)
- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](identification-of-the-kimura-series-with-the-neu.md)
- [Spatial and time integrals of the neutral spectral series](distribution-of-absorption-time-from-the-spectra.md)

## Sources

- M. Kimura, Diffusion models in population genetics, *J. Appl. Probab.* 1 (1964), 177–232, <https://doi.org/10.2307/3211856>.
- T. Maruyama, *Stochastic Problems in Population Genetics*, Lecture Notes in Biomathematics 17, Springer (1977), <https://doi.org/10.1007/978-3-642-93065-2>.
