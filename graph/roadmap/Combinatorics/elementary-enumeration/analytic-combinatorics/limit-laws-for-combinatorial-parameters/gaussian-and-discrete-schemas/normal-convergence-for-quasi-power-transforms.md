# Quantitative normal convergence for quasi-power transforms

Let $X_n$ be real random variables with moment generating functions $M_n(s)=\mathbb E e^{sX_n}$ finite on a common real interval $(-r,r)$, $r>0$, with holomorphic extensions to $|s|<r$. Let $U,V$ be holomorphic on $|s|\le r$, let $\beta_n,\kappa_n\to+\infty$, and suppose, uniformly in $|s|<r$,

$$M_n(s)=\exp(\beta_nU(s)+V(s))\bigl(1+O(\kappa_n^{-1})\bigr),$$

with $U''(0)>0$. Write $\Phi$ for the [standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md) and $X^*_n=(X_n-\beta_nU'(0))/\sqrt{\beta_nU''(0)}$. Then, as $n\to\infty$,

$$\sup_{x\in\mathbb R}\Bigl|\mathbb P(X^*_n\le x)-\Phi(x)\Bigr|=O\Bigl(\frac{1}{\kappa_n}+\frac{1}{\sqrt{\beta_n}}\Bigr).$$

## Depends on

- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Proof depends on

- [Local expansion of a standardized quasi-power transform](local-expansion-of-a-standardized-quasi-power-transform.md)
- [A characteristic-function bound for distribution functions](characteristic-function-smoothing.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Has Deriv At std Normal cdf](../../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/has-deriv-at-std-normal-cdf.md)

## Expansion

- A settled bound $\Delta_n=O(\beta_n^{-1/2}+\kappa_n^{-1})$ for the smoothing integral $\Delta_n=\int_{-T_n}^{T_n}|M^*_n(it)-e^{-t^2/2}|\,|t|^{-1}\,dt+T_n^{-1}$ with $T_n=c\beta_n^{1/2}$ for some small $c>0$, including the range of small $|t|$, where $M^*_n$ is the moment generating function of $X^*_n$.

## Proof outline

The proof applies the characteristic-function bound to the law of $X^*_n$ and the standard normal law, whose characteristic function is $e^{-t^2/2}$, with $T_n=c\beta_n^{1/2}$ for a small $c>0$, and bounds the integral by the local expansion of the standardized transform at $s=it$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.5, Lemma IX.1 (the speed of convergence for the standardized variable) and its proof, pp. 646–647; §IX.4.2, Theorem IX.5, p. 641](https://ac.cs.princeton.edu/home/AC.pdf).
