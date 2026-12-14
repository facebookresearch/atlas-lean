# Exact standardization for quasi-power transforms

Let $X_n$ be real random variables with moment generating functions $M_n(s)=\mathbb E e^{sX_n}$ finite on a common real interval $(-r,r)$, $r>0$, with holomorphic extensions to $|s|<r$. Let $U,V$ be holomorphic on $|s|\le r$, let $\beta_n,\kappa_n\to+\infty$, and suppose, uniformly in $|s|<r$,

$$M_n(s)=\exp(\beta_nU(s)+V(s))\bigl(1+O(\kappa_n^{-1})\bigr),$$

with $U''(0)>0$. Write $\Phi$ for the [standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md). Then, as $n\to\infty$, uniformly for $x\in\mathbb R$,

$$\mathbb P\Bigl(\frac{X_n-\mathbb E X_n}{\sqrt{\operatorname{Var}X_n}}\le x\Bigr)=\Phi(x)+O\Bigl(\frac{1}{\kappa_n}+\frac{1}{\sqrt{\beta_n}}\Bigr).$$

## Depends on

- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Proof depends on

- [Quantitative normal convergence for quasi-power transforms](normal-convergence-for-quasi-power-transforms.md)
- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)
- [Has Deriv At std Normal cdf](../../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/has-deriv-at-std-normal-cdf.md)

## Expansion

- A settled source for the comparison of the two standardizations, for instance a uniform bound $\sup_{x\in\mathbb R}|\Phi(ax+b)-\Phi(x)|=O(|a-1|+|b|)$ as $a\to1$ and $b\to0$.

## Proof outline

The proof compares the two standardizations, using the estimates of the mean and variance of $X_n$ and the normal approximation with centre $\beta_nU'(0)$ and scale $\sqrt{\beta_nU''(0)}$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.5, Note IX.22, pp. 647–648; Lemma IX.1, Eqs. (31)–(32), p. 646](https://ac.cs.princeton.edu/home/AC.pdf).
