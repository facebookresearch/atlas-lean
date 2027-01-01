# Tail bounds for a sum under even-order independence

Let $n\ge 1$ be an integer and $k\ge 2$ an even integer. On a common probability space let $X_1,\ldots,X_n$ be $k$-wise independent real random variables with finite means and $|X_i-\mathbb E X_i|\le 1$ for every $i$. Write $X=\sum_{i=1}^n X_i$ and $\mu=\mathbb E X$, where $\mathbb E$ denotes expectation. With $\operatorname{Var}(Y)=\mathbb E[(Y-\mathbb E Y)^2]$, the variance $v$ of $X$ satisfies

$$
v=\sum_{i=1}^n\operatorname{Var}(X_i).
$$

For real $T>0$ let $p=\Pr(|X-\mu|\ge T)$. With $e=\exp(1)$ and $\cosh(x)=(e^x+e^{-x})/2$, the following bounds hold.

1. For any real $B>0$ with $B\ge v$,

    $$
    p\le \sqrt{2}\cosh\left(\sqrt{\frac{k^3}{36B}}\right)
    \left(\frac{kB}{eT^2}\right)^{k/2}.
    $$

2. If $k\le 3v^{1/3}$, then

    $$
    p\le 2\left(\frac{kv}{eT^2}\right)^{k/2}.
    $$

3. For any real $B\ge\max\{k,v\}$,

    $$
    p\le\left(\frac{kB}{e^{2/3}T^2}\right)^{k/2}.
    $$

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [$k$-wise independence of random variables](k-wise-independence.md)

## Proof depends on

- [Variance of a finite sum](../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)
- [Expectation of a product of independent functions factors](../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md)
- [Markov's inequality](../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Chebyshev's inequality](../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Multinomial theorem](../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/sum-multinomial-real-eq-pow.md)
- [Stars and bars](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/card-sum-eq-choose.md)
- [Functions of disjoint blocks of independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md)
- [Equal coordinates maximize an elementary symmetric polynomial at fixed sum](elementary-symmetric-maximum.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Log-factorial with Stirling remainder](../../../NumberTheory/special-numbers/binomial-coefficients/products-of-factorials-and-binomial-coefficients/log-factorial-stirling-remainder.md)
- [Robbins bounds for the Stirling remainder](../../../NumberTheory/special-numbers/binomial-coefficients/products-of-factorials-and-binomial-coefficients/stirling-remainder-bounds.md)

## Sources

- Jeanette P. Schmidt, Alan Siegel and Aravind Srinivasan, [*Chernoff-Hoeffding Bounds for Applications with Limited Independence*](https://www.cs.umd.edu/~srin/PDF/ch-bounds.pdf), *SIAM Journal on Discrete Mathematics* 8 (1995), §2.3, Theorem 4 (I)–(III) and its proof, pp. 10–13 of the authors' copy.
