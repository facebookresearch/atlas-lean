# Balanced economies have diversifiable volatility

A sequence of [Cobb–Douglas input–output economies](cobb-douglas-input-output-economy.md) $\mathcal E_n$ with degrees $d^n_i$ is *balanced* if $\max_i d^n_i = \Theta(1)$. Let the economies share the input–output matrices $W_n$ and differ only in the labor share $\alpha$. Their log sectoral shocks are independent across sectors, with mean zero and variances in a fixed interval $(\underline\sigma^2, \bar\sigma^2)$ with $\underline\sigma > 0$. Let $y_n = v_n^{\top}\varepsilon_n$ be aggregate output, with $v_n$ the influence vector.

**Theorem.** For a balanced sequence there is $\bar\alpha \in (0, 1)$ such that, for every $\alpha \ge \bar\alpha$,

$$(\operatorname{var} y_n)^{1/2} = \Theta\bigl(1/\sqrt n\bigr).$$

## Depends on

- [Aggregate output is an influence-weighted sum of sectoral shocks](aggregate-output-is-influence-weighted-sum-of-sectoral-shocks.md)
- [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy.md)
- [Degree of a sector](degree.md)
- [Influence vector](influence-vector.md)

## Proof depends on

- [Variance of a weighted sum of independent shocks](variance-of-a-weighted-sum-of-independent-shocks.md)
- [Neumann series for the Leontief inverse when row sums are below one](../../leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Proof sketch

A proof must write out:

- the lower bound $\|v_n\|_2 \ge \frac{\alpha}{n}\|\mathbf 1\|_2 = \alpha/\sqrt n$;
- the upper bound on $\|v_n\|_2$ from the Neumann series. The induced $\infty$-norm of $W_n^{\top}$ is $\max_i d^n_i \le D$, so $\|v_n\|_\infty \le \frac{\alpha}{n} \sum_k ((1 - \alpha) D)^k$. This is finite and $O(1/n)$ when $(1 - \alpha) D < 1$, and with $\sum_i v_{in} = 1$ it gives $\|v_n\|_2^2 \le \|v_n\|_\infty \|v_n\|_1 = O(1/n)$;
- the choice of $\bar\alpha$ from the bound $D$, and the conversion between $\|v_n\|_2$ and the volatility through [the variance of a weighted sum of independent shocks](variance-of-a-weighted-sum-of-independent-shocks.md).

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 3.5, Definition 4 and Theorem 4, p. 1995, and its proof in Appendix B.
