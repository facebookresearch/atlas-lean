# Local packing lower bound for Gaussian regression

Observe $n\ge 2$ independent copies of $(X,Y)$ with $X$ a random vector of law $P_X$ and $Y=g(X)+\sigma Z$, where $\sigma>0$ and $Z$ is standard normal and independent of $X$. Write $\|h\|_2^2=\int h^2\,dP_X$.

Let $0<\alpha<1$, $\varepsilon>0$ and $g_0\in L^2(P_X)$. Suppose a nonempty finite family $H$ of measurable regression functions satisfies $\|g-g_0\|_2\le\sigma\varepsilon$ for every $g\in H$ and

$$
\|g-h\|_2>\alpha\sigma\varepsilon\quad(g,h\in H,\ g\ne h),\qquad
\log |H|\ge n\varepsilon^2+2\log 2,
$$

where the logarithms are natural. Then every estimator $\widehat g$ from the sample satisfies

$$
\max_{g\in H}\mathbb E_g\|\widehat g-g\|_2^2\ge
\frac{\alpha^2\sigma^2\varepsilon^2}{8},
$$

where $\mathbb E_g$ uses the sample law for regression function $g$.

## Depends on

- [Independent random variables](../../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Gaussian (normal) distribution on the real line](../../../../../Probability/distributions/continuous/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Fano minimax lower bound for estimation over a separated packing](../../../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)
- [Kullback–Leibler divergence between real Gaussians](../../../../../InformationTheory/information-inequalities/gaussian-channels-and-kl-divergence/kullback-leibler-divergence-between-real-gaussia/kl-div-gaussian-real.md)
- Integration over the common design law and additivity of log likelihood ratios for independent observations.

## Sources

- Z. Wang, S. Paterlini, F. Gao and Y. Yang, [*Adaptive Minimax Regression Estimation over Sparse $\ell_q$-Hulls*](https://jmlr.org/papers/volume15/wang14b/wang14b.pdf), Journal of Machine Learning Research 15 (2014), §2.1, p. 1679 (sample and risk), Appendix C.3, pp. 1701–1702, (5), Definition 2, (6), Proposition 16 (local bound and packing subset clause) and its proof.
