# Hilbert–Schmidt concentration of the sample kernel operator

Let $K$ be a bounded continuous complex reproducing kernel on $X\subseteq\mathbb R^d$ with reproducing kernel Hilbert space $\mathcal H$. For a probability measure $\rho$ on $X$ and $n\ge1$ independent observations of law $\rho$, take the population and sample operators $T_{\mathcal H}$ and $T_n$ of [Population and sample operators on the reproducing kernel space](population-and-sample-operators-in-kernel-space.md). Set $\kappa=\sup_{x\in X}K(x,x)$.

Both operators are Hilbert–Schmidt: for such an operator $A$ the sum $\|A\|_{\mathrm{HS}}^2=\sum_j\|Ae_j\|^2$ over an orthonormal basis $(e_j)$ is finite. For each $\tau>0$, with probability at least $1-2e^{-\tau}$,

$$
\|T_{\mathcal H}-T_n\|_{\mathrm{HS}}\le 2\kappa\sqrt{\frac{2\tau}{n}}.
$$

## Depends on

- [Integral operator and sampled matrix of a reproducing kernel](integral-operator-and-sampled-kernel-matrix.md)
- [Population and sample operators on the reproducing kernel space](population-and-sample-operators-in-kernel-space.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [A separable Hilbert space admits a countable Hilbert basis](../../../../Analysis/hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Hilbert–Schmidt norm of a rank-one matrix](../../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-hs-rank-one.md), for the rank-one norm calculation in basis coordinates.
- The Hilbert space structure of Hilbert–Schmidt operators and the concentration inequality for bounded independent centred Hilbert space variables in equation (3) of the source.

## Sources

- L. Rosasco, M. Belkin and E. De Vito, [*On Learning with Integral Operators*](https://www.jmlr.org/papers/volume11/rosasco10a/rosasco10a.pdf), Journal of Machine Learning Research 11 (2010), §2.1, p. 908 (operator norm notation and Hilbert–Schmidt structure), §2.3 and §2.4, pp. 909–910 (kernel assumptions and equation (3)), and §3, equations (4)–(5) on p. 912 and Theorem 7 with its proof on p. 913.
