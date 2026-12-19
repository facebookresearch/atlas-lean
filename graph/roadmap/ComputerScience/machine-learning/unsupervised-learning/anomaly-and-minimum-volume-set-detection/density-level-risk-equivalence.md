# Consistency for density levels and for classification

Let $Q,\mu$ be probability measures on a measurable space $X$ and $h:X\to[0,\infty)$
measurable with $dQ=h\,d\mu$. Suppose $\rho>0$ satisfies $\mu\{h=\rho\}=0$. Set
$s=1/(1+\rho)$ and $P=Q\ominus_s\mu$. For every sequence of measurable scores
$f_n:X\to\mathbb R$,

$$
S_{\mu,h,\rho}(f_n)\longrightarrow0
\quad\Longleftrightarrow\quad R_P(f_n)\longrightarrow R_P^*.
$$

In particular, for every measurable $f:X\to\mathbb R$, the error $S_{\mu,h,\rho}(f)$
vanishes if and only if $R_P(f)=R_P^*$.

## Depends on

- [Symmetric difference error for density level detection](density-level-detection-error.md)
- [Labelled mixture for density level detection](labelled-mixture-for-density-level-detection.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Marginal and posterior of the labelled mixture](labelled-mixture-posterior.md)
- [Excess risk on the density level disagreement set](density-level-excess-risk-identity.md)
- [Absolute continuity between two weighted measures is a support condition](../../../../MeasureTheory/absolute-continuity-densities/weighted-measure-support/with-density-ac-iff-support-imp.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Integrating against a Radon–Nikodym derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Lower integral on sets of small measure](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/small-set-integral.md): for finite measures $\nu\ll\xi$ and measurable sets $E_n$, $\xi(E_n)\to0$ implies $\nu(E_n)\to0$.

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §2, Theorem 4 and its proof, including (1), p. 215.
