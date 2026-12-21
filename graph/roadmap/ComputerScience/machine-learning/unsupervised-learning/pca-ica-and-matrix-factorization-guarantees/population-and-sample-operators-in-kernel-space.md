# Population and sample operators on the reproducing kernel space

Take the bounded continuous reproducing kernel $K$ on $X\subseteq\mathbb R^d$ with complex Hilbert space $\mathcal H$, probability measure $\rho$ and independent sample $x_1,\ldots,x_n$ of law $\rho$, $n\ge1$, as in [Integral operator and sampled matrix of a reproducing kernel](integral-operator-and-sampled-kernel-matrix.md). For $K_x=K(\cdot,x)$ and $f\in\mathcal H$, with the inner product linear in $f$, define two operators from $\mathcal H$ to itself:

$$
T_{\mathcal H} f=\int_X\langle f,K_x\rangle K_x\,d\rho(x),\qquad
T_n f=\frac1n\sum_{i=1}^n\langle f,K_{x_i}\rangle K_{x_i}.
$$

## Depends on

- [Integral operator and sampled matrix of a reproducing kernel](integral-operator-and-sampled-kernel-matrix.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- L. Rosasco, M. Belkin and E. De Vito, [*On Learning with Integral Operators*](https://www.jmlr.org/papers/volume11/rosasco10a/rosasco10a.pdf), Journal of Machine Learning Research 11 (2010), §2.1, p. 908, footnote 1, §2.3, pp. 909–910, and §3, p. 912, equations (4) and (5).
