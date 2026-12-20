# Integral operator and sampled matrix of a reproducing kernel

Let $X\subseteq\mathbb R^d$ carry a probability measure $\rho$. Let $K:X\times X\to\mathbb C$ be a bounded continuous reproducing kernel: it is conjugate symmetric and positive definite, with complex Hilbert space $\mathcal H$ of functions on $X$ in which $K_x=K(\cdot,x)$ satisfies $f(x)=\langle f,K_x\rangle$ for every $f\in\mathcal H$. The inner product is linear in the first argument. Put $\kappa=\sup_{x\in X} K(x,x)$.

The integral operator $L_K$ on the complex space $L^2(X,\rho)$ and the normalized kernel matrix $G_n$ of $n\ge 1$ independent samples $x_1,\ldots,x_n$ with law $\rho$ are given by

$$
(L_K f)(x)=\int_X K(x,s)f(s)\,d\rho(s),\qquad
(G_n)_{ij}=\frac{K(x_i,x_j)}{n}\quad(1\le i,j\le n).
$$

The formula for the matrix includes $i=j$.

## Depends on

- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- L. Rosasco, M. Belkin and E. De Vito, [*On Learning with Integral Operators*](https://www.jmlr.org/papers/volume11/rosasco10a/rosasco10a.pdf), Journal of Machine Learning Research 11 (2010), §2.1, p. 908, footnote 1 (inner product), §2.3, pp. 909–910 (kernel assumptions, sections and diagonal supremum), and §3, p. 912 (sampling, integral operator and matrix).
