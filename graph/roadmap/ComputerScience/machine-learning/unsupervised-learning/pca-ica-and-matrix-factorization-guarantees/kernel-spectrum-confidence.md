# Confidence bound for the spectrum of a sampled reproducing kernel

Let $K$ be a bounded continuous complex reproducing kernel on $X\subseteq\mathbb R^d$, let $\rho$ be a probability measure on $X$, and put $\kappa=\sup_{x\in X}K(x,x)$. Write $L_K$ for the integral operator with kernel $K$ on $L^2(X,\rho)$. For $n\ge 1$ independent samples $x_1,\ldots,x_n$ of law $\rho$, let $G_n$ have entries $K(x_i,x_j)/n$, including the diagonal.

For each $\tau>0$, with probability **strictly greater** than $1-2e^{-\tau}$, there are extended enumerations $(\sigma_j)$ of the eigenvalues of $L_K$ and $(\widehat\sigma_j)$ of those of $G_n$ on a common index set such that

$$
\sum_j(\sigma_j-\widehat\sigma_j)^2\le \frac{8\kappa^2\tau}{n},\qquad
\sup_j |\sigma_j-\widehat\sigma_j|\le 2\kappa\sqrt{\frac{2\tau}{n}}.
$$

The same pairing works for both bounds. Each list counts nonzero eigenvalues with multiplicity and may include extra zeros.

## Depends on

- [Integral operator and sampled matrix of a reproducing kernel](integral-operator-and-sampled-kernel-matrix.md)
- [Extended enumeration of eigenvalues](extended-eigenvalue-enumeration.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Population and sample operators on the reproducing kernel space](population-and-sample-operators-in-kernel-space.md)
- [Hilbert–Schmidt concentration of the sample kernel operator](concentration-in-reproducing-kernel-space.md), for the Hilbert–Schmidt setting and the non-strict estimate.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Hilbert–Schmidt norm of a rank-one matrix](../../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-hs-rank-one.md), in basis coordinates.
- [Hilbert–Schmidt bound for matching compact operator spectra](hilbert-schmidt-spectral-matching.md)
- [Nonzero eigenvalues of fg and gf coincide](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/nonzero-eigenvalues-of-ab-and-ba/has-eigenvalue-comp-iff.md)
- [Geometric multiplicities of fg and gf agree](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/nonzero-eigenvalues-of-ab-and-ba/finrank-eigenspace-comp-eq.md)
- The concentration inequality for independent centred Hilbert space variables in equation (3) and the operator factorizations on pp. 912–913 of the source.

## Sources

- L. Rosasco, M. Belkin and E. De Vito, [*On Learning with Integral Operators*](https://jmlr.org/papers/volume11/rosasco10a/rosasco10a.pdf), Journal of Machine Learning Research 11 (2010), §§2.1–2.5, pp. 908–911 (Hilbert–Schmidt inner product, kernel assumptions, equation (3) and Theorem 5), §3, pp. 912–915 (sampling, Theorem 7 and Propositions 8–9), and §3.2, p. 916, Proposition 10 and its proof. Proposition 10 states strict confidence; Theorem 7 uses the non-strict confidence convention of §2.4. The extra argument for strictness is supplied here.
