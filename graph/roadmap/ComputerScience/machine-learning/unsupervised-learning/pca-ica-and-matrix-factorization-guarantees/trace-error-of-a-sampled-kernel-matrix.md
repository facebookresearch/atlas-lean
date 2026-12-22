# Trace error of a sampled kernel matrix

For a bounded continuous complex reproducing kernel $K$ on $X\subseteq\mathbb R^d$, let $\rho$ be a probability measure on $X$ and $x_1,\ldots,x_n$ independent samples with law $\rho$, $n\ge1$. Write $\kappa=\sup_{x\in X} K(x,x)$. Take extended enumerations $(\sigma_j)$ and $(\widehat\sigma_j)$ of the eigenvalues of the integral operator $L_K$ and the normalized matrix $G_n$, respectively, on a common index set, counting nonzero eigenvalues with multiplicity and allowing zeros. Write $T_{\mathcal H}$ and $T_n$ for the corresponding population and sample operators on the reproducing kernel space $\mathcal H$.

For each $\tau>0$, with probability at least $1-2e^{-\tau}$,

$$
\left|\sum_j(\sigma_j-\widehat\sigma_j)\right|
=\left|\operatorname{tr}(T_{\mathcal H})-\operatorname{tr}(T_n)\right|
\le 2\kappa\sqrt{\frac{2\tau}{n}}.
$$

Here $\operatorname{tr}$ denotes the sum of the diagonal entries in an orthonormal basis.

## Depends on

- [Integral operator and sampled matrix of a reproducing kernel](integral-operator-and-sampled-kernel-matrix.md)
- [Population and sample operators on the reproducing kernel space](population-and-sample-operators-in-kernel-space.md)
- [Extended enumeration of eigenvalues](extended-eigenvalue-enumeration.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Proof depends on

- [The trace-class ideal and its basis-independent cyclic trace](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)
- [Basis Trace rank One](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/basis-trace-rank-one.md)
- [Spectral theorem for compact normal operators](../../../../Analysis/operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Nonzero eigenvalues of fg and gf coincide](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/nonzero-eigenvalues-of-ab-and-ba/has-eigenvalue-comp-iff.md)
- [Geometric multiplicities of fg and gf agree](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/nonzero-eigenvalues-of-ab-and-ba/finrank-eigenspace-comp-eq.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- The spectral decompositions in Propositions 8 and 9 and the diagonal trace formulas in the direct proof of Proposition 11 of the source.

## Sources

- L. Rosasco, M. Belkin and E. De Vito, [*On Learning with Integral Operators*](https://www.jmlr.org/papers/volume11/rosasco10a/rosasco10a.pdf), Journal of Machine Learning Research 11 (2010), §2.1, p. 908 (trace), §§2.3–2.5, pp. 909–911 (kernel, scalar concentration (2) and enumeration convention), §3, pp. 912–915 (operators and Propositions 8 and 9), and §3.2, p. 916, Proposition 11 and its direct proof, with the notation of Proposition 10.
