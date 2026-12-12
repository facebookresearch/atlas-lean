# Privacy of the Gaussian matrix estimate for fixed data

Let $n,d\ge 1$ and fix a full-rank real $n\times n$ query matrix $A$ and a factorization $A=BC$ with $B,C\in\mathbb R^{n\times n}$. Write $\gamma=\max_{1\le i\le n}\|C_{:,i}\|_2$ for the largest Euclidean column norm of $C$. The inputs are fixed, nonadaptive matrices $G\in\mathbb R^{n\times d}$ whose rows all have Euclidean norm at most $\zeta$, where $\zeta\ge 0$. Neighbours differ in a single row, and the Euclidean norm of the difference in that row is at most $\zeta$.

For $\varepsilon>0$ and $0<\delta<1$, let the entries of $Z\in\mathbb R^{n\times d}$ be independent, each with normal law of mean zero and variance

$$
\sigma^2=\frac{\gamma^2\zeta^2\bigl(2\ln(1/\delta)+\varepsilon\bigr)}{\varepsilon^2}.
$$

Then releasing the [matrix-factorization estimate](matrix-factorization-estimate.md) $B(CG+Z)$ of $AG$ is $(\varepsilon,\delta)$-differentially private. The full-rank square factorization makes $C$ invertible, so $\gamma>0$. At $\zeta=0$ the variance is zero: each entry has the [point mass at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Real.lean#L226 "ProbabilityTheory.gaussianReal_zero_var") and $Z=0$ almost surely. This statement does not cover singular query matrices, rectangular encoders such as the binary-tree encoder for prefix sums, adaptively chosen inputs, or other noise calibrations.

## Proof sketch

For neighbouring $G,H$, the [single-row sensitivity bound](matrix-factorization-sensitivity.md) gives $\|CG-CH\|_F\le\gamma\zeta$. If $\zeta=0$, the row bound permits only the zero input, so there are no distinct neighbouring inputs. For $\zeta>0$, listing the $nd$ entries as a vector identifies the Frobenius norm with the Euclidean norm. The required [Gaussian calibration](gaussian-calibration-for-matrix-privacy.md) is thus for sensitivity bound $\Delta=\gamma\zeta$, before applying $B$. Multiplication by the fixed matrix $B$ is [continuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Matrix.lean#L155 "Continuous.matrix_mul"), hence [measurable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L494 "Continuous.measurable"); post-processing preserves the same privacy parameters.

## Depends on

- [The estimate from a matrix factorization](matrix-factorization-estimate.md)
- [Maximum Euclidean column norm](max-column-l2-norm.md)
- [Single-row Euclidean adjacency](row-l2-adj.md) (the linked relation also allows identical inputs)
- [Multivariate normal distribution](../../../Probability/distributions/continuous/multivariate-normal-distribution/README.md)
- [Differential privacy](../differential-privacy/differentially-private.md)

## Proof depends on

- [Frobenius norm](../../../Analysis/partial-differential-equations/hessian-estimates-for-the-equation/frobenius-norm.md)
- [Sensitivity of a matrix factorization](matrix-factorization-sensitivity.md)
- [Gaussian calibration for the nonadaptive matrix mechanism](gaussian-calibration-for-matrix-privacy.md)
- [Post-processing by a measurable map](../differential-privacy/map.md)

## Sources

- S. Denisov, H. B. McMahan, K. Rush, A. Smith and A. Thakurta, [Improved Differential Privacy for SGD via Optimal Private Linear Operators on Adaptive Streams](https://proceedings.neurips.cc/paper_files/paper/2022/hash/271ec4d1a9ff5e6b81a6e21d38b1ba96-Abstract-Conference.html), NeurIPS 2022, §1, p. 2 (full rank and equation (1)); Definition 3.1 and Theorem 3.1, p. 5 (neighbours, fixed data, square factors and the displayed variance; the theorem is adapted from Li et al.). See also [arXiv:2202.08312v3](https://arxiv.org/abs/2202.08312v3), Appendix D, proof of Theorem 2.1 (flattening), and Appendix E.1, proof of Theorem 3.1 (single-row sensitivity, Gaussian noise and post-processing).
