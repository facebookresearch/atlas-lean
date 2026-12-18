# Hearon's spectral theorems for linear compartmental systems

Every eigenvalue of a compartmental matrix has nonpositive real part and none is purely imaginary except zero; for mammillary systems all eigenvalues are real and interlace with the peripheral exit rates, so concentrations are sums of real exponentials without damped oscillations.

Let $A$ be a real $n\times n$ compartmental matrix, $a_{ij}\ge0$ for $i\ne j$ and $\sum_ia_{ij}\le0$ for every $j$. For the mammillary case let compartment $1$ exchange with each peripheral compartment $i=2,\dots,n$ at positive rates $a_{i1}$ and $a_{1i}$, peripheral compartments not exchanging with each other, and let $d_i=-a_{ii}>0$ be the total exit rate of peripheral $i$, with the $d_i$ distinct.

**Theorem (Hearon, 1963).** Under the hypotheses above every eigenvalue $\lambda$ of $A$ satisfies $\operatorname{Re}\lambda\le0$, with $\operatorname{Re}\lambda=0$ only for $\lambda=0$. In the mammillary case $A$ is similar to a symmetric matrix, its eigenvalues $-\mu_1,\dots,-\mu_n$ are real with $\mu_i\ge0$, and after ordering $d_2<\dots<d_n$,

$$
\mu_1<d_2<\mu_2<d_3<\dots<d_n<\mu_n .
$$

## Depends on

- [Is Compartmental Matrix](../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/is-compartmental-matrix.md)

## Proof depends on

- [Is Compartmental Matrix](../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/is-compartmental-matrix.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Compartmental matrices: nonnegative off-diagonal entries and nonpositive column sums, and Gershgorin bounds
2. Symmetrization of mammillary systems by a positive diagonal similarity
3. Real spectrum and interlacing with peripheral exit rates via the secular equation

## Sources

- [J. Z. Hearon, *Theorems on linear systems*, Ann. N. Y. Acad. Sci. 108 (1963), 36-68](https://doi.org/10.1111/j.1749-6632.1963.tb13364.x)
