# Maximum log-mean density from finite circle moments

Let $m$ be probability arclength on the unit circle $\mathbb T=\{|z|=1\}$, with $z$ the coordinate on $\mathbb T$. Fix $N\ge1$, $c_0\in\mathbb R$ and $c_1,\ldots,c_N\in\mathbb C$, with $c_{-k}=\overline{c_k}$. A representing measure is a finite positive Borel measure $\mu$ on $\mathbb T$ with $\int z^{-k}\,d\mu=c_k$ for $0\le k\le N$. Set $T_{jk}=c_{j-k}$ for $0\le j,k\le N$. For the decomposition $\mu=w\,dm+\mu_s$, with $\mu_s\perp m$, consider

$$
 \mathcal L(\mu)=\int\log w\,dm.
$$

Allow $\log 0=-\infty$; the positive part is integrable since $\log^+w\le w$. This is the mean logarithm of the density, **not** differential Shannon entropy.

If $T$ is positive definite, let $e_0=(1,0,\ldots,0)^{\mathsf T}$, $s=1/(T^{-1})_{00}$, and let $P(z)=\sum_{j=0}^N p_jz^j$ have coefficient column $p=sT^{-1}e_0$. Then $P(0)=1$, and $P$ has no zeros in the closed unit disk. The largest possible $\mathcal L$ is $\log s$, attained by exactly one measure, which has no singular part and has density $w_*=s/|P|^2$. More precisely, with $v=w/w_*$, every representing measure satisfies the extended nonnegative identity

$$
 \log s-\mathcal L(\mu)=\int(v-1-\log v)\,dm+\frac1s\int |P|^2\,d\mu_s.
$$

If $T$ is positive semidefinite but singular, there is exactly one representing measure. It is supported on at most $N$ points and its log mean is $-\infty$; this includes the zero measure. If $T$ is not positive semidefinite, there is no representing measure.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)

## Proof depends on

- [Toeplitz matrix](../../../../LinearAlgebra/special-matrices/toeplitz-block-and-offset-diagonal-means-sample-correlation/toeplitz-matrices/is-toeplitz-matrix.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Fourier series of a square-integrable function converge in L²](../../fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Mean-value property of harmonic functions, and its converse](../../../potential-theory/maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md)
- [The logarithm of the norm is harmonic on the punctured plane](../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Expansion

A good expansion links:

- the Gram identity $\int|Q|^2\,d\mu=q^*Tq$ for a representing measure $\mu$ and a polynomial $Q$ of degree at most $N$ with coefficient column $q$ (no page yet);
- the zero-free property of the predictor polynomial: for positive definite $T$, $P$ has no zeros in the closed unit disk (no page yet);
- the moment property of $s/|P|^2\,dm$: it reproduces $c_0,\ldots,c_N$ (no page yet);
- the uniqueness, atomic support and existence of the representing measure for singular positive semidefinite $T$ (no page yet);
- [Toeplitz matrix](../../../../LinearAlgebra/special-matrices/toeplitz-block-and-offset-diagonal-means-sample-correlation/toeplitz-matrices/is-toeplitz-matrix.md);
- [Mean-value property of harmonic functions, and its converse](../../../potential-theory/maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md);
- [The logarithm of the norm is harmonic on the punctured plane](../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md);
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.19), printed p. 162, for the normalized complex Fourier coefficient convention. The main result is derived here.
