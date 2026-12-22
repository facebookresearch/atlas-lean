# Recovering holomorphic zeros from log-modulus moments on two circles

Let $0<r<R$. Suppose $f$ is holomorphic on a neighborhood of the closed disk $|z|\le R$ and has no zeros on the closed annulus $r\le|z|\le R$. From the modulus alone, form the angular moments

$$
 L_k(s)=\frac1{2\pi}\int_0^{2\pi}e^{ik\theta}\log|f(se^{i\theta})|\,d\theta,\qquad s\in\{r,R\},\quad k=0,1,\ldots.
$$

If $a_1,\ldots,a_N$ are the zeros in the disk, listed with multiplicities, then their count and power sums are

$$
 N=\frac{L_0(R)-L_0(r)}{\log(R/r)},\qquad
 S_k=\sum_{j=1}^N a_j^k=2k\,\frac{R^{-k}L_k(R)-r^{-k}L_k(r)}{r^{-2k}-R^{-2k}}\quad(k\ge1).
$$

These are also the argument-principle moments $(2\pi i)^{-1}\oint_{|z|=r} z^k f'(z)/f(z)\,dz$ for $k\ge0$ with counterclockwise orientation (use $N$ at $k=0$). In particular the two means and the moments through order $N$ on the two circles recover the monic polynomial whose roots are the zeros, including repeated zeros and zeros at the origin. Only $|f|$ on the two circles is used: neither the argument of $f$ on them nor the zero-free factor $f(z)/\prod_{j=1}^N(z-a_j)$ needs to be known. For each $N\ge1$, truncating both sets of consecutive angular moments at order $N-1$ is not sufficient in general, even for monic polynomials of known degree $N$.

## Depends on

- [Fourier coefficients of a measure on the circle](../../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md)
- [Argument principle on a closed disc](argument-principle-closed-ball-general.md)
- [Multiplicity from the first nonzero Taylor coefficient](../local-normal-form-of-holomorphic-functions/multiplicity-from-the-first-nonzero-coefficient.md)

## Proof depends on

- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Local normal form](../local-normal-form-of-holomorphic-functions/exists-eq-add-pow-of-analytic-order-at-e.md)
- [The logarithm of the norm is harmonic on the punctured plane](../../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md)
- [Harmonic functions composed with holomorphic maps are harmonic](../../../../potential-theory/comp-analytic-at.md)
- [Newton's identities for absolutely summable sequences](../../../../sequences-and-series/power-series/newton-s-identities-for-summable-sequences/ramanujan-part1-ch3-entry11-corollary-ne-2.md)

## Related topics

- [Jensen's formula](../../../entire-functions/value-distribution-and-zeros/jensen-formula.md): describes the zeroth circular log moment. The higher angular moments distinguish different zero configurations with the same counts and means.

## Expansion

A good expansion links:

- Factorization $f=gP$ on a disc slightly larger than $|z|\le R$, with $g$ holomorphic and zero-free and $P$ the monic polynomial of the zeros (no page yet).
- A zero-free holomorphic function on a disc has a holomorphic logarithm (no page yet).
- The angular moments of $\log|g|$ for zero-free holomorphic $g$ on a circle $|z|=s$: $\log|g(0)|$ at order $0$ and $c_ks^k$ at order $k\ge1$ (no page yet).
- The angular moments of $\log|z-a|$ on $|z|=s>|a|$: $\log s$ at order $0$ and $-a^k/(2ks^k)$ at order $k\ge1$ (no page yet).
- Vieta's formulas and Newton's identities for finitely many roots (no page yet).
- [Argument principle on a closed disc](argument-principle-closed-ball-general.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Local normal form](../local-normal-form-of-holomorphic-functions/exists-eq-add-pow-of-analytic-order-at-e.md)
- [Newton's identities for absolutely summable sequences](../../../../sequences-and-series/power-series/newton-s-identities-for-summable-sequences/ramanujan-part1-ch3-entry11-corollary-ne-2.md)
- [Jensen's formula](../../../entire-functions/value-distribution-and-zeros/jensen-formula.md)

## Sources

The main result is derived here.
