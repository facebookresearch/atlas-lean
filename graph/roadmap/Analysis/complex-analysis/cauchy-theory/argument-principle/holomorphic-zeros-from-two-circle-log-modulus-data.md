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

These are also the argument-principle moments $(2\pi i)^{-1}\oint_{|z|=r} z^k f'(z)/f(z)\,dz$ for $k\ge0$ with counterclockwise orientation (use $N$ at $k=0$). In particular the two means and the moments through order $N$ on the two circles recover the monic polynomial whose roots are the zeros, including repeated zeros and zeros at the origin. No boundary phase or zero-free factor of $f$ needs to be known. For each $N\ge1$, truncating both sets of consecutive angular moments at order $N-1$ is not sufficient in general, even for monic polynomials of known degree $N$.

## Depends on

- [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md): the convention here is the positive sign $e^{ik\theta}$ with normalized angular measure. Each real logarithmic density is continuous on its measured circle, so its positive and negative parts define finite measures. This sign choice recovers $a_j^k$ rather than its conjugate.
- [Argument principle on a closed disc](argument-principle-closed-ball-general.md): the unweighted contour integral counts orders of zeros because there are no poles. The measurements in this statement use only real log moduli and not the complex logarithmic derivative.

## Proof depends on

- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): there are finitely many zeros in the closed disk: infinitely many would have an accumulation point there. Applying the identity theorem to $f$ and zero in a slightly larger open disk would contradict nonvanishing on the annulus.
- [Local normal form](../local-normal-form-of-holomorphic-functions/exists-eq-add-pow-of-analytic-order-at-e.md): around a zero of order $m$, the first nonzero Taylor coefficient gives $(z-a)^m$ times a nonvanishing analytic factor. Dividing out the finitely many linear factors yields $f(z)=g(z)\prod_j(z-a_j)$, with $g$ holomorphic and nonzero on a slightly larger disk than $|z|\le R$ (shrink the given neighborhood by compactness). The logarithmic derivative is $g^\prime/g+\sum_j1/(z-a_j)$. The integral of $z^k g^\prime/g$ vanishes by its convergent Taylor series on the circle. The nonnegative-power polynomial part of $z^k/(z-a_j)$ also integrates to zero, leaving $a_j^k/(z-a_j)$ for $k\ge1$. The last simple-pole kernel has integral $2\pi i$ by its geometric series on $|z|=r$. This proves the contour interpretation, also for $k=0$ by using the kernel directly.
- [The logarithm of the norm is harmonic on the punctured plane](../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md): the function $w\mapsto\log|w|$ is harmonic off zero. For a single zero $a$ and $s\ge r>|a|$, the identity $\log|se^{i\theta}-a|=\log s-\operatorname{Re}\sum_{j\ge1}(a/s)^j e^{-ij\theta}/j$ follows by integrating the geometric series for $1/(1-w)$ from $0$ to $w=(a/s)e^{-i\theta}$ and taking real parts. The expansion is absolutely uniform in $\theta$. Its mean is $\log s$ and its $k$th positive-sign moment is $-a^k/(2ks^k)$ for $k>0$, including the case $a=0$.
- [Harmonic functions composed with holomorphic maps are harmonic](../../../potential-theory/comp-analytic-at.md): $u=\log|g|$ is harmonic on the entire larger disk by composition. For its moment $v_k(s)$ with the same convention, integration of the polar Laplace equation and two integrations by parts around the circle give $s^2v_k^{\prime\prime}+s v_k^\prime-k^2v_k=0$. Differentiation is legitimate for positive radii by smoothness. In $\log s$ this is a constant-coefficient equation. Boundedness at zero excludes the $s^{-k}$ solution for $k>0$ and the logarithmic solution for $k=0$. Hence the zeroth moment is constant, equal to $u(0)$ by continuity; for $k>0$ the moment is $c_k s^k$. Adding the zero factors gives $L_0(s)=u(0)+N\log s$ and $L_k(s)=c_ks^k-S_k/(2ks^k)$. Subtract at the two radii as in the formulas above to eliminate the unknown regular harmonic contribution.
- [Newton's identities for absolutely summable sequences](../../../sequences-and-series/power-series/newton-s-identities-for-summable-sequences/ramanujan-part1-ch3-entry11-corollary-ne-2.md): for the finite list of roots, Newton’s identities recursively give $e_0=1$ and $j e_j=\sum_{k=1}^j(-1)^{k-1}e_{j-k}S_k$ for $1\le j\le N$. Thus $\sum_{j=0}^N(-1)^je_j z^{N-j}$ is the desired monic polynomial (one for the empty list). For sharpness choose $0<d<r^N$ and take $z^N-d$ and $z^N+d$. Their means on both circles are $N\log s$. Their log moduli are $2\pi/N$-periodic in the angular variable, so every moment of order $1,\ldots,N-1$ is zero by shifting the integration variable. The root multisets nevertheless differ. This shows sharpness for the stated cutoff, not a lower bound for all conceivable measurements.

## Related topics

- [Jensen's formula](../../entire-functions/jensen-formula.md): describes the zeroth circular log moment. The higher angular moments distinguish different zero configurations with the same counts and means.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.8)–(6.4.10), printed p. 227, for the radial powers of harmonic angular modes and the regular disk expansion. Showing that the circular mean equals the center value is posed as an exercise in Exercise 6.4.1, printed p. 229. The two-radius elimination of the zero-free factor, the zero reconstruction and the cutoff counterexample are deductions here.
