# Singular values of Fourier transformation through two Gaussian windows

Fix $a,b>0$. On complex $L^2(\mathbb R,dx)$, multiply the input by a Gaussian, take the unitary angular-frequency Fourier transform, and multiply the output by a second Gaussian:

$$
 (T_{a,b}f)(\xi)=\frac{e^{-a\xi^2/2}}{\sqrt{2\pi}}\int_{\mathbb R}e^{-i\xi x}e^{-bx^2/2}f(x)\,dx.
$$

Put $q=(\sqrt{1+ab}+\sqrt{ab})^{-1}$ and $\gamma=\sqrt{b^2+b/a}$. The operator is compact and its singular values (the square roots of the nonzero eigenvalues of $T_{a,b}^*T_{a,b}$, with multiplicity) in decreasing order, indexed from zero, are

$$
 s_n=q^{n+1/2},\qquad n=0,1,2,\ldots.
$$

Each is simple. A complete orthonormal family of right singular vectors is $e^{-\gamma x^2/2}p_n(x)$, where $p_n$ is the degree-$n$ orthonormal polynomial for $e^{-\gamma x^2}dx$ with positive leading coefficient. In particular $\|T_{a,b}\|=\sqrt q$, and a unit input attains this norm exactly when it is a scalar of modulus one times the normalized Gaussian of this width. For every integer $N\ge0$, the least operator-norm error among all bounded linear maps of rank at most $N$ is $q^{N+1/2}$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md)
- [Singular value expansion of a compact operator](../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md)
- [Orthogonal polynomial for a weight](../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/orthogonal-polynomial-for-a-weight.md)

## Proof depends on

- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)
- [Approximate identities in L¹(ℝ)](../fourier-transform/approximate-identities/tendsto-e-lp-norm-convolution-rescale-su.md)
- [Eckart–Young theorem in operator norm](../../operator-theory/eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md)

## Related topics

- [Gaussian-window STFT of time-frequency shifted Gaussians](gaussian-stft-phase-space-localization.md): evaluates the STFT of a specified shifted Gaussian, rather than the singular spectrum of the ordinary Fourier transform with two windows.

## Expansion

A good expansion links:

- The kernel of $T_{a,b}^*T_{a,b}$: the integral operator on $L^2(\mathbb R)$ with Gaussian kernel $\frac{1}{2\sqrt{\pi a}}e^{-(b/2+1/(4a))(x^2+y^2)+xy/(2a)}$ (no page yet).
- Invariance, under that kernel operator, of each space $\{P(x)e^{-\gamma x^2/2}:\deg P\le n\}$, with $x^n$-coefficient multiplied by $q^{2n+1}$ (no page yet).
- Completeness in $L^2(\mathbb R)$ of the functions $x^je^{-\gamma x^2/2}$, $j\ge0$ (no page yet).
- Uniqueness of the Fourier transform of an integrable function on $\mathbb R$.
- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)
- [Orthogonal polynomial for a weight](../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/orthogonal-polynomial-for-a-weight.md)
- [Singular value expansion of a compact operator](../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md)
- [Eckart–Young theorem in operator norm](../../operator-theory/eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=199), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, (7.3), printed p. 187, for the Fourier convention; Theorem 6.7, printed p. 161, for singular values of compact operators. The main result is derived here.
