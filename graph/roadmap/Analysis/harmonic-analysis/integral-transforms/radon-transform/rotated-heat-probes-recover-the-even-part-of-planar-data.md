# Rotated heat probes recover the even part of planar data

Let $\mu$ be a finite real signed Borel measure on $\mathbb R^2$, with no support or moment bound. Fix a known real positive definite $2\times2$ matrix $D_0$ and, for an angle $\alpha$, let $D_\alpha=R_\alpha D_0R_\alpha^{\top}$, where $R_\alpha$ is the rotation through $\alpha$. In each experiment start from this same measure, evolve by $u_t=\operatorname{tr}(D_\alpha\nabla^2 u)$ and record only $u(t,0)$; here evolving means convolving $\mu$ with the Gaussian kernel of $D_\alpha$ at time $t>0$, so that

$$u(t,0)=\int_{\mathbb R^2}(4\pi t)^{-1}(\det D_\alpha)^{-1/2}e^{-y^{\top}D_\alpha^{-1}y/(4t)}\,d\mu(y).$$

If the two eigenvalues of $D_0$ differ, the exact records determine **precisely**

$$\mu_{\rm ev}=\tfrac12(\mu+(-I)_*\mu),$$

including $\mu(\{0\})$. Equivalently, two measures give the same data if and only if they have the same even part. It suffices to know readings for all pairs in $A\times T$, where $A$ contains distinct orientations modulo $\pi$ accumulating at an orientation, and $T\subset(0,\infty)$ has a limit point in $(0,\infty)$. The experiments change the diffusion tensor, not the receiver position.

If there are only finitely many orientations, even knowing all positive times does **not** suffice: there exist two distinct even, nonnegative, smooth probability densities supported in a compact annulus, giving identical records in every one of those orientations. If the tensor is isotropic, the identifiable data are exactly the radial measure $|x|_*\mu$ for any nonempty set of orientations and the above time sampling. These are noiseless uniqueness statements, not stability estimates.

## Depends on

- [Fundamental solution of the heat equation](../../../partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md): the kernel above is $(\det D_\alpha)^{-1/2}\Phi(t,D_\alpha^{-1/2}x)$, where $\Phi$ is this page's kernel with $n=2$.
- [Fourier coefficients of a measure on the circle](../../fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fourier transforms determine finite signed measures](../../../../MeasureTheory/measures/signed-measure-fourier-uniqueness/eq-of-integral-exp-eq.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)

## Related topics

- [Radon transform on the plane](radon.md): the usual planar Radon transform integrates over straight lines; the level sets of the quadratic functions used here are centered ellipses.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=199), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.A, Remark 5.2.A.2(a), (5.2.A.3), printed p. 189, for the Fourier transform of the positive definite Gaussian, and §5.3.1, (5.3.3)–(5.3.5), printed p. 198, for the scalar heat multiplier on the line: the Gaussian heat kernel by which the statement defines the evolution.
- The main result is derived here; its proof is in the pull request description, which credits the sources it uses at the steps where it uses them.

## Expansion

A good expansion links:

- Morera's theorem, used with Fubini to show that integrals such as $\int e^{-sQ(y)}\,d\nu(y)$ are holomorphic in a complex parameter;
- the identity theorem for holomorphic functions of one complex variable on a connected open set;
- the [Weierstrass approximation theorem on the unit interval](../../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/dense-polynomial-functions.md);
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md), for finite measures that agree on a π-system generating the Borel sets;
- the change of variables to polar and log-polar coordinates in the plane;
- a page defining the even part $\tfrac12(\mu+(-I)_*\mu)$ of a finite signed measure on $\mathbb R^2$.
