# Spectrum of the harmonic transfer between opposite box faces

Let $a,b,c>0$, $D=(0,a)\times(0,b)$ and $H=L^2(D;\mathbb R)$ with Lebesgue measure. For positive integers $m,n$ put

$$
e_{mn}(x,y)=\frac{2}{\sqrt{ab}}\sin\!\left(\frac{\pi mx}{a}\right)\sin\!\left(\frac{\pi ny}{b}\right),
\qquad k_{mn}=\pi\sqrt{\frac{m^2}{a^2}+\frac{n^2}{b^2}}.
$$

For any finite real linear combination $h$ of these functions, let $u$ be harmonic in $D\times(0,c)$ and continuous on the closed box, with value $h$ on the top face $z=c$ and zero on the other five faces. Identify both horizontal faces with $D$. Define the flux on the bottom face by the **inward** derivative

$$
(Th)(x,y)=\lim_{z\downarrow 0}\frac{u(x,y,z)-u(x,y,0)}{z}.
$$

For these data the solution exists, is unique and has the indicated derivative. The map $T$ extends uniquely to a bounded linear operator on $H$. It is compact and positive: it is symmetric and $\langle Th,h\rangle\ge 0$ for all $h\in H$.

The $e_{mn}$ form an orthonormal basis of $H$ and

$$
Te_{mn}=s_{mn}e_{mn},\qquad s_{mn}=\frac{k_{mn}}{\sinh(c k_{mn})}.
$$

The positive singular values are these eigenvalues, counted once for each pair $(m,n)$ even when several pairs give the same wavenumber. There is no constant mode. For general $L^2$ data the assertion concerns the bounded extension, not a classical boundary trace at the top.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) and [Sine basis functions on $[0, 1]$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md) for the real face space and the rescaled modes.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md) for $\Delta u=0$ in the box and [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md) for the finite sums.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md), [Positive operator on a real or complex inner product space](../../bounded-operators/positive-operator-hilbert.md) and [Singular value expansion of a compact operator](../ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md).

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md) and [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md) for completeness of the products.
- [Second derivative of a Dirichlet sine eigenfunction](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md), [Derivative of the real hyperbolic sine](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/derivative-of-real-hyperbolic-sine.md) and [Derivative of the real hyperbolic cosine](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/derivative-of-real-hyperbolic-cosine.md) for separation of variables.
- [Weak maximum principle for subharmonic functions](../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-laplaci.md) for uniqueness.
- [Action of a diagonal operator on the basis](../../integral-and-multiplication/diagonal-operators/diagonal-operator-apply-basis.md) and [Compact diagonal operators on ℓ²](../../integral-and-multiplication/diagonal-operators/is-compact-operator-diagonal-clm-iff.md) for the extension in sine coordinates.

## Expansion

Establish the product basis and the separated solution with vertical factor $\sinh(k_{mn}z)/\sinh(k_{mn}c)$. Check the sign at the bottom and justify compactness and multiplicities for the extension.

## Sources

The positive compact extension and its singular values are derived here. For the separation of variables and wavenumber conventions: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=247), University of Toronto APM346, snapshot of 7 June 2021, §6.6.2, (6.6.12)–(6.6.19), printed pp. 237–238 (not read; unverified).
