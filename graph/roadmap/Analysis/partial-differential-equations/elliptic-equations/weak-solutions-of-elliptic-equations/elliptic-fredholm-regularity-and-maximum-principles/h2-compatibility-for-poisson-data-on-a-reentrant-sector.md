# An $H^2$ compatibility condition for Poisson data on a reentrant sector

On the unit circular sector $\Omega=\{0<r<1,\ 0<\theta<\omega\}$, where $\pi<\omega<2\pi$, let $u\in H^1_0(\Omega)$ solve $-\Delta u=f$ for real $f\in L^2(\Omega,r\,dr\,d\theta)$. The boundary condition is zero on **both rays and the circular arc**. Set $\nu=\pi/\omega$ and $e_n(\theta)=\sqrt{2/\omega}\sin(n\nu\theta)$ for $n\ge1$. Define

$$
 S(r,\theta)=(r^\nu-r^2)e_1(\theta),\qquad
 p(r,\theta)=\frac{r^{-\nu}-r^\nu}{2\nu}e_1(\theta),\qquad c(f)=\int_\Omega f p\,dA.
$$

Then $u=c(f)S+v$ with $v\in H^2(\Omega)\cap H^1_0(\Omega)$. This is the unique coefficient making the remainder $H^2$. For an explicit (not claimed sharp) estimate put $A=(2\nu)^2/((2\nu)^2-1)$ and $B=1/(1-\nu^2)$. One may take

$$
 \|v\|_{H^2}\le\big(\nu^{-1}+\nu^{-2}+1+6A+4B+3\sqrt B\big)\|f\|_2,
$$

using the $H^2$ norm $\|v\|_{H^2}=\|v\|_2+\|\nabla v\|_2+\|D^2v\|_2$, where $|D^2v|$ is the Frobenius norm of the Euclidean Hessian. It satisfies $\|v\|_{W^{2,2}(\Omega)}/\sqrt3\le\|v\|_{H^2}\le\sqrt2\,\|v\|_{W^{2,2}(\Omega)}$, where $\|v\|_{W^{2,2}(\Omega)}$ is the sum of $\|D^mv\|_2$ over the multi-indices $m$ with $|m|\le2$ (the norm of the linked Sobolev norm page). Thus the compatible sources, for which $u$ itself is $H^2$, form exactly the hyperplane $p^\perp$. The coefficient norm and the distance to this hyperplane are sharp:

$$
 \|c\|=\frac{1}{2\sqrt{1-\nu^2}},\qquad
 \operatorname{dist}_{L^2}(f,p^\perp)=2\sqrt{1-\nu^2}\,|c(f)|.
$$

The unique nearest compatible source is $f-c(f)p/\|p\|_2^2$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Existence and uniqueness of weak solutions of the Dirichlet problem for Poisson's equation](../exists-unique-weak-solution-poisson.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Proof depends on

- [Orthonormality of the sine basis on the unit interval](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md)
- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Completeness of Sobolev spaces on open domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)

## Related topics

- [Boundary H² regularity for divergence-form elliptic Dirichlet problems](boundary-h2-regularity-for-elliptic-dirichlet.md): the smooth-boundary estimate does not apply at the reentrant vertex; the obstruction here describes what replaces it for this sector.

## Expansion

A good expansion links these prerequisites:

- Sine and cosine expansions on $(0,\omega)$: Parseval's identity for $\sqrt{2/\omega}\sin(n\nu\theta)$, $n\ge1$, and for $1/\sqrt\omega$, $\sqrt{2/\omega}\cos(n\nu\theta)$, $n\ge1$.
- The angular mode expansion of $H^1_0(\Omega)$ in the coordinates $t=-\log r$: the energy identity and the zero value of each mode at $t=0$.
- The half-line Green function of $-U''+a^2U=h$ with $U(0)=0$, and its weighted $L^2$ bounds.
- Young's inequality for convolution with an integrable kernel on $L^2(\mathbb R)$.
- A continuous function on $\overline\Omega$ that is $C^1$ in $\Omega$, vanishes on $\partial\Omega$ and has square-integrable gradient lies in $H^1_0(\Omega)$.
- The Hessian of a function $U(-\log r)\,k(\theta)$ in the polar orthonormal frame.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=242), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, (6.5.10)–(6.5.14), printed pp. 232–233, for the sine separation and radial powers for harmonic functions with zero data on the two radial sides (the book prescribes the data on the circular arc).

The main result is derived here.
