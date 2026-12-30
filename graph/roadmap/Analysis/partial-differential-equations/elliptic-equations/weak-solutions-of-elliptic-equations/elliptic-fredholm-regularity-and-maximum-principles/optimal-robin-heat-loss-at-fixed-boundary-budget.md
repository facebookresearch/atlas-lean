# Optimal Robin heat loss at fixed boundary budget

Let $\Omega\subset\mathbb R^d$ be bounded, connected and nonempty with smooth boundary. Use ordinary volume $dx$, surface measure $dS$ (counting measure on the ends of an interval), and the **outward** unit normal $\nu$. Fix a total budget $m>0$. A design is a nonnegative $\sigma\in L^\infty(\partial\Omega)$ with $\int_{\partial\Omega}\sigma\,dS=m$; there is no prescribed upper bound on its pointwise values. Its first Robin heat-decay rate is the infimum over nonzero $u\in H^1(\Omega)$ of

$$\frac{\int_\Omega |\nabla u|^2 dx+\int_{\partial\Omega}\sigma|Tu|^2 dS}{\int_\Omega |u|^2 dx},$$

where $Tu$ is the boundary trace. Write $A$ for the Dirichlet Laplacian $-\Delta$, $D$ for its first eigenvalue and $V=|\Omega|$. For $0\le\lambda<D$ set $v_\lambda=(A-\lambda)^{-1}1$. The optimal rate $\Lambda(m)$ is the **unique** $0<\lambda<D$ satisfying

$$m=M(\lambda):=V\lambda+\lambda^2\int_\Omega v_\lambda\,dx.$$

The unique maximizing design up to surface-null sets, and a first eigenfunction with boundary trace identically one, are

$$\sigma_m=-\Lambda(m)\partial_\nu v_{\Lambda(m)},\qquad u_m=1+\Lambda(m)v_{\Lambda(m)}.$$

In particular the optimal density is smooth and strictly positive everywhere, including on every boundary component.

**Budget limits.** Let $t=A^{-1}1$ be the torsion function, $\mathcal T=\int_\Omega t$, $\phi$ the positive $L^2$-normalized first Dirichlet eigenfunction, and $h=\int_\Omega\phi>0$. Then

$$\begin{aligned}
\Lambda(m)&=m/V-\mathcal T m^2/V^3+O_\Omega(m^3),&\quad \sigma_m/m&\longrightarrow-\partial_\nu t/V &&(m\downarrow0),\\
\Lambda(m)&=D-D^2h^2/m+O_\Omega(m^{-2}),& \sigma_m/m&\longrightarrow-\partial_\nu\phi/(D h) &&(m\to\infty).
\end{aligned}$$

Both boundary limits are uniform. The small-budget slope and curvature determine volume and torsional rigidity. The large-budget limit and first correction give $D$ and the weight $h^2$ of its eigenfunction in Dirichlet heat content.

**Equivalent records.** Knowing $\Lambda(m)$ for all positive budgets is equivalent to knowing $H(s)=\langle 1,e^{-sA}1\rangle$ for all $s>0$ (Dirichlet cooling from initial temperature one). The resulting spectral record weights each eigenspace by the squared norm of its projection of $1$, rather than counting its multiplicity; modes orthogonal to $1$ contribute nothing.

## Depends on

- [Sobolev trace theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)
- [Trace characterization of W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md)
- [Rayleigh-quotient infimum of a divergence-form operator](../../../p-lya-s-conjecture-on-laplacian-eigenvalues/first-eigenvalue.md): with conductivity $1$ this infimum is the first Dirichlet eigenvalue $D$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): gives the resolvent $(A-\lambda)^{-1}$ and the semigroup $e^{-sA}$ used in the statement.

## Proof depends on

- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Poincaré inequality on W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Boundary H² regularity for divergence-form elliptic Dirichlet problems](boundary-h2-regularity-for-elliptic-dirichlet.md)
- [Higher interior and boundary Sobolev regularity for elliptic equations](higher-elliptic-sobolev-regularity.md)
- [Strong maximum principle for uniformly elliptic operators](strong-maximum-principle-for-elliptic-operators.md)
- [Hopf's boundary-point lemma](hopf-boundary-point-lemma.md)
- [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md)
- [Stein's universal Sobolev extension theorem on Lipschitz domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/stein-universal-sobolev-extension.md)
- [Plancherel inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)

## Expansion

A good expansion links:

- the first Robin eigenvalue of a nonnegative bounded boundary density (a definition page for the Robin quadratic form and its infimum; Ivrii, §13.1.1, printed p. 359);
- the torsion function $A^{-1}1$ and the torsional rigidity $\int_\Omega A^{-1}1$ (a definition page);
- the Dirichlet heat content $H(s)=\langle 1,e^{-sA}1\rangle$ (a definition page);
- the orthonormal basis of real Dirichlet eigenfunctions of the Laplacian on a bounded smooth domain, with eigenvalues increasing to infinity, and the resulting eigen-expansions of the resolvent and the heat semigroup;
- simplicity of the first Dirichlet eigenvalue on a connected domain, with an eigenfunction positive inside;
- for a real function in $H^1_0$, its negative part lies in $H^1_0$, with gradient $-\mathbf 1_{\{u<0\}}\nabla u$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=369), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, (13.1.1)–(13.1.5), printed p. 359, for the Laplace eigenproblem and the Robin boundary quadratic form with its normal convention. The main result is derived here.
