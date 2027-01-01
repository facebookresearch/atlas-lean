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

- [Dirichlet eigenbasis of the Laplacian with resolvent and heat expansions](dirichlet-eigenbasis-with-resolvent-and-heat-expansions.md): the Dirichlet eigenbasis and the eigen-expansions of the resolvent and the heat semigroup.
- [Simple first Dirichlet eigenvalue with a positive eigenfunction](simple-positive-first-dirichlet-eigenfunction.md): the first Dirichlet eigenvalue is simple, with an eigenfunction positive in $\Omega$.
- [The negative part of a zero-trace Sobolev function](../../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/the-negative-part-of-a-zero-trace-sobolev-function.md): the negative part of an $H^1_0$ function lies in $H^1_0$, with gradient $-\mathbf 1_{\{u<0\}}\nabla u$.
- [Parseval’s identity for a Hilbert basis](../../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md): Parseval's identity for a Hilbert basis.
- [Higher interior and boundary Sobolev regularity for elliptic equations](higher-elliptic-sobolev-regularity.md): weak solutions with smooth data on a smooth domain are smooth up to the boundary, with Sobolev estimates.
- [Sobolev embedding into continuous functions on bounded Lipschitz domains](../../../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md): $W^{s,2}$ embeds continuously into continuous functions on the closure of a bounded Lipschitz domain for $s>d/2$.
- [Strong maximum principle for uniformly elliptic operators](strong-maximum-principle-for-elliptic-operators.md): the strong maximum principle.
- [Uniform interior tangent balls for bounded $C^{1,1}$ domains](../../regularity-of-domain-boundaries/uniform-interior-tangent-balls-for-bounded-c11-domains.md): a bounded domain with $C^{1,1}$ boundary has interior tangent balls of a fixed radius at every boundary point.
- [Hopf's boundary-point lemma](hopf-boundary-point-lemma.md): Hopf's boundary-point lemma.
- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the product rule, for the gradients of $w=ug$ and $u|g|^2$ in the ground-state calculation.
- [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): Green's first identity.
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): density of functions smooth up to the boundary in $H^1(\Omega)$.
- [Point-separating subalgebras are dense](../../../../../Topology/function-spaces/stone-weierstrass-theorem/point-separating-subalgebras-are-dense.md): a point-separating subalgebra of continuous functions on a compact space is dense.
- Bounded continuous functions are dense in $L^1$ of a finite Borel measure on a compact metric space (Mathlib, `MeasureTheory.Lp.boundedContinuousFunction_dense`).
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the intermediate value theorem.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): dominated convergence, for series and parameter integrals.
- [Integrating a countable sum of nonnegative functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md): a countable sum of nonnegative functions is integrated term by term.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): a locally uniform limit of holomorphic functions is holomorphic.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): the identity theorem for holomorphic maps.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): a finite measure on $[0,\infty)$ is determined by its Laplace transform at the nonnegative integers.
- [Continuous functions equal almost everywhere agree everywhere](../../../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md): continuous functions equal almost everywhere for a measure positive on open sets agree everywhere.

## Expansion

- Check the Laplace eigenproblem and the Robin boundary quadratic form with its normal convention against Victor Ivrii, *Partial Differential Equations*, §13.1.1, (13.1.1)–(13.1.5), p. 359.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=369), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, (13.1.1)–(13.1.5), printed p. 359, for the Laplace eigenproblem and the Robin boundary quadratic form with its normal convention. The main result is derived here.
