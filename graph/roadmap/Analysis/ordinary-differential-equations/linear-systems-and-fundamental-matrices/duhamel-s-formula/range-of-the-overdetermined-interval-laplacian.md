# The range of the interval Laplacian with three endpoint conditions

On $L^2(0,L;\mathbb C)$, $0<L<\infty$, let $Au=-u''$ with domain $\{u\in H^2(0,L):u(0)=u'(0)=u(L)=0\}$. For each complex $z$, let $s_z$ solve $s_z''+zs_z=0$, $s_z(0)=0$, $s_z'(0)=1$; thus $s_0(t)=t$. Then $A-zI$ is injective and its range is the closed hyperplane

$$
\left\{f\in L^2(0,L):\int_0^L s_z(L-t)f(t)\,dt=0\right\}.
$$

For precisely these forcings the unique solution of $(A-zI)u=f$ is

$$
u(x)=-\int_0^x s_z(x-t)f(t)\,dt.
$$

In particular, the whole complex plane is residual spectrum (injective operator with nondense range), not point spectrum. The compatibility condition is valid also at the ordinary two-endpoint Dirichlet eigenvalues; there is no division by $s_z(L)$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): $H^2=W^{2,2}$ uses square-integrable weak derivatives through order two.
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): use the traces of $u$ and of $u^\prime$; their continuous representatives on a bounded interval give the endpoint values. The domain is dense since it contains the smooth compactly supported functions.

## Proof depends on

- [Forward uniqueness of the Duhamel solution](forward-duhamel-eq-on.md): with zero initial data the forward Duhamel kernel for the first component of $(u,u^\prime)$ is $-s_z$ for a forcing $f$ in $-u^{\prime\prime}-zu=f$. This first gives the formula for continuous forcing (regard complex pairs as a real vector space). It also works directly for $f\in L^2$: on the bounded interval $f\in L^1$, the smooth kernels $s_z,s_z^\prime$ are bounded, and differentiation of the integral in the weak sense gives $u^\prime=-\int_0^x s_z^\prime(x-t)f(t)dt$ and $u^{\prime\prime}=-f-zu$. These identities follow by testing against a smooth compactly supported function, interchanging integrals, and integrating by parts; the diagonal terms use $s_z(0)=0$ and $s_z^\prime(0)=1$. Thus $u\in H^2$, with both left traces zero.
- [Global existence and uniqueness for homogeneous linear ODEs](../exists-unique-has-deriv-at-eq-continuous.md): two left-initial solutions of the same forced equation differ by a homogeneous solution with zero initial pair. Its second derivative equals the continuous function $-zu$, so the difference has a classical representative and vanishes by linear ODE uniqueness. Consequently only the right trace remains to be tested, and $u(L)=0$ gives exactly the integral condition.
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): the compatibility functional has representing vector $t\mapsto\overline{s_z(L-t)}$, nonzero since $s_z^\prime(0)=1$. Hence its kernel is a closed subspace of complex codimension one. This proves nondensity at every $z$. For closedness of $A$, take $z=0$: the displayed integral operator is bounded $L^2\to H^2$ by the derivative formulas and boundedness of the interval. If $u_n\to u$ and $Au_n\to f$ in $L^2$, the hyperplane contains $f$ and its integral solution is the $H^2$ limit of $u_n$, so represents $u$ and has $Au=f$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=154), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.3.1, Remark 4.3.2(c), printed pp. 144–145. The remark gives the three endpoint conditions, describes the larger adjoint domain, and notes the absence of eigenfunctions. The inhomogeneous compatibility functional and the residual-spectrum classification above are deductions, not claims made in that remark.
