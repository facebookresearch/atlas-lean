# Optimal placement and strength of circle point sinks

On a circle of circumference $L>0$, place $n\ge1$ distinct point sinks at positions $x_1,\dots,x_n$ in cyclic order, of strengths $v_i>0$. Let $\ell_i>0$ be the gap from point $i$ to point $i+1$, so $\sum_i\ell_i=L$; indices are cyclic. Diffusivity is one. The principal heat-decay rate is the smallest eigenvalue $\lambda$ of the nonnegative self-adjoint operator $A$ on $L^2(0,L)$ represented by the closed quadratic form

$$q[u]=\int_0^L |u'|^2\,dx+\sum_{i=1}^n v_i|u(x_i)|^2,\qquad D(q)=H^1_{\mathrm{per}}(0,L).$$

Here $H^1_{\mathrm{per}}(0,L)$ is the space of $u\in H^1(0,L)$ whose continuous representative satisfies $u(0)=u(L)$, and $u(x_i)$ is the value of that representative.

The operator acts as $-u''$ on each gap. Its domain consists of continuous periodic functions that are $H^2$ on each closed gap (one-sided traces at its ends) and satisfy $u'(x_i+)-u'(x_i-)=v_i u(x_i)$. There is no endpoint condition other than this cyclic matching, including when $n=1$. The norm of the heat operator $e^{-tA}$, defined by the spectral calculus, at time $t\ge0$ is $e^{-t\lambda}$.

**Choose gaps, keep strengths.** For fixed strengths in the specified cyclic order, let $k>0$ be the unique solution of

$$kL=2\sum_i\theta_i,\qquad \theta_i=\arctan\!\left(\frac{v_i}{2k}\right).$$

The largest possible $\lambda$ is $k^2$. It is attained exactly for $\ell_i=(\theta_i+\theta_{i+1})/k$. A positive ground mode on gap $i$, in the local coordinate $0\le y\le\ell_i$ from its left sink, is $\cos(ky-\theta_i)$. The whole configuration may be rotated. If the ordering of the strengths is free, each cyclic ordering has the same optimum, with the gaps prescribed for that ordering.

**Choose strengths, keep gaps.** For fixed gaps and a total strength $V>0$, define $k$ instead by

$$V=2k\sum_i \tan(k\ell_i/2),\qquad 0<k<\pi/\max_i\ell_i.$$

The maximum is again $k^2$. The **unique** allocation is

$$v_i=k\big[\tan(k\ell_{i-1}/2)+\tan(k\ell_i/2)\big].$$

Its positive ground mode takes value one at every sink: on gap $i$ it is $\cos(k(y-\ell_i/2))/\cos(k\ell_i/2)$. Allowing zero strength at some prescribed sites does not change the maximum or add any equality case.

If both are free with $n,L,V$ fixed, the only maximizers (up to rotation and labeling) have **equal strengths and equal gaps**. The maximal decay rate is $k_*^2$, where $2nk_*\tan(k_*L/(2n))=V$ with $0<k_*<\pi n/L$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): for the heat operator $e^{-tA}$.
- [Representation of a densely defined closed nonnegative form](../spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): for the operator $A$ represented by the form $q$.
- [Completeness of Sobolev spaces on open domains](../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): for the spaces $H^1_{\mathrm{per}}(0,L)$ and $H^2$ on each gap.

## Proof depends on

- [Bounded sequences in a uniformly convex Banach space have weakly convergent subsequences](../../banach-spaces/geometry-of-banach-spaces/exists-subseq-tendsto-real-dual-of-norm.md)
- [Weak lower semicontinuity of the norm](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
- [Prüfer coordinates of a nonzero solution](../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)

## Expansion

A good expansion links:

- Point evaluations are bounded on $H^1(0,L)$, so the form $q$ on $H^1_{\mathrm{per}}(0,L)$ is closed and densely defined.
- The domain of $A$: continuity, periodicity, $H^2$ on each closed gap and the jump conditions $u'(x_i+)-u'(x_i-)=v_iu(x_i)$.
- The ground state: $\lambda$ is the minimum of the Rayleigh quotient of $q$, it is positive and simple, and its eigenfunction can be taken strictly positive.
- A positive eigenfunction of $A$ is a ground mode.
- The phase identity $\sqrt\lambda\,L=\sum_i\big[\arctan(z_i+v_i/\sqrt\lambda)-\arctan z_i\big]$ for the ground mode, with $z_i$ its scaled left derivative at sink $i$.
- The fixed-strengths optimum: $\lambda\le k^2$, with equality exactly for the gaps $\ell_i=(\theta_i+\theta_{i+1})/k$.
- The fixed-gaps optimum: $\lambda\le k^2$, with equality exactly for the allocation $v_i=k[\tan(k\ell_{i-1}/2)+\tan(k\ell_i/2)]$.
- The joint optimum with equal strengths and equal gaps, from strict concavity of $v\mapsto\arctan(v/(2h))$.
- [Representation of a densely defined closed nonnegative form](../spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md) (Teschl, §2.3, Theorem 2.14).
- [Bounded sequences in a uniformly convex Banach space have weakly convergent subsequences](../../banach-spaces/geometry-of-banach-spaces/exists-subseq-tendsto-real-dual-of-norm.md)
- [Weak lower semicontinuity of the norm](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
- [Prüfer coordinates of a nonzero solution](../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=187), §6.5, example immediately before Theorem 6.24, printed p. 175, for the point-evaluation form on a Dirichlet interval; and [§2.3, Theorem 2.14](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=93), (2.63), printed p. 81, for representation of a closed semibounded form. The main result is derived here.
