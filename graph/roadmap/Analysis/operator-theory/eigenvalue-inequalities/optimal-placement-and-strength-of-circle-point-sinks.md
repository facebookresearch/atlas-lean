# Optimal placement and strength of circle point sinks

On a circle of circumference $L>0$, place $n\ge1$ distinct point sinks in cyclic order, of strengths $v_i>0$. Let $\ell_i>0$ be the gap from point $i$ to point $i+1$, so $\sum_i\ell_i=L$; indices are cyclic. Diffusivity is one. The principal heat-decay rate is the smallest eigenvalue $\lambda$ of the operator with quadratic form

$$q[u]=\int_0^L |u'|^2\,dx+\sum_{i=1}^n v_i|u(x_i)|^2,\qquad D(q)=H^1_{\mathrm{per}}(0,L).$$

The operator acts as $-u''$ on each gap. Its domain consists of continuous periodic functions that are $H^2$ on each closed gap (one-sided traces at its ends) and satisfy $u'(x_i+)-u'(x_i-)=v_i u(x_i)$. There is no endpoint condition other than this cyclic matching, including when $n=1$. The norm of the heat operator at time $t\ge0$ is $e^{-t\lambda}$.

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

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the heat evolution here is the spectral multiplier $e^{-tA}$ of the nonnegative self-adjoint operator $A$ represented by the stated form, on $L^2$ of the length circle. Its norm is the supremum of $e^{-t\mu}$ on the spectrum. We identify the bottom eigenvalue below; this is a rate for all data in operator norm, attained on a bottom eigenfunction.

## Proof depends on

- [Completeness of Sobolev spaces on open domains](../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): use the absolutely continuous representative of an interval $H^1$ function: integrating its $L^2$ weak derivative gives an absolutely continuous primitive, and the difference has zero distributional derivative, hence is constant. The periodic subspace requires equal endpoint values. There is some $y$ with $|u(y)|\le L^{-1/2}\|u\|_2$; integration and Cauchy–Schwarz give $\|u\|_\infty\le L^{-1/2}\|u\|_2+L^{1/2}\|u'\|_2$ and $|u(x)-u(y)|\le |x-y|^{1/2}\|u'\|_2$. Thus endpoint equality defines a closed subspace, and the form norm $(q[u]+\|u\|_2^2)^{1/2}$ is equivalent there to the complete $H^1$ norm. The lower inequality uses $v_i\ge0$. Smooth periodic functions are dense in circle $L^2$ (for instance trigonometric polynomials), so the form is densely defined and closed.
- [Representation of a densely defined closed nonnegative form](../spectral-theory/closed-nonnegative-form-representation.md): the represented operator has $u\in D(A)$ precisely when $u\in D(q)$ and the polarized form $q[w,u]$ equals $\langle w,f\rangle$ for some $f\in L^2$ and every periodic $H^1$ test $w$; then $Au=f$. Testing inside a gap gives $-u''=f$ in distributions, hence $H^2$ there up to the endpoints: a primitive of $-f$ differs from $u'$ by a constant. Integration by parts over all gaps leaves at node $i$ the term $\overline{w(x_i)}[u'(x_i-)-u'(x_i+)+v_i u(x_i)]$. Piecewise linear periodic tests realize arbitrary nodal values (for one node take a constant), giving exactly the jumps stated. Conversely those conditions cancel all boundary terms. Cutting the circle at a sink treats that point by exactly the same rule as the others.
- [Bounded sequences in a uniformly convex Banach space have weakly convergent subsequences](../../banach-spaces/geometry-of-banach-spaces/exists-subseq-tendsto-real-dual-of-norm.md): minimize $q[u]$ at unit $L^2$ norm. Real functions suffice because the form and norm split into real and imaginary parts. A minimizing sequence is bounded in the real Hilbert space $H^1_{\rm per}$ and has a weakly convergent subsequence. The point evaluations are bounded linear functionals, so this subsequence converges pointwise to its weak limit. The common $1/2$-Hölder bound upgrades this to uniform convergence by sampling a finite mesh of arbitrarily small spacing. In particular the limit has unit norm and the point-interaction terms converge.
- [Weak lower semicontinuity of the norm](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md): the derivatives converge weakly in $L^2$, so their squared norm is lower semicontinuous; the infimum is attained. A minimizer can be taken nonnegative by taking its absolute value, which does not increase the derivative norm. Varying the Rayleigh quotient at a minimizer gives $q[w,u]=\lambda\langle w,u\rangle$ for every test, first real and then complex by linearity. Zero energy would require a constant killed by a positive sink, impossible at unit norm. Thus $\lambda>0$. A nonnegative eigenfunction for it is strictly positive everywhere: at an interior zero its derivative is zero; at a nodal zero the jump vanishes and both derivatives coincide, hence both are zero by nonnegativity. Uniqueness for $-u''=\lambda u$ on each adjacent gap and the matching conditions would make the solution identically zero. This also proves any positive eigenfunction is a ground mode: an eigenfunction at a different eigenvalue would be orthogonal to the positive minimizer. The positive minimizer spans the bottom eigenspace: for another real bottom eigenfunction subtract its value ratio times the positive one at any chosen point. If the result were nonzero, its normalized absolute value would again minimize while having a zero. Apply this reasoning separately to real and imaginary parts. The lower form bound and the ground eigenfunction put the spectral bottom at $\lambda$.
- [Prüfer coordinates of a nonzero solution](../../numerical-analysis/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md): for fixed strengths put $h=\sqrt\lambda$ and take the positive ground eigenfunction $u$. On a gap choose the single-valued phase $\phi=\arctan(u'/(hu))\in(-\pi/2,\pi/2)$. The free ODE gives $\phi'=-h$. At a sink the argument of the arctangent increases by $d_i=v_i/h$, so the phase gain is $\arctan(z+d_i)-\arctan z$, where $z=u'(x_i-)/(hu(x_i))$. As a function of $z$ this has its unique maximum at $-d_i/2$: its derivative has the sign of $-2z-d_i$. The maximum gain is $2\arctan(v_i/(2h))$. Summing gains and decreases around the circle yields

$$hL\le2\sum_i\arctan(v_i/(2h)).$$

The right side decreases strictly from $n\pi$ to zero; the left increases from zero to infinity. Thus $h\le k$ and equality forces the phases just before and after each sink to be $-\theta_i$ and $+\theta_i$. Each gap then decreases phase by $\theta_i+\theta_{i+1}$, giving the stated lengths. Conversely those lengths sum to $L$. The indicated cosine is positive throughout each such gap, has common value $\cos\theta_i$ from either side of node $i$, and has derivative jump $2k\sin\theta_i=v_i\cos\theta_i$. It is therefore an actual positive periodic eigenfunction at $k^2$, proving sharpness rather than just a necessary phase condition.

For prescribed gaps the tangent sum in the strength-budget equation increases continuously from zero to infinity on the stated interval, giving a unique $k$. Use the indicated nodal-value-one mode $w$ as a **trial function for every allocation**, without assuming it satisfies that allocation's jumps. Its derivative on gap $i$ is $+k\tan(k\ell_i/2)$ at the left and $-k\tan(k\ell_i/2)$ at the right. Integrating $-w''=k^2w$ by parts thus gives

$$q[w]-k^2\|w\|_2^2=V-2k\sum_i\tan(k\ell_i/2)=0.$$

Only the total strength enters since $w$ is one at every node. Hence every allocation has $\lambda\le k^2$. For equality $w$ must minimize the quotient and satisfy the operator jumps, forcing exactly the displayed strengths. Those strengths are positive, sum to $V$, and do give these jumps, so the positive mode realizes the maximum. This proof continues to hold if some competing strengths are zero as long as the total is positive.

Finally, at fixed $h>0$, $v\mapsto\arctan(v/(2h))$ is strictly concave on positive $v$ (its derivative is strictly decreasing even starting at zero). The sum of the phase-gain bounds at fixed total $V$ is therefore at most $2n\arctan(V/(2nh))$, with equality only at $v_i=V/n$; this follows also by bounding each summand by its tangent line at the mean. The bound on $h$ and the equality conditions of the fixed-strength problem give exactly the asserted joint optimum. For $n=1$ the same formulas use the two ends of the single gap and determine the strength and length automatically.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=187), §6.5, example immediately before Theorem 6.24, printed p. 175, for the point-evaluation form on a Dirichlet interval; and [§2.3, Theorem 2.14](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=93), (2.63), printed p. 81, for representation of a closed semibounded form. The periodic form and domain, heat-decay interpretation, both point-sink optimizations and their equality cases are deductions here.
