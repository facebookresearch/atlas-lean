# Terminal phase at the ordered shooting eigenvalues

Let $a<b$, let $p\in C^1[a,b]$ and $q,r\in C[a,b]$ be real with $p,r>0$, and fix angles $\alpha\in[0,\pi)$ and $\beta\in(0,\pi]$. Let $u_a(\lambda,\cdot)$ and $\theta_a(\lambda,\cdot)$ be the left-normalized solution and its [shooting phase](left-normalized-shooting-phase.md) with left angle $\alpha$. The eigenvalues of the two-point problem are the real $\lambda$ for which

$$
\cos\beta\,u_a(\lambda,b)-\sin\beta\,p(b)u_a'(\lambda,b)=0 .
$$

They form an infinite set that can be listed in increasing order as $E_0<E_1<\cdots$, and

$$
\theta_a(E_n,b)=\beta+n\pi\qquad(n=0,1,2,\ldots).
$$

## Depends on

- [Left-normalized Prüfer shooting phase](left-normalized-shooting-phase.md)

## Proof depends on

- [The left shooting phase increases with the parameter](order-of-the-shooting-phase-in-the-parameter.md)
- [The shooting phase is continuous in the parameter](shooting-phase-is-continuous-in-the-parameter.md)
- [The shooting phase tends to zero at low parameters](shooting-phase-at-low-parameters.md)
- [The right boundary condition as a condition on the terminal phase](right-boundary-condition-as-a-terminal-phase.md)
- [Spectral theorem for regular Sturm–Liouville problems](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/eigenfunction-basis.md): there are infinitely many eigenvalues.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): a solution that satisfies the left boundary condition is a multiple of $u_a(\lambda,\cdot)$.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=180), AMS Graduate Studies in Mathematics 140, §5.4, (5.55), p. 156, (5.62), p. 158, and Theorem 5.11, p. 160; §5.5, p. 169, the crossing argument before Lemma 5.16, the left equality in (5.92) and Theorem 5.17.
