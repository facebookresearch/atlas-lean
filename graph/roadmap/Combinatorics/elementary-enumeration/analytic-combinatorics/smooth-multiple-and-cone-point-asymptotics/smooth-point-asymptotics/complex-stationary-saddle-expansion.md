# Gaussian expansion at a complex stationary saddle

Let $m\ge1$, let $N$ be a compact neighbourhood of $0$ in $\mathbb R^m$ and let $A,\phi$ be complex-valued analytic functions on a neighbourhood of $N$. Assume $\phi(0)=0$, $D\phi(0)=0$, $\operatorname{Re}\phi(x)>0$ on $N\setminus\{0\}$, and $H=\operatorname{Hess}\phi(0)$ is nonsingular. For a positive real parameter $\lambda\to\infty$, the integral $\int_N A(x)e^{-\lambda\phi(x)}\,dx$ has an additive asymptotic expansion in powers $\lambda^{-m/2-j}$, $j\in\mathbb N$, whose coefficient at $j=0$ is $(2\pi)^{m/2}A(0)/\Delta(H)$. Here $\Delta(H)$ is the product of the principal square roots of the eigenvalues of $H$, counted with algebraic multiplicity.

## Expansion

- Local projection of the Morse contour with exponentially small boundary error (§5.3, pp. 139–140 of the linked authors’ PDF).
- Justify the orientation of the Gaussian Jacobian when the Hessian is nonsingular and its real part is only positive semidefinite.

## Proof depends on

- [Expansion for the standard quadratic phase](quadratic-gaussian-asymptotic-expansion.md)
- [Holomorphic Morse normal form](holomorphic-morse-normal-form.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024. Page numbers follow the linked authors’ PDF. §5.1, Theorem 5.2, (5.3)–(5.4), printed p. 131, for the asymptotic expansion and its leading coefficient; §5.3, printed pp. 137–141, for the proof in the normalized stationary case; and §9.1, proof of Theorem 9.5, Eq. (9.16) and the application of Theorem 5.2 immediately below it, printed p. 272. Lemma 5.10, printed p. 141, gives the orientation criterion when the real part of the quadratic form is positive definite. Lemma 5.10 does not cover a nonsingular Hessian whose real part is only positive semidefinite; that case remains a step to justify in the expansion. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
