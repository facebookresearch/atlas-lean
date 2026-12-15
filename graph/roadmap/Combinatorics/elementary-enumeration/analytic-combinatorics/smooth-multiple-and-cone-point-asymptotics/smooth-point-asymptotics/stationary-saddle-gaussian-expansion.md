# Gaussian expansion at a complex stationary saddle

Let $m\ge1$, let $N$ be a compact neighbourhood of $0$ in $\mathbb R^m$ and let $A,\phi$ be complex-valued analytic functions on a neighbourhood of $N$. Assume $\phi(0)=0$, $D\phi(0)=0$, $\operatorname{Re}\phi(x)>0$ on $N\setminus\{0\}$, and $H=\operatorname{Hess}\phi(0)$ is nonsingular.

**Theorem.** For a positive real parameter $\lambda\to\infty$, the integral $\int_N A(x)e^{-\lambda\phi(x)}\,dx$ has an additive asymptotic expansion in powers $\lambda^{-m/2-j}$, $j\in\mathbb N$, whose coefficient at $j=0$ is $(2\pi)^{m/2}A(0)/\Delta(H)$. Here $\Delta(H)$ is the product of the principal square roots of the eigenvalues of $H$, counted with algebraic multiplicity.

## Expansion

- A page, from a source that settles it, for the reduction of the integral over $N$ to a neighbourhood of $0$ on which the holomorphic Morse change of variables and the projection of its chain are defined, with an exponentially small error.
- A page, from a source that settles it, for the orientation criterion of Lemma 5.10 when $\alpha$ maps $\mathbb R^m\setminus\{0\}$ only into the closure of $\{z:\operatorname{Re}S(z)>0\}$, that is, when the real part of the Hessian is positive semidefinite but not positive definite (compare Lemma 5.10, p. 141).

## Depends on

None.

## Proof depends on

- [Holomorphic Morse normal form](holomorphic-morse-normal-form.md)
- [Projection of the Morse chain onto a real ball](morse-chain-projection.md)
- [Expansion for the standard quadratic phase](quadratic-gaussian-asymptotic-expansion.md)
- [Orientation of a projected linear Gaussian chart](projected-gaussian-chart-orientation.md)

## Proof outline

The source changes variables by the holomorphic Morse normal form $x=\psi(y)$, so that the phase becomes $S(y)=y_1^2+\cdots+y_m^2$ and the amplitude becomes $\tilde A(y)=A(\psi(y))\det D\psi(y)$. It then moves the chain of integration back to a real ball, up to an exponentially small error, and applies the expansion for the standard quadratic phase, whose terms with odd total degree vanish. The leading coefficient comes from $\tilde A(0)=A(0)\det D\psi(0)$ with $(\det D\psi(0))^2=2^m/\det H$, and the orientation criterion fixes the sign of the square root.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024. Page numbers follow the linked authors' PDF. §5.1, Theorem 5.2, (5.3)–(5.4), printed p. 131; §5.3, the normalization before Lemma 5.9, the proof of Theorem 5.2 and Lemma 5.10, printed pp. 137–141; §9.1, proof of Theorem 9.5, (9.16) and the application of Theorem 5.2 immediately below it, printed p. 272. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=131).
