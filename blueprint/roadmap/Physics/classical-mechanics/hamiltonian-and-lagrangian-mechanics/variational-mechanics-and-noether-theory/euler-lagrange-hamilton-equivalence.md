# Equivalence of Euler–Lagrange and Hamiltonian dynamics

For a hyperregular Lagrangian $L \in C^\infty(TQ)$, the Legendre transform conjugates the Euler–Lagrange second-order vector field on $TQ$ to the Hamiltonian vector field $X_H$ on $(T^*Q, \omega_0)$.

Let $Q$ be a smooth $n$-manifold ($n \ge 1$) and let $L \in C^\infty(TQ)$ be a hyperregular Lagrangian with fiber derivative $\mathbb{F}L : TQ \to T^*Q$, Lagrangian energy $E \in C^\infty(TQ)$, Lagrangian symplectic form $\omega_L = (\mathbb{F}L)^*\omega_0$, and Hamiltonian $H = E \circ (\mathbb{F}L)^{-1} \in C^\infty(T^*Q)$. Let $X_H$ be the Hamiltonian vector field on $T^*Q$ defined by $\iota_{X_H} \omega_0 = dH$, and let $Z_E$ be the unique vector field on $TQ$ satisfying $\iota_{Z_E} \omega_L = dE$.

**Theorem.** Under hyperregularity of $L$:

1. $Z_E$ is a second-order vector field on $TQ$ ($T\tau_Q \circ Z_E = \mathrm{id}_{TQ}$) whose base projections $q(t) = \tau_Q(c(t))$ of integral curves are precisely the $C^2$ solutions of the Euler–Lagrange equations for $L$.
2. The diffeomorphism $\mathbb{F}L : TQ \to T^*Q$ intertwines $Z_E$ and $X_H$: $(\mathbb{F}L)_* Z_E = X_H$.
3. Consequently, a $C^2$ curve $q : I \to Q$ on an open interval $I \subseteq \mathbb{R}$ solves the Euler–Lagrange equations for $L$ if and only if $t \mapsto \mathbb{F}L(\dot q(t))$ is an integral curve of $X_H$ in $T^*Q$. Along every such curve, $E(\dot q(t)) = H(\mathbb{F}L(\dot q(t)))$ is constant.

If $L$ is only regular (so $\mathbb{F}L$ is a local diffeomorphism), the correspondence holds locally on open sets where $\mathbb{F}L$ restricts to a diffeomorphism; for singular Lagrangians (degenerate fiber Hessian), $\mathbb{F}L$ fails to be a local diffeomorphism and its image may be restricted to a proper constraint submanifold of $T^*Q$ (as in Dirac's constrained mechanics), though surjectivity alone can still hold (for example $L(v) = v^4/4$ on $\mathbb{R}$).

## Depends on

- [Legendre transform and hyperregular Lagrangians](legendre-transform-and-hyperregular-lagrangian.md)
- [Liouville's theorem for Hamiltonian flows](../liouville-theorem-for-hamiltonian-flows.md)

## Proof depends on

- [Legendre transform and hyperregular Lagrangians](legendre-transform-and-hyperregular-lagrangian.md)
- [Euler–Lagrange equation](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/euler-lagrange-equation.md)

## Sources

- R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Addison-Wesley / AMS Chelsea Publishing, 1978. https://doi.org/10.1090/chel/364, Chapter 3, §3.6, Theorem 3.6.2 (equivalence of Lagrangian and Hamiltonian systems for hyperregular Lagrangians).
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989. https://doi.org/10.1007/978-1-4757-2063-1, Chapter 3, §15 (equivalence of Euler–Lagrange and Hamilton's equations).
