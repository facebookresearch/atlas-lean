# Elliptic parametrix construction

Every properly supported elliptic pseudodifferential operator $P \in \Psi^m_{\rho,\delta}(U)$ ($0 \le \delta < \rho \le 1$) admits a two-sided parametrix $Q \in \Psi^{-m}_{\rho,\delta}(U)$ inverting $P$ modulo smoothing operators $\Psi^{-\infty}(U)$, and the same construction succeeds microlocally on any open conic subset of $\operatorname{Ell}_m(P)$.

**Theorem.** Let $U \subseteq \mathbb{R}^n$ be open, $0 \le \delta < \rho \le 1$, and $P \in \Psi^m_{\rho,\delta}(U)$ be properly supported.

1. **Global elliptic parametrix on $U$.** If $P$ is elliptic on $U$ ($\operatorname{Char}_m(P) = \emptyset$), then there exists a properly supported operator $Q \in \Psi^{-m}_{\rho,\delta}(U)$ such that

    $$
    QP - I \in \Psi^{-\infty}(U), \qquad PQ - I \in \Psi^{-\infty}(U).
    $$

    Any other left or right parametrix differs from $Q$ by an element of $\Psi^{-\infty}(U)$.

2. **Microlocal parametrix.** If $K \subseteq \operatorname{Ell}_m(P)$ is a closed conic subset of $T^*U \setminus 0$, then there exists a properly supported $Q \in \Psi^{-m}_{\rho,\delta}(U)$ such that the symbols of $QP - I$ and $PQ - I$ are rapidly decreasing (in $S^{-\infty}$) on an open conic neighborhood of $K$.

The parametrix is built by setting $q_0 = \chi p^{-1} \in S^{-m}_{\rho,\delta}$ (excising small $|\xi|$), forming $R = I - \operatorname{Op}(q_0) P$ in $\Psi^{-(\rho - \delta)}_{\rho,\delta}$, and applying asymptotic Borel summation to the Neumann series $\sum_{j=0}^\infty R^j \operatorname{Op}(q_0)$.

## Depends on

- [Characteristic set and elliptic pseudodifferential symbols](characteristic-set-and-elliptic-symbols.md)
- [Composition symbol expansion and Poisson bracket commutator](../pseudodifferential-calculus/composition-symbol-expansion.md)
- [Asymptotic Borel summation of symbols](../pseudodifferential-calculus/asymptotic-borel-summation-of-symbols.md)

## Proof depends on

- [Characteristic set and elliptic pseudodifferential symbols](characteristic-set-and-elliptic-symbols.md)
- [Composition symbol expansion and Poisson bracket commutator](../pseudodifferential-calculus/composition-symbol-expansion.md)
- [Asymptotic Borel summation of symbols](../pseudodifferential-calculus/asymptotic-borel-summation-of-symbols.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 18.1.9 and Section 18.1, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 4, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
