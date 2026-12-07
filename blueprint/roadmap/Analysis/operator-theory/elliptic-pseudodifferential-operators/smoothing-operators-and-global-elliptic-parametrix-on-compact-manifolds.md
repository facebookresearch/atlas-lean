# Smoothing operators and global elliptic parametrices on compact manifolds

On a compact smooth manifold $M$ without boundary equipped with smooth Hermitian vector bundles $E, F \to M$ and a smooth positive density, every smoothing operator is compact (in fact trace-class) between all Sobolev spaces, and every elliptic $P \in \Psi^m_{\mathrm{cl}}(M; E, F)$ admits a global two-sided parametrix.

**Theorem.** Let $M$ be a compact smooth $n$-dimensional manifold without boundary ($n \ge 1$) and $E, F \to M$ smooth Hermitian vector bundles.

1. **Compactness and trace-class property of smoothing operators.** Every $R \in \Psi^{-\infty}(M; E, F)$ (equivalently, an integral operator with smooth kernel $K_R \in C^\infty(M \times M; F \boxtimes E^*)$) defines a compact (and in fact trace-class) operator $H^s(M; E) \to H^t(M; F)$ for all $s, t \in \mathbb{R}$. More generally, any $A \in \Psi^r_{1,0}(M; E, F)$ is, for every $m > r$, compact from $H^s(M; E)$ to $H^{s - m}(M; F)$.
2. **Global elliptic parametrix.** If $P \in \Psi^m_{\mathrm{cl}}(M; E, F)$ is elliptic (its principal symbol $\sigma_m(P)(x, \xi) \colon E_x \to F_x$ is invertible for all $(x, \xi) \in T^*M \setminus 0$), then gluing local parametrices via a finite partition of unity yields $Q \in \Psi^{-m}_{\mathrm{cl}}(M; F, E)$ such that

    $$
    QP - I_E \in \Psi^{-\infty}(M; E, E), \qquad PQ - I_F \in \Psi^{-\infty}(M; F, F).
    $$

## Depends on

- [Coordinate invariance and pseudodifferential operators on manifolds](pseudodifferential-operators-on-manifolds.md)
- [Characteristic set and elliptic pseudodifferential symbols](characteristic-set-and-elliptic-symbols.md)
- [Trace-class operators on an arbitrary Hilbert space](../spectral-theory/trace-class-operators.md)

## Proof depends on

- [Coordinate invariance and pseudodifferential operators on manifolds](pseudodifferential-operators-on-manifolds.md)
- [Elliptic parametrix construction](elliptic-parametrix-construction.md)
- [Sobolev mapping property of pseudodifferential operators](../pseudodifferential-calculus/sobolev-boundedness-of-pseudodifferential-operators.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)


## Expansion

Expanding this node needs a compactness ingredient that no page states yet: the compact Sobolev embedding $H^s(M) \hookrightarrow H^t(M)$ for $t < s$ on a closed manifold (Rellich), and that a Hilbert-Schmidt operator is compact, with a factorization for the trace-class clause.

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 19.2 and Theorem 19.2.1, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
