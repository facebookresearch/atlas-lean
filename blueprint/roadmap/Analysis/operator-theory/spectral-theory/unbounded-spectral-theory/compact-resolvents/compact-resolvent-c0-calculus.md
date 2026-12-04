# Compactness of a vanishing-at-infinity spectral function

If $D$ is self-adjoint with compact resolvent and $g:\mathbb R\to\mathbb C$ is continuous and vanishes at infinity, then the bounded spectral operator $g(D)$ is compact.

## Proof sketch

The operators $g(D)P_R$ are finite rank. The spectral norm identity bounds $\|g(D)-g(D)P_R\|$ by $\sup_{|x|>R}|g(x)|$, which tends to zero. Compact operators form a norm-closed class, so the limit is compact.

## Depends on

- [The bounded measurable spectral star representation](../bounded-borel-functional-calculus.md)
- [Finite spectral windows for a compact-resolvent operator](compact-resolvent-spectral-windows.md)

## Proof depends on

- [The spectral-integral norm identity](../spectral-integral-norm-identity.md)
- [Mem topological Closure finite Rank Submodule](../../../../not-yet-classified/finite-rank-closure/mem-topological-closure-finite-rank-subm.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, AMS, 2009, author edition dated 12 February 2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem 3.1, pp.90–91, and the compact-operator norm-closure definition preceding Theorem 6.6, p.136.
