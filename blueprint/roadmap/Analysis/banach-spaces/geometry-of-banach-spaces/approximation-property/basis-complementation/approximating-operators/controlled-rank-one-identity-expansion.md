# A controlled normalized identity expansion

Let $E\ne0$ be a separable real or complex Banach space with $\lambda$-BAP, $\lambda\ge1$. There are unit vectors $(a_j)$, bounded scalar functionals $(\phi_j)$ and positive $\delta_k\to0$ with $\delta_k\le\delta_1$, such that $x=\sum_{j=1}^{\infty}\phi_j(x)a_j$ in the given order and $\|\sum_{j=1}^k\phi_j(\cdot)a_j\|\le\lambda(1+\delta_k)$.

## Proof sketch

For each nonzero $A_j$, use its rank-one factorization. For a zero $A_j$, use a fixed unit vector of $E$ and the zero functional. This keeps the ordered sum and prefix bounds unchanged. For any $N$, an index beyond $q_N$ belongs to a block $n>N$, so the tolerances $\delta_k=\epsilon_n$ tend to zero and never exceed $\epsilon_1=\delta_1$.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [Indexing positive finite blocks](positive-block-indexing.md)

## Proof depends on

- [Normalized factorization of rank-one maps](unit-vector-rank-one-factorization.md)
- [Convergence of the ordered rank-one expansion](ordered-rank-one-series-convergence.md)
- [Uniform norm bounds for global prefixes](global-prefix-operator-bound.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Theorem 1.2, printed p. 5.
