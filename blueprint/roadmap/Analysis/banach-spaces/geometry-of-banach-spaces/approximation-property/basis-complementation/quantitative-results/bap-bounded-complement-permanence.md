# BAP passes to bounded isometric complements

Let $E,F$ be real or complex Banach spaces, $i:E\to F$ an isometric linear embedding, and $p:F\to E$ a bounded linear map with $pi=I_E$ and $\|p\|\le C$, where $C\ge1$. If $F$ has $\lambda$-BAP, then $E$ has $C\lambda$-BAP. In particular a contractive complement preserves the constant.

## Proof sketch

For a compact set $K\subset E$, approximate the compact image $i(K)$ by a finite-rank $S:F\to F$ with $\|S\|\le\lambda$ and error below $\epsilon/C$. Then $pSi$ has finite rank, norm at most $C\lambda$, and error below $\epsilon$ on $K$. The estimates also include zero spaces.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [Bounded linear operators between normed spaces](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), BAP definition p. 2; elementary projection consequence used for the converse.
