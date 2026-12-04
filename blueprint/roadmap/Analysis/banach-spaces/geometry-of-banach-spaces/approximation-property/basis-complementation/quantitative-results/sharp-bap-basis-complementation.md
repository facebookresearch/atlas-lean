# Sharp quantitative basis complementation

Let $E$ be a separable real or complex Banach space with $\lambda$-BAP, where $\lambda\ge1$. For every $\epsilon>0$, there are a Banach space $F$ over the same field, a normalized Schauder basis of $F$, and bounded linear maps $i:E\to F$ and $p:F\to E$ such that $\|i(x)\|=\|x\|$, $pi=I_E$ and $\|p\|\le1$. The basis constant is at most $\lambda+\epsilon$, and the asymptotic basis constant is at most $\lambda$.

## Proof sketch

Choose $\epsilon_n=\epsilon/(\lambda n)$ and use the rank-at-most-one construction and coefficient renorming. Its prefix bounds give both constants. The corrected finite envelopes and zero-rank factorization make every map well typed. If $E=0$, use the standard basis of $\ell^2$ and the zero projection, whose norm is at most one.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [The continuous-coordinate Schauder model](../../../schauder-bases/schauder-coordinate-model.md)
- [Asymptotic basis constant](../basis-constants/asymptotic-basis-constant.md)

## Proof depends on

- [The renormed complement projection is contractive](../renorming/renormed-complement-contractivity.md)
- [Sharp bounds for the renormed prefix projections](../renorming/renormed-prefix-projection-bound.md)
- [Normalized factorization of rank-at-most-one maps](../approximating-operators/unit-vector-rank-one-factorization.md)
- [The unit vectors form a Schauder basis of ℓᵖ](../../../../sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md)
- [The $\ell^p$ basis projections have operator norm at most $1$](../../../../sequence-spaces/schauder-basis-of-p/norm-lp-schauder-basis-proj-le.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Theorem 1.2, statement p. 2 and complete proof pp. 3–7; zero case and typing corrections explicit.
