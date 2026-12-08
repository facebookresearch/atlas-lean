# Sharp quantitative basis complementation

Let $E$ be a separable real or complex Banach space with $\lambda$-BAP, where $\lambda\ge1$. For every $\epsilon>0$, there are a Banach space $F$ over the same field, a Schauder basis of $F$, and bounded linear maps $i:E\to F$ and $p:F\to E$ such that $\|i(x)\|=\|x\|$, $pi=I_E$ and $\|p\|\le1$. The basis constant is at most $\lambda+\epsilon$, and the asymptotic basis constant is at most $\lambda$.

## Proof sketch

For nonzero $E$, take the controlled ordered expansion with $\delta_1=\epsilon/\lambda$. Its prefix bounds define the coefficient-space disk. The analysis map is isometric for the Minkowski norm of that disk, and the complement projection is contractive. The renormed truncations have norms at most $\lambda(1+\delta_k)$, so their supremum is at most $\lambda+\epsilon$ and their limsup at most $\lambda$. For $E=0$, take the zero subspace of a Hilbert space with its standard monotone basis.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [The continuous-coordinate Schauder model](../../../schauder-bases/schauder-coordinate-model.md)
- [Asymptotic basis constant](../basis-constants/asymptotic-basis-constant.md)

## Proof depends on

- [The renormed complement projection is contractive](../renorming/renormed-complement-contractivity.md)
- [Sharp bounds for the renormed prefix projections](../renorming/renormed-prefix-projection-bound.md)
- [A controlled normalized identity expansion](../approximating-operators/controlled-rank-one-identity-expansion.md)
- [The unit vectors form a Schauder basis of ℓᵖ](../../../../sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md)
- [The $\ell^p$ basis projections have operator norm at most $1$](../../../../sequence-spaces/schauder-basis-of-p/norm-lp-schauder-basis-proj-le.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Theorem 1.2, p. 2, and its proof, pp. 4–7.
