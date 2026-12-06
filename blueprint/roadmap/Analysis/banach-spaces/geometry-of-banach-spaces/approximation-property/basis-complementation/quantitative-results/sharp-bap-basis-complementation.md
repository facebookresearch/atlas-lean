# Sharp quantitative basis complementation

Let $E$ be a separable real or complex Banach space with $\lambda$-BAP, where $\lambda\ge1$. For every $\epsilon>0$, there are a Banach space $F$ over the same field, a Schauder basis of $F$, and bounded linear maps $i:E\to F$ and $p:F\to E$ such that $\|i(x)\|=\|x\|$, $pi=I_E$ and $\|p\|\le1$. The basis constant is at most $\lambda+\epsilon$, and the asymptotic basis constant is at most $\lambda$.

## Proof sketch

For $E\ne0$, choose $\epsilon_n=\epsilon/(\lambda n)$. Let $U_n$ be the bounded finite-rank approximants and put $U_0=0$. Split the identity on $N_n=U_n(E)+U_{n-1}(E)$ with tolerance $\epsilon_n$, using a single zero map when $N_n=0$. Compose the summands with the difference of the two corestricted approximants and then include back into $E$. Complete blocks telescope. In a partial block the prefix is the head applied to $U_n$ plus the tail applied to $U_{n-1}$, both in $N_n$. This gives the bound $\lambda(1+\delta_k)$, with $\delta_k=\epsilon_n$ on block $n$, and the prefixes converge to identity. Each summand has rank at most one. When it is zero, choose any unit vector in $E$ and the zero functional.

Form the ordered coefficient space and use the gauge of the controlled disk. Its analysis map $A$ is isometric and $AB$ is contractive. The coordinate truncations have norm at most $\lambda(1+\delta_k)$, with $\sup_k\delta_k\le\epsilon/\lambda$ and $\delta_k\to0$. These give the two stated bounds. If a normalized basis is desired, rescale each basis vector to norm one: the coefficient rescales inversely and the truncations do not change. In the case $E=0$, take the standard basis of $\ell^2$ and the maps to and from the zero space.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [The continuous-coordinate Schauder model](../../../schauder-bases/schauder-coordinate-model.md)
- [Asymptotic basis constant](../basis-constants/asymptotic-basis-constant.md)

## Proof depends on

- [A bounded approximating sequence from separable BAP](../approximating-operators/separable-lambda-bap-approximating-sequence.md)
- [A finite identity splitting with controlled head and tail](../finite-rank-splitting/near-bicontractive-finite-rank-splitting.md)
- [Uniform norm bounds for global prefixes](../approximating-operators/global-prefix-operator-bound.md)
- [The renormed complement projection is contractive](../renorming/renormed-complement-contractivity.md)
- [Sharp bounds for the renormed prefix projections](../renorming/renormed-prefix-projection-bound.md)
- [A controlled normalized identity expansion](../approximating-operators/controlled-rank-one-identity-expansion.md)
- [The unit vectors form a Schauder basis of ℓᵖ](../../../../sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md)
- [The $\ell^p$ basis projections have operator norm at most $1$](../../../../sequence-spaces/schauder-basis-of-p/norm-lp-schauder-basis-proj-le.md)

## Sources

- J. Mujica and D. M. Vieira, [Schauder bases and the bounded approximation property in separable Banach spaces](https://doi.org/10.4064/sm196-1-1), *Studia Mathematica* 196(1) (2010), 1–12, Theorem 1.2, statement on p. 2 and proof on pp. 4–7; Lemma 1.4 on pp. 3–4.
