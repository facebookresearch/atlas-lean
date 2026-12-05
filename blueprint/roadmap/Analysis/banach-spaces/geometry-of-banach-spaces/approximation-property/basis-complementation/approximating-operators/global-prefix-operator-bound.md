# Uniform norm bounds for global prefixes

Let $E\ne0$ be a separable real or complex Banach space with $\lambda$-BAP, $\lambda\ge1$. Fix finite-rank approximants $(U_n)$ with $U_0=0$ and $\|U_n\|\le\lambda$, and positive tolerances $\epsilon_n$ decreasing to zero. In the ordered list $(A_j)$ obtained by splitting the successive differences $U_n-U_{n-1}$ into finite blocks as below, put $\delta_k=\epsilon_n$ when $k$ lies in block $n$. Then $\|\sum_{j=1}^kA_j\|\le\lambda(1+\delta_k)$ for every $k\ge1$.

## Proof sketch

Let $N_n=U_n(E)+U_{n-1}(E)$ with the inherited norm. This finite-dimensional space contains both adjacent ranges, so their corestrictions $\widetilde U_n,\widetilde U_{n-1}:E\to N_n$ have their original norms. Let $i_n:N_n\to E$ be inclusion. On $N_n\ne0$, choose a finite identity splitting $(B_t^n)_{1\le t\le p_n}$ into rank-one maps, with the sum of the head and tail norms bounded by $1+\epsilon_n$. On $N_n=0$ use a single zero map. With $q_n=\sum_{r=1}^np_r$ and $q_0=0$, set $A_{q_{n-1}+s}=i_nB_s^n(\widetilde U_n-\widetilde U_{n-1})$.

Write $H_s^n=\sum_{t\le s}B_t^n$ and $Q_s^n=\sum_{t>s}B_t^n$, so $H_s^n+Q_s^n=I_{N_n}$. Each completed block sums to $U_n-U_{n-1}$, including zero blocks. At $k=q_{n-1}+s$ the prefix is therefore

$$\sum_{j=1}^k A_j=U_{n-1}+i_nH_s^n(\widetilde U_n-\widetilde U_{n-1})=i_n(H_s^n\widetilde U_n+Q_s^n\widetilde U_{n-1}).$$

Taking the norm yields at most $\lambda(\|H_s^n\|+\|Q_s^n\|)$. Each $A_j$ has rank at most one, since it factors through the corresponding summand; a rank-one summand can have zero composition.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [A bounded approximating sequence from separable BAP](separable-lambda-bap-approximating-sequence.md)
- [Bounded linear operators](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)
- [Indexing positive finite blocks](positive-block-indexing.md)

## Proof depends on

- [A finite identity splitting with controlled head and tail](../finite-rank-splitting/near-bicontractive-finite-rank-splitting.md)

## Sources

- J. Mujica and D. M. Vieira, [Schauder bases and the bounded approximation property in separable Banach spaces](https://doi.org/10.4064/sm196-1-1), *Studia Mathematica* 196(1) (2010), 1–12, Theorem 1.2, prefix expansion on p. 4 and norm estimate on p. 5.
