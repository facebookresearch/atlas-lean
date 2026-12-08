# A finite identity splitting with controlled head and tail

Let $N$ be a real or complex Banach space of finite dimension $n$. For each $\delta>0$, there are $m\in\mathbb N$ and rank-one operators $B_1,\ldots,B_{mn}\in\mathcal L(N;N)$ such that $\sum_{j=1}^{mn} B_jx=x$ for every $x\in N$, and $\|\sum_{j=1}^k B_j\|+\|\sum_{j=k+1}^{mn}B_j\|\le 1+\delta$ for every $1\le k\le mn$.

## Proof sketch

Take an Auerbach basis and its norm-one rank-one projections $A_1,\ldots,A_n$. Repeat the block $(A_1/m,\ldots,A_n/m)$ exactly $m$ times. The block sum is $I_N/m$, and the cyclic head and tail estimates give $1+(n-1)/m$ for the sum of their norms. Choose $m$ with $(n-1)/m<\delta$.

## Depends on

- [Bounded linear operators between normed spaces](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Proof depends on

- [Head and tail formulas for the cyclic splitting](cyclic-head-tail-formulas.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Lemma 1.4, pp. 3–4.
