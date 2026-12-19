# Hildenbrand limit theorem for cores of large economies

Hildenbrand proved that when the distributions of agents' characteristics in a sequence of finite economies converge to an atomless limit, the joint distributions of core allocations converge to competitive distributions of the limit economy.

**Setting.** Let $\mathcal{P}$ be the space of continuous, strictly monotone, complete preorders on $\mathbb{R}^{\ell}_{+}$ with the topology of closed convergence, and $\mathcal{A}=\mathcal{P}\times\mathbb{R}^{\ell}_{+}$ the space of characteristics $(\succsim,e)$. Assume the characteristic distributions satisfy the source's purely competitive hypotheses, and require uniform integrability of the core consumption plans if it is not derived from those hypotheses. A finite economy is a map $\mathcal{E}_n:A_n\to\mathcal{A}$ on a finite set $A_n$, with characteristic distribution $\nu_n$. The sequence is purely competitive if $|A_n|\to\infty$, $\nu_n\to\nu$ weakly, $\int e\,d\nu_n\to\int e\,d\nu$, and $\int e\,d\nu\gg 0$.

**Definition (Competitive distribution).** A probability $\lambda$ on $\mathcal{A}\times\mathbb{R}^{\ell}_{+}$ with marginal $\nu$ on $\mathcal{A}$ is competitive if $\int x\,d\lambda=\int e\,d\lambda$ and there is $p\in\mathbb{R}^{\ell}_{+}\setminus\{0\}$ such that for $\lambda$-almost every $(\succsim,e,x)$, $x$ is $\succsim$-maximal in $\{z\in\mathbb{R}^{\ell}_{+}:p\cdot z\le p\cdot e\}$.

**Theorem (Hildenbrand 1970, 1974).** Let $(\mathcal{E}_n)$ be purely competitive and $f_n$ a core allocation of $\mathcal{E}_n$. Then the distributions

$$
\lambda_n=\frac{1}{|A_n|}\sum_{a\in A_n}\delta_{(\mathcal{E}_n(a),f_n(a))}
$$

form a tight sequence, and every weak limit point of $(\lambda_n)$ is a competitive distribution of the limit $\nu$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Use uniform integrability of endowments, implied by convergence of means, and core feasibility to show tightness of $(\lambda_n)$.
- Prove an approximate core property: for each limit point $\lambda$, no positive-measure group of characteristics can improve, using closed convergence to transfer blocking from the limit to large finite economies.
- Apply core equivalence for the atomless limit (Aumann) in distributional form to identify $\lambda$ as competitive.

## Sources

- [Hildenbrand (1970), On economies with many agents, Journal of Economic Theory 2, 161-188](https://doi.org/10.1016/0022-0531(70)90003-7)
- [Review of Hildenbrand (1974), Core and Equilibria of a Large Economy, Economica 44, 204](https://doi.org/10.2307/2553726)
